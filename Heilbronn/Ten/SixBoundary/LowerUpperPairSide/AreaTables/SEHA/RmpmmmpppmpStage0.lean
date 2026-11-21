module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpppmpStage0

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
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(410838519339/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,5),false,(955661971/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(95268647881/100000000000)⟩, ⟨areaIndex (1,4,9),false,(27428144323/31250000000)⟩, ⟨areaIndex (1,4,5),false,(879761/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(380698132923/500000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(110169916099/125000000000)⟩,
   ⟨areaIndex (0,2,3),false,(879050158809/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(382980716587/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(175829677547/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955661971/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95268647881/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (380698132923/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (110169916099/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (879050158809/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (175829677547/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 3 2 5 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 4 5 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 7 0 3 4 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 0 1 4 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 7 0 1 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 9 1 2 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 1 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,7,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (4,5,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms26 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,2,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,5,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,5,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (4,5,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (4,8,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 0 8 1 2 3 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 4 7 0 1 2 3

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 4 8 1 2 5 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation40 : Relation := .affine (2,4,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 53, 21],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[65, 53, 63, 58, 15],⟨areaIndex (0,1,9),true,(102669/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 47, 63, 50, 18],⟨areaIndex (1,2,5),true,(5373/50000)⟩⟩, .regular ⟨.polynomial 3,[51, 32, 48, 41, 5],⟨areaIndex (1,3,4),true,(102043/500000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 40, 48, 41, 12],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 5,[60, 26, 58, 30, 4],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 25, 56, 28, 6],⟨areaIndex (0,7,9),true,(110127/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 61, 25, 65, 38, 62, 18],⟨areaIndex (2,8,9),true,(96119/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 4, 30, 53, 31, 52, 14],⟨areaIndex (4,5,7),true,(14389/100000)⟩⟩, .regular ⟨.polynomial 9,[65, 48, 36, 69, 61, 53, 19],⟨areaIndex (1,4,7),true,(125947/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[72, 40, 62, 57, 8, 45, 14],⟨areaIndex (0,2,7),true,(14247/125000)⟩⟩, .regular ⟨.polynomial 11,[73, 37, 63, 55, 9, 39, 15],⟨areaIndex (0,3,7),true,(14247/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(14247/125000)⟩, ⟨areaIndex (0,2,7),true,(14247/125000)⟩, ⟨areaIndex (1,4,7),true,(125947/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(14389/100000)⟩, ⟨areaIndex (2,8,9),true,(96119/1000000)⟩, ⟨areaIndex (0,7,9),true,(110127/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,3,4),true,(102043/500000)⟩,
   ⟨areaIndex (1,2,5),true,(5373/50000)⟩, ⟨areaIndex (0,1,9),true,(102669/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 36, 49, 54, 9, 6, 19],⟨areaIndex (2,4,8),true,(10247/100000)⟩⟩, .regular ⟨.polynomial 13,[61, 32, 49, 53, 57, 44, 14],⟨areaIndex (1,2,7),true,(19123/200000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 33, 59, 44, 11, 40, 16],⟨areaIndex (1,7,9),true,(48293/500000)⟩⟩, .regular ⟨.polynomial 15,[70, 68, 9],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 9, 42],⟨areaIndex (0,3,9),true,(317103/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 61, 53],⟨areaIndex (1,2,3),true,(56323/200000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 10, 36],⟨areaIndex (2,5,9),true,(282119/1000000)⟩⟩, .regular ⟨.polynomial 19,[14, 45, 38],⟨areaIndex (3,5,9),true,(72043/200000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 42, 39],⟨areaIndex (4,5,9),true,(32989/100000)⟩⟩, .regular ⟨.polynomial 21,[55],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (2,5,9),false,(67011/100000)⟩⟩, .regular ⟨.polynomial 23,[52],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(67011/100000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (4,5,9),true,(32989/100000)⟩, ⟨areaIndex (3,5,9),true,(72043/200000)⟩, ⟨areaIndex (2,5,9),true,(282119/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(56323/200000)⟩, ⟨areaIndex (0,3,9),true,(317103/1000000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩,
   ⟨areaIndex (1,7,9),true,(48293/500000)⟩, ⟨areaIndex (1,2,7),true,(19123/200000)⟩, ⟨areaIndex (2,4,8),true,(10247/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6],⟨areaIndex (1,2,5),true,(56323/200000)⟩⟩, .regular ⟨.polynomial 25,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[41, 62, 14, 15, 39, 37],⟨areaIndex (0,5,7),false,(193377/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[39, 21, 80, 82, 10, 79],⟨areaIndex (0,8,9),true,(247/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[38, 54, 21, 16, 92, 10, 74],⟨areaIndex (1,2,7),true,(29847/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 49, 78, 80, 13, 58, 57],⟨areaIndex (3,4,8),true,(5823/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[36, 56, 15, 74, 92, 14, 82],⟨areaIndex (0,4,7),true,(335079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[37, 57, 16, 75, 90, 86, 3],⟨areaIndex (0,7,8),true,(97029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,5, false⟩,[38, 58, 17, 76, 75, 61, 11],⟨areaIndex (4,5,7),true,(148869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[39, 59, 18, 77, 75, 3, 54],⟨areaIndex (4,7,8),true,(120791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[39, 58, 75, 76, 5, 69, 67],⟨areaIndex (2,7,8),true,(115451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[40, 59, 76, 77, 81, 69, 16],⟨areaIndex (2,8,9),true,(66327/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(66327/500000)⟩, ⟨areaIndex (2,7,8),true,(115451/1000000)⟩, ⟨areaIndex (4,7,8),true,(120791/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(148869/1000000)⟩, ⟨areaIndex (0,7,8),true,(97029/1000000)⟩, ⟨areaIndex (0,4,7),true,(335079/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(5823/50000)⟩, ⟨areaIndex (1,2,7),true,(29847/250000)⟩, ⟨areaIndex (0,8,9),true,(247/2000)⟩,
   ⟨areaIndex (0,5,7),false,(193377/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(56323/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[41, 60, 77, 78, 80, 64, 31],⟨areaIndex (3,7,8),true,(20317/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[41, 59, 22, 27, 12, 15, 14],⟨areaIndex (2,5,7),false,(303731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 62, 70, 25, 102, 100, 99],⟨areaIndex (0,1,8),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 59, 4, 71, 77, 68, 67],⟨areaIndex (3,4,8),true,(4859/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 58, 4, 72, 77, 20],⟨areaIndex (3,5,8),true,(146307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[17, 60, 67, 36, 23, 16, 87],⟨areaIndex (1,2,7),true,(137569/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 59],⟨areaIndex (0,4,9),true,(696879/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 63],⟨areaIndex (2,3,5),true,(140287/200000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 97, 86],⟨areaIndex (0,1,4),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 29,[100, 98, 5],⟨areaIndex (0,3,4),true,(12299/40000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 90, 82],⟨areaIndex (1,2,3),true,(323569/1000000)⟩⟩, .regular ⟨.polynomial 31,[79, 12, 67],⟨areaIndex (2,5,7),true,(301451/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(301451/1000000)⟩, ⟨areaIndex (1,2,3),true,(323569/1000000)⟩, ⟨areaIndex (0,3,4),true,(12299/40000)⟩,
   ⟨areaIndex (0,1,4),true,(302991/1000000)⟩, ⟨areaIndex (2,3,5),true,(140287/200000)⟩, ⟨areaIndex (0,4,9),true,(696879/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(137569/1000000)⟩, ⟨areaIndex (3,5,8),true,(146307/1000000)⟩, ⟨areaIndex (3,4,8),true,(4859/40000)⟩,
   ⟨areaIndex (0,1,8),true,(116991/1000000)⟩, ⟨areaIndex (2,5,7),false,(303731/500000)⟩, ⟨areaIndex (3,7,8),true,(20317/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[80, 12, 66],⟨areaIndex (2,5,9),true,(159327/500000)⟩⟩, .regular ⟨.polynomial 33,[16, 71, 68],⟨areaIndex (4,5,9),true,(334869/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 72, 67],⟨areaIndex (4,8,9),true,(306791/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 80, 96, 89, 25],⟨areaIndex (1,3,4),true,(109803/500000)⟩⟩,
   .regular ⟨.polynomial 4,[97, 88, 96, 8, 60],⟨areaIndex (3,5,7),true,(43803/250000)⟩⟩, .regular ⟨.polynomial 35,[28, 12, 98, 85, 27],⟨areaIndex (1,5,8),true,(107569/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 105, 10, 15, 29, 109, 61],⟨areaIndex (0,2,8),true,(139717/1000000)⟩⟩, .regular ⟨.polynomial 8,[74, 3, 77, 100, 5, 99, 61],⟨areaIndex (4,5,7),true,(76661/500000)⟩⟩,
   .regular ⟨.polynomial 37,[120, 84, 9, 25, 119, 91, 71],⟨areaIndex (1,4,7),true,(30259/200000)⟩⟩, .regular ⟨.polynomial 38,[32, 6, 8, 99, 103, 81, 60],⟨areaIndex (2,4,8),true,(16359/125000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 77, 103, 88, 33, 84, 32],⟨areaIndex (1,7,9),true,(31049/250000)⟩⟩, .regular ⟨.polynomial 19,[6, 85, 78],⟨areaIndex (3,5,9),true,(90303/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(90303/250000)⟩, ⟨areaIndex (1,7,9),true,(31049/250000)⟩, ⟨areaIndex (2,4,8),true,(16359/125000)⟩,
   ⟨areaIndex (1,4,7),true,(30259/200000)⟩, ⟨areaIndex (4,5,7),true,(76661/500000)⟩, ⟨areaIndex (0,2,8),true,(139717/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(107569/1000000)⟩, ⟨areaIndex (3,5,7),true,(43803/250000)⟩, ⟨areaIndex (1,3,4),true,(109803/500000)⟩,
   ⟨areaIndex (4,8,9),true,(306791/1000000)⟩, ⟨areaIndex (4,5,9),true,(334869/1000000)⟩, ⟨areaIndex (2,5,9),true,(159327/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[4, 82, 79],⟨areaIndex (4,5,9),true,(169661/500000)⟩⟩, .regular ⟨.polynomial 22,[0],⟨areaIndex (2,5,9),false,(330339/500000)⟩⟩,
   .regular ⟨.polynomial 24,[15],⟨areaIndex (1,2,5),true,(323569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[71, 99, 107, 21, 24, 8, 118],⟨areaIndex (0,7,8),true,(4099/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[70, 90, 5, 108, 19, 18, 21],⟨areaIndex (0,4,7),true,(17791/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[71, 91, 6, 109, 107, 25, 14],⟨areaIndex (4,7,8),true,(31567/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[71, 90, 12, 108, 24, 101, 18],⟨areaIndex (2,7,8),true,(59873/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[72, 91, 13, 109, 113, 101, 18],⟨areaIndex (2,8,9),true,(34899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[73, 92, 14, 110, 112, 96, 15],⟨areaIndex (3,7,8),true,(10169/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[73, 91, 10, 12, 6, 47, 7],⟨areaIndex (2,5,7),false,(599921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[48, 94, 102, 12, 134, 25, 131],⟨areaIndex (0,1,8),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 91, 4, 103, 109, 100, 99],⟨areaIndex (3,4,8),true,(121833/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(121833/1000000)⟩, ⟨areaIndex (0,1,8),true,(60043/500000)⟩, ⟨areaIndex (2,5,7),false,(599921/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(10169/100000)⟩, ⟨areaIndex (2,8,9),true,(34899/250000)⟩, ⟨areaIndex (2,7,8),true,(59873/500000)⟩,
   ⟨areaIndex (4,7,8),true,(31567/250000)⟩, ⟨areaIndex (0,4,7),true,(17791/50000)⟩, ⟨areaIndex (0,7,8),true,(4099/40000)⟩,
   ⟨areaIndex (1,2,5),true,(323569/1000000)⟩, ⟨areaIndex (2,5,9),false,(330339/500000)⟩, ⟨areaIndex (4,5,9),true,(169661/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 90, 4, 104, 28, 12],⟨areaIndex (3,5,8),true,(74791/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[49, 92, 99, 20, 26, 10, 119],⟨areaIndex (1,2,7),true,(147483/1000000)⟩⟩,
   .support 39 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [29, 86] ⟨areaIndex (0,1,3),true,(178263/1000000)⟩, .regular ⟨.polynomial 26,[11, 92],⟨areaIndex (0,4,9),true,(28093/40000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 96],⟨areaIndex (2,3,5),true,(35077/50000)⟩⟩, .regular ⟨.polynomial 28,[6, 130, 119],⟨areaIndex (0,1,4),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 29,[133, 131, 6],⟨areaIndex (0,3,4),true,(307833/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 123, 115],⟨areaIndex (1,2,3),true,(333483/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[112, 13, 100],⟨areaIndex (2,5,7),true,(152873/500000)⟩⟩, .regular ⟨.polynomial 32,[113, 13, 99],⟨areaIndex (2,5,9),true,(81399/250000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 104, 99],⟨areaIndex (4,8,9),true,(78067/250000)⟩⟩, .regular ⟨.polynomial 3,[3, 112, 128, 121, 57],⟨areaIndex (1,3,4),true,(110311/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(110311/500000)⟩, ⟨areaIndex (4,8,9),true,(78067/250000)⟩, ⟨areaIndex (2,5,9),true,(81399/250000)⟩,
   ⟨areaIndex (2,5,7),true,(152873/500000)⟩, ⟨areaIndex (1,2,3),true,(333483/1000000)⟩, ⟨areaIndex (0,3,4),true,(307833/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(153043/500000)⟩, ⟨areaIndex (2,3,5),true,(35077/50000)⟩, ⟨areaIndex (0,4,9),true,(28093/40000)⟩,
   ⟨areaIndex (0,1,3),true,(178263/1000000)⟩, ⟨areaIndex (1,2,7),true,(147483/1000000)⟩, ⟨areaIndex (3,5,8),true,(74791/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 4,[129, 120, 128, 7, 92],⟨areaIndex (3,5,7),true,(87613/500000)⟩⟩, .regular ⟨.polynomial 35,[22, 12, 130, 117, 59],⟨areaIndex (1,5,8),true,(23101/200000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 137, 9, 15, 23, 141, 93],⟨areaIndex (0,2,8),true,(146793/1000000)⟩⟩, .regular ⟨.polynomial 8,[106, 3, 109, 132, 26, 131, 93],⟨areaIndex (4,5,7),true,(38511/250000)⟩⟩,
   .regular ⟨.polynomial 37,[152, 116, 8, 23, 13, 123, 103],⟨areaIndex (1,4,7),true,(32737/200000)⟩⟩, .regular ⟨.polynomial 38,[26, 6, 7, 131, 135, 113, 92],⟨areaIndex (2,4,8),true,(146921/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 109, 135, 120, 27, 116, 64],⟨areaIndex (1,7,9),true,(64757/500000)⟩⟩, .regular ⟨.polynomial 40,[1, 123, 115],⟨areaIndex (2,4,5),true,(332921/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 118, 111],⟨areaIndex (3,5,9),true,(180613/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 115, 112],⟨areaIndex (4,5,9),true,(85011/250000)⟩⟩,
   .regular ⟨.polynomial 22,[0],⟨areaIndex (2,5,9),false,(164989/250000)⟩⟩, .regular ⟨.polynomial 24,[15],⟨areaIndex (1,2,5),true,(333483/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(333483/1000000)⟩, ⟨areaIndex (2,5,9),false,(164989/250000)⟩, ⟨areaIndex (4,5,9),true,(85011/250000)⟩,
   ⟨areaIndex (3,5,9),true,(180613/500000)⟩, ⟨areaIndex (2,4,5),true,(332921/1000000)⟩, ⟨areaIndex (1,7,9),true,(64757/500000)⟩,
   ⟨areaIndex (2,4,8),true,(146921/1000000)⟩, ⟨areaIndex (1,4,7),true,(32737/200000)⟩, ⟨areaIndex (4,5,7),true,(38511/250000)⟩,
   ⟨areaIndex (0,2,8),true,(146793/1000000)⟩, ⟨areaIndex (1,5,8),true,(23101/200000)⟩, ⟨areaIndex (3,5,7),true,(87613/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[104, 132, 140, 22, 25, 9, 151],⟨areaIndex (0,7,8),true,(51919/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[103, 123, 6, 141, 19, 18, 21],⟨areaIndex (0,4,7),true,(71751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[104, 124, 7, 142, 140, 26, 15],⟨areaIndex (4,7,8),true,(127273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[104, 123, 13, 141, 25, 134, 18],⟨areaIndex (2,7,8),true,(3789/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[105, 124, 14, 142, 146, 134, 18],⟨areaIndex (2,8,9),true,(17751/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[106, 125, 15, 143, 145, 129, 16],⟨areaIndex (3,7,8),true,(25423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[106, 124, 11, 13, 6, 80, 7],⟨areaIndex (2,5,7),false,(119577/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[81, 127, 135, 13, 167, 25, 164],⟨areaIndex (0,1,8),true,(24097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 124, 4, 136, 142, 133, 132],⟨areaIndex (3,4,8),true,(121931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 123, 4, 137, 28, 12],⟨areaIndex (3,5,8),true,(149763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[11, 124, 5, 138, 14, 12],⟨areaIndex (4,5,8),true,(94833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[83, 126, 133, 22, 27, 11, 153],⟨areaIndex (1,2,7),true,(5993/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(5993/40000)⟩, ⟨areaIndex (4,5,8),true,(94833/1000000)⟩, ⟨areaIndex (3,5,8),true,(149763/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(121931/1000000)⟩, ⟨areaIndex (0,1,8),true,(24097/200000)⟩, ⟨areaIndex (2,5,7),false,(119577/200000)⟩,
   ⟨areaIndex (3,7,8),true,(25423/250000)⟩, ⟨areaIndex (2,8,9),true,(17751/125000)⟩, ⟨areaIndex (2,7,8),true,(3789/31250)⟩,
   ⟨areaIndex (4,7,8),true,(127273/1000000)⟩, ⟨areaIndex (0,4,7),true,(71751/200000)⟩, ⟨areaIndex (0,7,8),true,(51919/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 39 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [30, 120] ⟨areaIndex (0,1,3),true,(45021/250000)⟩, .regular ⟨.polynomial 26,[12, 126],⟨areaIndex (0,4,9),true,(87961/125000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 130],⟨areaIndex (2,3,5),true,(350771/500000)⟩⟩, .regular ⟨.polynomial 28,[7, 164, 153],⟨areaIndex (0,1,4),true,(61297/200000)⟩⟩,
   .regular ⟨.polynomial 29,[167, 165, 7],⟨areaIndex (0,3,4),true,(307931/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 157, 149],⟨areaIndex (1,2,3),true,(13433/40000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 146, 7],⟨areaIndex (2,4,5),true,(167377/500000)⟩⟩, .regular ⟨.polynomial 31,[147, 15, 135],⟨areaIndex (2,5,7),true,(19203/62500)⟩⟩,
   .regular ⟨.polynomial 32,[148, 15, 134],⟨areaIndex (2,5,9),true,(41001/125000)⟩⟩, .regular ⟨.polynomial 34,[18, 139, 134],⟨areaIndex (4,8,9),true,(313273/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 147, 163, 156, 92],⟨areaIndex (1,3,4),true,(220863/1000000)⟩⟩, .regular ⟨.polynomial 35,[23, 13, 164, 151, 93],⟨areaIndex (1,5,8),true,(117207/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(117207/1000000)⟩, ⟨areaIndex (1,3,4),true,(220863/1000000)⟩, ⟨areaIndex (4,8,9),true,(313273/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(41001/125000)⟩, ⟨areaIndex (2,5,7),true,(19203/62500)⟩, ⟨areaIndex (2,4,5),true,(167377/500000)⟩,
   ⟨areaIndex (1,2,3),true,(13433/40000)⟩, ⟨areaIndex (0,3,4),true,(307931/1000000)⟩, ⟨areaIndex (0,1,4),true,(61297/200000)⟩,
   ⟨areaIndex (2,3,5),true,(350771/500000)⟩, ⟨areaIndex (0,4,9),true,(87961/125000)⟩, ⟨areaIndex (0,1,3),true,(45021/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[5, 138, 152, 26, 25],⟨areaIndex (4,5,8),true,(95091/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 172, 10, 17, 25, 176, 128],⟨areaIndex (0,2,8),true,(148227/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[141, 3, 144, 167, 28, 166, 128],⟨areaIndex (4,5,7),true,(38543/250000)⟩⟩, .regular ⟨.polynomial 37,[187, 151, 9, 25, 14, 158, 138],⟨areaIndex (1,4,7),true,(82973/500000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 6, 7, 166, 170, 3, 127],⟨areaIndex (2,4,8),true,(150961/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 144, 170, 155, 29, 151, 99],⟨areaIndex (1,7,9),true,(130771/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[168, 6, 5],⟨areaIndex (1,4,5),true,(152649/500000)⟩⟩, .regular ⟨.polynomial 40,[2, 159, 6],⟨areaIndex (2,4,5),true,(84763/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 150, 147],⟨areaIndex (4,5,9),true,(85043/250000)⟩⟩, .regular ⟨.polynomial 22,[0],⟨areaIndex (2,5,9),false,(164957/250000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (1,2,5),true,(13433/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[139, 167, 175, 23, 27, 9, 186],⟨areaIndex (0,7,8),true,(104083/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(104083/1000000)⟩, ⟨areaIndex (1,2,5),true,(13433/40000)⟩, ⟨areaIndex (2,5,9),false,(164957/250000)⟩,
   ⟨areaIndex (4,5,9),true,(85043/250000)⟩, ⟨areaIndex (2,4,5),true,(84763/250000)⟩, ⟨areaIndex (1,4,5),true,(152649/500000)⟩,
   ⟨areaIndex (1,7,9),true,(130771/1000000)⟩, ⟨areaIndex (2,4,8),true,(150961/1000000)⟩, ⟨areaIndex (1,4,7),true,(82973/500000)⟩,
   ⟨areaIndex (4,5,7),true,(38543/250000)⟩, ⟨areaIndex (0,2,8),true,(148227/1000000)⟩, ⟨areaIndex (4,5,8),true,(95091/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[140, 168, 176, 24, 5, 4, 161],⟨areaIndex (4,5,7),true,(154421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[139, 159, 7, 177, 21, 20, 23],⟨areaIndex (0,4,7),true,(359229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[140, 160, 8, 178, 176, 29, 16],⟨areaIndex (4,7,8),true,(5099/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[140, 14, 15, 177, 27, 170, 19],⟨areaIndex (2,7,8),true,(12179/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[141, 15, 16, 178, 182, 170, 19],⟨areaIndex (2,8,9),true,(71311/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[141, 159, 11, 13, 6, 115, 7],⟨areaIndex (2,5,7),false,(119491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[116, 17, 170, 13, 202, 26, 199],⟨areaIndex (0,1,8),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 159, 3, 171, 177, 168, 167],⟨areaIndex (3,4,8),true,(3811/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 158, 3, 172, 29, 47],⟨areaIndex (3,5,8),true,(4681/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[11, 159, 4, 173, 13, 12],⟨areaIndex (4,5,8),true,(95733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[118, 161, 168, 57, 28, 11, 188],⟨areaIndex (1,2,7),true,(150379/1000000)⟩⟩, .support 39 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [31, 155] ⟨areaIndex (0,1,3),true,(180319/1000000)⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(180319/1000000)⟩, ⟨areaIndex (1,2,7),true,(150379/1000000)⟩, ⟨areaIndex (4,5,8),true,(95733/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(4681/31250)⟩, ⟨areaIndex (3,4,8),true,(3811/31250)⟩, ⟨areaIndex (0,1,8),true,(15067/125000)⟩,
   ⟨areaIndex (2,5,7),false,(119491/200000)⟩, ⟨areaIndex (2,8,9),true,(71311/500000)⟩, ⟨areaIndex (2,7,8),true,(12179/100000)⟩,
   ⟨areaIndex (4,7,8),true,(5099/40000)⟩, ⟨areaIndex (0,4,7),true,(359229/1000000)⟩, ⟨areaIndex (4,5,7),true,(154421/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[12, 161],⟨areaIndex (0,4,9),true,(703933/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 198, 187],⟨areaIndex (0,1,4),true,(38317/125000)⟩⟩,
   .regular ⟨.polynomial 29,[201, 199, 6],⟨areaIndex (0,3,4),true,(19247/62500)⟩⟩, .regular ⟨.polynomial 30,[4, 191, 183],⟨areaIndex (1,2,3),true,(336379/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[23, 180, 6],⟨areaIndex (2,4,5),true,(169847/500000)⟩⟩, .regular ⟨.polynomial 31,[181, 13, 169],⟨areaIndex (2,5,7),true,(30779/100000)⟩⟩,
   .regular ⟨.polynomial 32,[182, 13, 168],⟨areaIndex (2,5,9),true,(164311/500000)⟩⟩, .regular ⟨.polynomial 33,[18, 173, 170],⟨areaIndex (4,5,9),true,(340421/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 174, 169],⟨areaIndex (4,8,9),true,(12539/40000)⟩⟩, .regular ⟨.polynomial 35,[22, 12, 198, 185, 127],⟨areaIndex (1,5,8),true,(29401/250000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 172, 186, 2, 24],⟨areaIndex (4,5,8),true,(95859/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 206, 44, 16, 24, 210, 162],⟨areaIndex (0,2,8),true,(18567/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(18567/125000)⟩, ⟨areaIndex (4,5,8),true,(95859/1000000)⟩, ⟨areaIndex (1,5,8),true,(29401/250000)⟩,
   ⟨areaIndex (4,8,9),true,(12539/40000)⟩, ⟨areaIndex (4,5,9),true,(340421/1000000)⟩, ⟨areaIndex (2,5,9),true,(164311/500000)⟩,
   ⟨areaIndex (2,5,7),true,(30779/100000)⟩, ⟨areaIndex (2,4,5),true,(169847/500000)⟩, ⟨areaIndex (1,2,3),true,(336379/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(19247/62500)⟩, ⟨areaIndex (0,1,4),true,(38317/125000)⟩, ⟨areaIndex (0,4,9),true,(703933/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[220, 184, 8, 22, 12, 191, 171],⟨areaIndex (1,4,7),true,(166379/1000000)⟩⟩, .regular ⟨.polynomial 38,[26, 4, 6, 199, 203, 2, 160],⟨areaIndex (2,4,8),true,(75969/500000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 177, 203, 188, 27, 184, 132],⟨areaIndex (1,7,9),true,(131067/1000000)⟩⟩, .regular ⟨.polynomial 43,[201, 5, 4],⟨areaIndex (1,4,5),true,(306463/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 192, 5],⟨areaIndex (2,4,5),true,(340797/1000000)⟩⟩, .regular ⟨.polynomial 22,[9],⟨areaIndex (2,5,9),false,(659579/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14],⟨areaIndex (1,2,5),true,(336379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[171, 199, 207, 20, 24, 7, 218],⟨areaIndex (0,7,8),true,(26033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[172, 200, 208, 21, 4, 3, 193],⟨areaIndex (4,5,7),true,(154811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[171, 191, 6, 209, 19, 18, 20],⟨areaIndex (0,4,7),true,(359301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[172, 192, 7, 210, 208, 26, 13],⟨areaIndex (4,7,8),true,(63759/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[172, 12, 13, 209, 24, 202, 17],⟨areaIndex (2,7,8),true,(121957/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(121957/1000000)⟩, ⟨areaIndex (4,7,8),true,(63759/500000)⟩, ⟨areaIndex (0,4,7),true,(359301/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(154811/1000000)⟩, ⟨areaIndex (0,7,8),true,(26033/250000)⟩, ⟨areaIndex (1,2,5),true,(336379/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(659579/1000000)⟩, ⟨areaIndex (2,4,5),true,(340797/1000000)⟩, ⟨areaIndex (1,4,5),true,(306463/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(131067/1000000)⟩, ⟨areaIndex (2,4,8),true,(75969/500000)⟩, ⟨areaIndex (1,4,7),true,(166379/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[173, 13, 14, 210, 214, 202, 17],⟨areaIndex (2,8,9),true,(142771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[173, 191, 10, 12, 6, 147, 7],⟨areaIndex (2,5,7),false,(597319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[148, 15, 202, 12, 234, 24, 231],⟨areaIndex (0,1,8),true,(120543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 191, 3, 203, 209, 200, 199],⟨areaIndex (3,4,8),true,(121959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 190, 3, 204, 61, 79],⟨areaIndex (3,5,8),true,(149849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[11, 191, 4, 205, 12, 21],⟨areaIndex (4,5,8),true,(96051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[150, 193, 200, 89, 26, 11, 220],⟨areaIndex (1,2,7),true,(15051/100000)⟩⟩, .support 39 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [29, 187] ⟨areaIndex (0,1,3),true,(180349/1000000)⟩,
   .regular ⟨.polynomial 26,[12, 193],⟨areaIndex (0,4,9),true,(351991/500000)⟩⟩, .regular ⟨.polynomial 28,[6, 230, 219],⟨areaIndex (0,1,4),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[233, 231, 6],⟨areaIndex (0,3,4),true,(307959/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 223, 215],⟨areaIndex (1,2,3),true,(33651/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(33651/100000)⟩, ⟨areaIndex (0,3,4),true,(307959/1000000)⟩, ⟨areaIndex (0,1,4),true,(306543/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(351991/500000)⟩, ⟨areaIndex (0,1,3),true,(180349/1000000)⟩, ⟨areaIndex (1,2,7),true,(15051/100000)⟩,
   ⟨areaIndex (4,5,8),true,(96051/1000000)⟩, ⟨areaIndex (3,5,8),true,(149849/1000000)⟩, ⟨areaIndex (3,4,8),true,(121959/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(120543/1000000)⟩, ⟨areaIndex (2,5,7),false,(597319/1000000)⟩, ⟨areaIndex (2,8,9),true,(142771/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[22, 212, 6],⟨areaIndex (2,4,5),true,(340989/1000000)⟩⟩, .regular ⟨.polynomial 31,[213, 13, 201],⟨areaIndex (2,5,7),true,(307957/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[214, 13, 200],⟨areaIndex (2,5,9),true,(328771/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 205, 202],⟨areaIndex (4,5,9),true,(340811/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 206, 201],⟨areaIndex (4,8,9),true,(156759/500000)⟩⟩, .regular ⟨.polynomial 35,[22, 12, 230, 217, 159],⟨areaIndex (1,5,8),true,(117717/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 204, 218, 2, 24],⟨areaIndex (4,5,8),true,(96133/1000000)⟩⟩, .regular ⟨.polynomial 37,[251, 215, 7, 21, 11, 222, 202],⟨areaIndex (1,4,7),true,(166463/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[25, 3, 5, 230, 234, 1, 191],⟨areaIndex (2,4,8),true,(9511/62500)⟩⟩, .regular ⟨.polynomial 14,[9, 208, 234, 219, 26, 215, 163],⟨areaIndex (1,7,9),true,(65569/500000)⟩⟩,
   .regular ⟨.polynomial 43,[232, 4, 3],⟨areaIndex (1,4,5),true,(6137/20000)⟩⟩, .regular ⟨.polynomial 40,[2, 223, 4],⟨areaIndex (2,4,5),true,(341309/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(341309/1000000)⟩, ⟨areaIndex (1,4,5),true,(6137/20000)⟩, ⟨areaIndex (1,7,9),true,(65569/500000)⟩,
   ⟨areaIndex (2,4,8),true,(9511/62500)⟩, ⟨areaIndex (1,4,7),true,(166463/1000000)⟩, ⟨areaIndex (4,5,8),true,(96133/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(117717/1000000)⟩, ⟨areaIndex (4,8,9),true,(156759/500000)⟩, ⟨areaIndex (4,5,9),true,(340811/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(328771/1000000)⟩, ⟨areaIndex (2,5,7),true,(307957/1000000)⟩, ⟨areaIndex (2,4,5),true,(340989/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 22,[8],⟨areaIndex (2,5,9),false,(659189/1000000)⟩⟩, .regular ⟨.polynomial 24,[13],⟨areaIndex (1,2,5),true,(33651/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[202, 230, 238, 19, 3, 2, 223],⟨areaIndex (4,5,7),true,(154931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[201, 221, 5, 239, 17, 16, 18],⟨areaIndex (0,4,7),true,(359313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[202, 222, 6, 240, 238, 24, 11],⟨areaIndex (4,7,8),true,(15941/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[202, 10, 11, 239, 22, 232, 15],⟨areaIndex (2,7,8),true,(122007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[203, 11, 12, 240, 244, 232, 15],⟨areaIndex (2,8,9),true,(142811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[203, 221, 9, 11, 5, 177, 6],⟨areaIndex (2,5,7),false,(23889/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 220, 2, 232, 238, 229, 228],⟨areaIndex (3,4,8),true,(121963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[8, 219, 2, 233, 90, 108],⟨areaIndex (3,5,8),true,(149937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[9, 220, 3, 234, 10, 18],⟨areaIndex (4,5,8),true,(19247/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[179, 222, 229, 118, 23, 9, 249],⟨areaIndex (1,2,7),true,(150541/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(150541/1000000)⟩, ⟨areaIndex (4,5,8),true,(19247/200000)⟩, ⟨areaIndex (3,5,8),true,(149937/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(121963/1000000)⟩, ⟨areaIndex (2,5,7),false,(23889/40000)⟩, ⟨areaIndex (2,8,9),true,(142811/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(122007/1000000)⟩, ⟨areaIndex (4,7,8),true,(15941/125000)⟩, ⟨areaIndex (0,4,7),true,(359313/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(154931/1000000)⟩, ⟨areaIndex (1,2,5),true,(33651/100000)⟩, ⟨areaIndex (2,5,9),false,(659189/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.support 39 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [26, 216] ⟨areaIndex (0,1,3),true,(180353/1000000)⟩, .regular ⟨.polynomial 30,[1, 249, 241],⟨areaIndex (1,2,3),true,(336541/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 238, 3],⟨areaIndex (2,4,5),true,(341411/1000000)⟩⟩, .regular ⟨.polynomial 31,[239, 9, 227],⟨areaIndex (2,5,7),true,(308007/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[240, 9, 226],⟨areaIndex (2,5,9),true,(328811/1000000)⟩⟩, .regular ⟨.polynomial 33,[14, 231, 228],⟨areaIndex (4,5,9),true,(340931/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 232, 227],⟨areaIndex (4,8,9),true,(39191/125000)⟩⟩, .regular ⟨.polynomial 35,[17, 9, 256, 243, 185],⟨areaIndex (1,5,8),true,(117771/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 230, 244, 2, 19],⟨areaIndex (4,5,8),true,(48133/500000)⟩⟩, .regular ⟨.polynomial 37,[277, 241, 7, 17, 8, 248, 228],⟨areaIndex (1,4,7),true,(166481/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 3, 5, 256, 260, 1, 217],⟨areaIndex (2,4,8),true,(1903/12500)⟩⟩, .regular ⟨.polynomial 14,[9, 234, 260, 245, 21, 241, 189],⟨areaIndex (1,7,9),true,(65577/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(65577/500000)⟩, ⟨areaIndex (2,4,8),true,(1903/12500)⟩, ⟨areaIndex (1,4,7),true,(166481/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(48133/500000)⟩, ⟨areaIndex (1,5,8),true,(117771/1000000)⟩, ⟨areaIndex (4,8,9),true,(39191/125000)⟩,
   ⟨areaIndex (4,5,9),true,(340931/1000000)⟩, ⟨areaIndex (2,5,9),true,(328811/1000000)⟩, ⟨areaIndex (2,5,7),true,(308007/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(341411/1000000)⟩, ⟨areaIndex (1,2,3),true,(336541/1000000)⟩, ⟨areaIndex (0,1,3),true,(180353/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[258, 4, 3],⟨areaIndex (1,4,5),true,(307037/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 249, 4],⟨areaIndex (2,4,5),true,(170753/500000)⟩⟩,
   .regular ⟨.polynomial 22,[8],⟨areaIndex (2,5,9),false,(659069/1000000)⟩⟩, .regular ⟨.polynomial 24,[13],⟨areaIndex (1,2,5),true,(336541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[228, 256, 264, 16, 3, 2, 249],⟨areaIndex (4,5,7),true,(154983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[227, 247, 5, 265, 263, 20, 10],⟨areaIndex (4,7,8),true,(12753/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[227, 9, 10, 264, 18, 257, 14],⟨areaIndex (2,7,8),true,(15253/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[228, 10, 11, 265, 269, 257, 14],⟨areaIndex (2,8,9),true,(71413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[228, 246, 8, 10, 4, 202, 5],⟨areaIndex (2,5,7),false,(298599/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 245, 2, 257, 263, 254, 253],⟨areaIndex (3,4,8),true,(24393/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[7, 244, 2, 258, 115, 133],⟨areaIndex (3,5,8),true,(29993/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[8, 245, 3, 259, 9, 17],⟨areaIndex (4,5,8),true,(96297/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(96297/1000000)⟩, ⟨areaIndex (3,5,8),true,(29993/200000)⟩, ⟨areaIndex (3,4,8),true,(24393/200000)⟩,
   ⟨areaIndex (2,5,7),false,(298599/500000)⟩, ⟨areaIndex (2,8,9),true,(71413/500000)⟩, ⟨areaIndex (2,7,8),true,(15253/125000)⟩,
   ⟨areaIndex (4,7,8),true,(12753/100000)⟩, ⟨areaIndex (4,5,7),true,(154983/1000000)⟩, ⟨areaIndex (1,2,5),true,(336541/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(659069/1000000)⟩, ⟨areaIndex (2,4,5),true,(170753/500000)⟩, ⟨areaIndex (1,4,5),true,(307037/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[204, 247, 254, 143, 22, 8, 274],⟨areaIndex (1,2,7),true,(37637/250000)⟩⟩, .regular ⟨.polynomial 30,[0, 273, 265],⟨areaIndex (1,2,3),true,(84137/250000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 262, 2],⟨areaIndex (2,4,5),true,(341537/1000000)⟩⟩, .regular ⟨.polynomial 32,[263, 7, 249],⟨areaIndex (2,5,9),true,(164413/500000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 254, 251],⟨areaIndex (4,5,9),true,(340983/1000000)⟩⟩, .regular ⟨.polynomial 34,[11, 255, 250],⟨areaIndex (4,8,9),true,(31353/100000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 7, 279, 266, 208],⟨areaIndex (1,5,8),true,(117787/1000000)⟩⟩, .regular ⟨.polynomial 42,[4, 253, 267, 2, 16],⟨areaIndex (4,5,8),true,(96309/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 2, 4, 278, 282, 0, 239],⟨areaIndex (2,4,8),true,(152257/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 256, 282, 267, 17, 263, 211],⟨areaIndex (1,7,9),true,(65579/500000)⟩⟩,
   .regular ⟨.polynomial 43,[280, 3, 2],⟨areaIndex (1,4,5),true,(38387/125000)⟩⟩, .regular ⟨.polynomial 40,[2, 271, 3],⟨areaIndex (2,4,5),true,(170783/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(170783/500000)⟩, ⟨areaIndex (1,4,5),true,(38387/125000)⟩, ⟨areaIndex (1,7,9),true,(65579/500000)⟩,
   ⟨areaIndex (2,4,8),true,(152257/1000000)⟩, ⟨areaIndex (4,5,8),true,(96309/1000000)⟩, ⟨areaIndex (1,5,8),true,(117787/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(31353/100000)⟩, ⟨areaIndex (4,5,9),true,(340983/1000000)⟩, ⟨areaIndex (2,5,9),true,(164413/500000)⟩,
   ⟨areaIndex (2,4,5),true,(341537/1000000)⟩, ⟨areaIndex (1,2,3),true,(84137/250000)⟩, ⟨areaIndex (1,2,7),true,(37637/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[7],⟨areaIndex (2,5,9),false,(659017/1000000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (1,2,5),true,(84137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[250, 278, 286, 13, 3, 2, 271],⟨areaIndex (4,5,7),true,(154999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[249, 269, 5, 287, 285, 17, 9],⟨areaIndex (4,7,8),true,(127531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[249, 8, 9, 286, 290, 278, 12],⟨areaIndex (2,8,9),true,(142831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[4, 263, 0, 277, 134, 152],⟨areaIndex (3,5,8),true,(149977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[5, 264, 1, 278, 6, 13],⟨areaIndex (4,5,8),true,(301/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[223, 266, 273, 162, 17, 5, 293],⟨areaIndex (1,2,7),true,(3011/20000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 292, 284],⟨areaIndex (1,2,3),true,(6731/20000)⟩⟩, .regular ⟨.polynomial 41,[12, 281, 2],⟨areaIndex (2,4,5),true,(341577/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[282, 5, 268],⟨areaIndex (2,5,9),true,(328831/1000000)⟩⟩, .regular ⟨.polynomial 33,[8, 273, 270],⟨areaIndex (4,5,9),true,(340999/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(340999/1000000)⟩, ⟨areaIndex (2,5,9),true,(328831/1000000)⟩, ⟨areaIndex (2,4,5),true,(341577/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(6731/20000)⟩, ⟨areaIndex (1,2,7),true,(3011/20000)⟩, ⟨areaIndex (4,5,8),true,(301/3125)⟩,
   ⟨areaIndex (3,5,8),true,(149977/1000000)⟩, ⟨areaIndex (2,8,9),true,(142831/1000000)⟩, ⟨areaIndex (4,7,8),true,(127531/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(154999/1000000)⟩, ⟨areaIndex (1,2,5),true,(84137/250000)⟩, ⟨areaIndex (2,5,9),false,(659017/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 34,[8, 274, 269],⟨areaIndex (4,8,9),true,(313531/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 7, 298, 285, 227],⟨areaIndex (1,5,8),true,(3681/31250)⟩⟩,
   .regular ⟨.polynomial 42,[4, 272, 286, 2, 13],⟨areaIndex (4,5,8),true,(24081/250000)⟩⟩, .regular ⟨.polynomial 38,[13, 2, 4, 297, 301, 0, 258],⟨areaIndex (2,4,8),true,(152261/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[298, 2, 1],⟨areaIndex (1,4,5),true,(76779/250000)⟩⟩, .regular ⟨.polynomial 40,[1, 289, 2],⟨areaIndex (2,4,5),true,(68317/200000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (2,5,9),false,(659001/1000000)⟩⟩, .regular ⟨.polynomial 24,[10],⟨areaIndex (1,2,5),true,(6731/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[268, 296, 304, 12, 3, 2, 289],⟨areaIndex (4,5,7),true,(38751/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[266, 6, 7, 303, 307, 295, 10],⟨areaIndex (2,8,9),true,(142833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[3, 280, 0, 294, 151, 169],⟨areaIndex (3,5,8),true,(7499/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[4, 281, 1, 295, 5, 11],⟨areaIndex (4,5,8),true,(12041/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(12041/125000)⟩, ⟨areaIndex (3,5,8),true,(7499/50000)⟩, ⟨areaIndex (2,8,9),true,(142833/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(38751/250000)⟩, ⟨areaIndex (1,2,5),true,(6731/20000)⟩, ⟨areaIndex (2,5,9),false,(659001/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(68317/200000)⟩, ⟨areaIndex (1,4,5),true,(76779/250000)⟩, ⟨areaIndex (2,4,8),true,(152261/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(24081/250000)⟩, ⟨areaIndex (1,5,8),true,(3681/31250)⟩, ⟨areaIndex (4,8,9),true,(313531/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 44,[319, 315, 1],⟨areaIndex (0,3,5),true,(16799/50000)⟩⟩, .regular ⟨.polynomial 41,[9, 297, 1],⟨areaIndex (2,4,5),true,(341589/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[298, 4, 284],⟨areaIndex (2,5,9),true,(328833/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 289, 286],⟨areaIndex (4,5,9),true,(85251/250000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 5, 313, 300, 242],⟨areaIndex (1,5,8),true,(58897/500000)⟩⟩, .regular ⟨.polynomial 42,[3, 287, 301, 1, 10],⟨areaIndex (4,5,8),true,(96329/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[312, 1, 0],⟨areaIndex (1,4,5),true,(307123/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,5,9),false,(164749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[277, 2, 3, 314, 318, 306, 5],⟨areaIndex (2,8,9),true,(71417/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[1, 291, 0, 305, 162, 180],⟨areaIndex (3,5,8),true,(149981/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(149981/1000000)⟩, ⟨areaIndex (2,8,9),true,(71417/500000)⟩, ⟨areaIndex (2,5,9),false,(164749/250000)⟩,
   ⟨areaIndex (1,4,5),true,(307123/1000000)⟩, ⟨areaIndex (4,5,8),true,(96329/1000000)⟩, ⟨areaIndex (1,5,8),true,(58897/500000)⟩,
   ⟨areaIndex (4,5,9),true,(85251/250000)⟩, ⟨areaIndex (2,5,9),true,(328833/1000000)⟩, ⟨areaIndex (2,4,5),true,(341589/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(16799/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(16799/50000)⟩, ⟨areaIndex (1,4,5),true,(307123/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(149981/1000000)⟩]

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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpppmpStage0
