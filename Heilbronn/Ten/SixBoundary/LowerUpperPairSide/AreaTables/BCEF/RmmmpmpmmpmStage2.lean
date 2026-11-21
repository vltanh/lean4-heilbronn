module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmmmpmpmmpm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmpmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((70989/500000),(7689/10000)), ((27097/250000),(201211/500000)), ((474631/1000000),(881577/1000000)), ((305543/500000),(907/1000)), ((27097/250000),(807403/1000000)), ((305543/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((335781/1000000),(779157/1000000)), ((63511/500000),(557687/1000000)), ((275279/1000000),(221469/250000)), ((367589/1000000),(159649/200000)), ((200597/250000),(1)), ((120279/1000000),(556159/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(729058340637/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(209062576759/250000000000)⟩, ⟨areaIndex (2,3,5),false,(955859317/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(222903/250000)⟩, ⟨areaIndex (1,3,9),false,(175362471063/250000000000)⟩, ⟨areaIndex (1,3,5),false,(247479979/250000000)⟩,
   ⟨areaIndex (1,2,4),false,(773189/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(429011/500000)⟩,
   ⟨areaIndex (0,3,5),false,(429011/500000)⟩, ⟨areaIndex (0,2,5),false,(378206230347/500000000000)⟩, ⟨areaIndex (0,2,4),false,(217761480957/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,5),false,(86321732321/250000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (0,1,2),false,(5945050221/10000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(305543/500000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(1195976457/10000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (729058340637/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (209062576759/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955859317/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (222903/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (175362471063/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (247479979/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (773189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (429011/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (429011/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (378206230347/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (217761480957/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (86321732321/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (5945050221/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (305543/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1195976457/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 1 2 3 5 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 4 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 1 3 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 5 0 3 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,2,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((879721/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,2,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,2,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (4,5,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 1 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,2,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (3,5,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 18],⟨areaIndex (1,7,8),false,(145881/500000)⟩⟩, .regular ⟨.polynomial 1,[4, 39, 18],⟨areaIndex (1,4,8),false,(129903/250000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 41, 46, 43, 6],⟨areaIndex (1,4,7),true,(64501/500000)⟩⟩, .regular ⟨.polynomial 3,[40, 33, 39, 36, 4],⟨areaIndex (2,3,7),true,(6763/62500)⟩⟩,
   .regular ⟨.polynomial 4,[67, 47, 59, 54, 18],⟨areaIndex (2,3,8),true,(109753/1000000)⟩⟩, .regular ⟨.polynomial 5,[54, 22, 46, 37, 5],⟨areaIndex (1,4,8),true,(124117/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 23, 44, 38, 4],⟨areaIndex (2,8,9),true,(9987/100000)⟩⟩, .regular ⟨.polynomial 7,[30, 73, 36, 72, 2, 71, 9],⟨areaIndex (0,1,8),true,(50581/500000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 52, 38, 54, 41, 53, 15],⟨areaIndex (4,5,7),true,(19583/125000)⟩⟩, .regular ⟨.polynomial 9,[39, 52, 37, 54, 38, 53, 16],⟨areaIndex (5,7,8),true,(131739/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 41, 49, 47, 52, 43, 16],⟨areaIndex (3,7,9),true,(4027/40000)⟩⟩, .regular ⟨.polynomial 11,[69, 41, 36, 73, 67, 45, 13],⟨areaIndex (0,4,7),true,(120217/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(120217/1000000)⟩, ⟨areaIndex (3,7,9),true,(4027/40000)⟩, ⟨areaIndex (5,7,8),true,(131739/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(19583/125000)⟩, ⟨areaIndex (0,1,8),true,(50581/500000)⟩, ⟨areaIndex (2,8,9),true,(9987/100000)⟩,
   ⟨areaIndex (1,4,8),true,(124117/1000000)⟩, ⟨areaIndex (2,3,8),true,(109753/1000000)⟩, ⟨areaIndex (2,3,7),true,(6763/62500)⟩,
   ⟨areaIndex (1,4,7),true,(64501/500000)⟩, ⟨areaIndex (1,4,8),false,(129903/250000)⟩, ⟨areaIndex (1,7,8),false,(145881/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 56, 8],⟨areaIndex (1,2,3),true,(4597/15625)⟩⟩, .regular ⟨.polynomial 13,[61, 10, 46],⟨areaIndex (1,2,4),true,(157501/500000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 8, 38],⟨areaIndex (1,3,4),true,(310117/1000000)⟩⟩, .regular ⟨.polynomial 15,[59, 54, 4],⟨areaIndex (1,3,9),true,(11467/40000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 48, 40],⟨areaIndex (2,3,4),true,(295753/1000000)⟩⟩, .regular ⟨.polynomial 17,[50, 47, 8],⟨areaIndex (2,4,5),true,(42833/125000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 11, 35],⟨areaIndex (2,4,9),true,(28587/100000)⟩⟩, .regular ⟨.polynomial 19,[49, 47, 9],⟨areaIndex (2,5,8),true,(317739/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,9),false,(82167/125000)⟩⟩, .regular ⟨.polynomial 21,[40],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 22,[48],⟨areaIndex (3,5,9),false,(786721/1000000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (1,2,5),true,(4597/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(4597/15625)⟩, ⟨areaIndex (3,5,9),false,(786721/1000000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩,
   ⟨areaIndex (2,4,9),false,(82167/125000)⟩, ⟨areaIndex (2,5,8),true,(317739/1000000)⟩, ⟨areaIndex (2,4,9),true,(28587/100000)⟩,
   ⟨areaIndex (2,4,5),true,(42833/125000)⟩, ⟨areaIndex (2,3,4),true,(295753/1000000)⟩, ⟨areaIndex (1,3,9),true,(11467/40000)⟩,
   ⟨areaIndex (1,3,4),true,(310117/1000000)⟩, ⟨areaIndex (1,2,4),true,(157501/500000)⟩, ⟨areaIndex (1,2,3),true,(4597/15625)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[61],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (2,4,5),false,(704247/1000000)⟩⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (2,3,4),false,(82167/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,5, false⟩,[42, 71, 83, 20, 41, 37],⟨areaIndex (0,5,8),false,(351701/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[43, 72, 84, 21, 44, 36],⟨areaIndex (1,2,8),false,(120899/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[44, 73, 85, 22, 93, 17],⟨areaIndex (2,3,8),true,(27867/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[43, 27, 87, 92, 85, 13, 57],⟨areaIndex (4,5,7),true,(21401/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[44, 1, 87, 92, 86, 14, 58],⟨areaIndex (4,5,8),true,(119069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[44, 66, 21, 94, 45, 91],⟨areaIndex (0,3,7),false,(171923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[0, 55, 86, 89, 93, 69, 61],⟨areaIndex (2,8,9),true,(118153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[5, 63, 75, 83, 19, 70, 55],⟨areaIndex (3,7,9),true,(30699/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(30699/250000)⟩, ⟨areaIndex (2,8,9),true,(118153/1000000)⟩, ⟨areaIndex (0,3,7),false,(171923/250000)⟩,
   ⟨areaIndex (4,5,8),true,(119069/1000000)⟩, ⟨areaIndex (4,5,7),true,(21401/125000)⟩, ⟨areaIndex (2,3,8),true,(27867/250000)⟩,
   ⟨areaIndex (1,2,8),false,(120899/200000)⟩, ⟨areaIndex (0,5,8),false,(351701/500000)⟩, ⟨areaIndex (2,3,4),false,(82167/125000)⟩,
   ⟨areaIndex (2,4,5),false,(704247/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,1,4, true⟩,[40, 0, 75, 80, 21, 77],⟨areaIndex (1,4,7),true,(16641/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[40, 54, 75, 31, 13, 10, 15],⟨areaIndex (2,5,8),false,(304933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[11, 6, 68, 71, 50, 96, 95],⟨areaIndex (0,3,7),false,(627341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 7, 69, 72, 22, 75],⟨areaIndex (2,3,7),true,(65351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 8, 70, 73, 12, 14],⟨areaIndex (3,4,7),false,(104827/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 9, 71, 74, 16, 67],⟨areaIndex (3,5,7),false,(65517/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[21, 59, 7, 74, 28, 83],⟨areaIndex (1,4,8),true,(142753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[5, 33, 71, 73, 53, 14],⟨areaIndex (0,5,7),false,(316491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 62, 65, 68, 79, 25, 71],⟨areaIndex (2,8,9),true,(127221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 35, 66, 68, 81, 5],⟨areaIndex (2,3,8),true,(14633/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[23, 62, 66, 69, 102, 99, 97],⟨areaIndex (0,7,8),true,(114987/1000000)⟩⟩, .regular ⟨.polynomial 26,[108, 0, 75],⟨areaIndex (0,2,8),true,(300987/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(300987/1000000)⟩, ⟨areaIndex (0,7,8),true,(114987/1000000)⟩, ⟨areaIndex (2,3,8),true,(14633/125000)⟩,
   ⟨areaIndex (2,8,9),true,(127221/1000000)⟩, ⟨areaIndex (0,5,7),false,(316491/500000)⟩, ⟨areaIndex (1,4,8),true,(142753/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(65517/100000)⟩, ⟨areaIndex (3,4,7),false,(104827/200000)⟩, ⟨areaIndex (2,3,7),true,(65351/500000)⟩,
   ⟨areaIndex (0,3,7),false,(627341/1000000)⟩, ⟨areaIndex (2,5,8),false,(304933/500000)⟩, ⟨areaIndex (1,4,7),true,(16641/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[103, 1, 69],⟨areaIndex (0,3,7),true,(300987/1000000)⟩⟩, .regular ⟨.polynomial 28,[97, 12, 82],⟨areaIndex (1,2,4),true,(39891/125000)⟩⟩,
   .regular ⟨.polynomial 29,[93, 7, 74],⟨areaIndex (1,3,4),true,(328753/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 83, 75],⟨areaIndex (2,3,4),true,(37883/125000)⟩⟩,
   .regular ⟨.polynomial 31,[85, 82, 20],⟨areaIndex (2,4,5),true,(44651/125000)⟩⟩, .regular ⟨.polynomial 32,[85, 8, 70],⟨areaIndex (2,4,9),true,(313221/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 71, 70],⟨areaIndex (4,5,9),true,(305069/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 85, 91, 88, 28],⟨areaIndex (2,3,7),true,(32917/250000)⟩⟩,
   .regular ⟨.polynomial 34,[119, 77, 111, 0, 17],⟨areaIndex (2,3,8),true,(153/1250)⟩⟩, .regular ⟨.polynomial 5,[7, 74, 98, 89, 36],⟨areaIndex (1,4,8),true,(143337/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[120, 84, 112, 94, 31],⟨areaIndex (0,3,5),true,(12991/125000)⟩⟩, .regular ⟨.polynomial 8,[6, 103, 89, 8, 92, 104, 66],⟨areaIndex (4,5,7),true,(173811/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(173811/1000000)⟩, ⟨areaIndex (0,3,5),true,(12991/125000)⟩, ⟨areaIndex (1,4,8),true,(143337/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(153/1250)⟩, ⟨areaIndex (2,3,7),true,(32917/250000)⟩, ⟨areaIndex (4,5,9),true,(305069/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(313221/1000000)⟩, ⟨areaIndex (2,4,5),true,(44651/125000)⟩, ⟨areaIndex (2,3,4),true,(37883/125000)⟩,
   ⟨areaIndex (1,3,4),true,(328753/1000000)⟩, ⟨areaIndex (1,2,4),true,(39891/125000)⟩, ⟨areaIndex (0,3,7),true,(300987/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[90, 103, 88, 105, 40, 104, 67],⟨areaIndex (5,7,8),true,(13693/100000)⟩⟩, .regular ⟨.polynomial 36,[10, 91, 86, 37, 105, 8, 36],⟨areaIndex (1,4,7),true,(40209/250000)⟩⟩,
   .regular ⟨.polynomial 12,[110, 106, 6],⟨areaIndex (1,2,3),true,(79417/250000)⟩⟩, .regular ⟨.polynomial 13,[111, 1, 96],⟨areaIndex (1,2,4),true,(86709/250000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 96, 88],⟨areaIndex (2,3,4),true,(771/2500)⟩⟩, .regular ⟨.polynomial 17,[98, 95, 5],⟨areaIndex (2,4,5),true,(359811/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[96, 94, 5],⟨areaIndex (2,5,8),true,(32293/100000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (2,4,9),false,(640189/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,5),false,(686779/1000000)⟩⟩, .regular ⟨.polynomial 21,[14],⟨areaIndex (2,5,9),false,(694931/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (1,2,5),true,(79417/250000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(640189/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(640189/1000000)⟩, ⟨areaIndex (1,2,5),true,(79417/250000)⟩, ⟨areaIndex (2,5,9),false,(694931/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(686779/1000000)⟩, ⟨areaIndex (2,4,9),false,(640189/1000000)⟩, ⟨areaIndex (2,5,8),true,(32293/100000)⟩,
   ⟨areaIndex (2,4,5),true,(359811/1000000)⟩, ⟨areaIndex (2,3,4),true,(771/2500)⟩, ⟨areaIndex (1,2,4),true,(86709/250000)⟩,
   ⟨areaIndex (1,2,3),true,(79417/250000)⟩, ⟨areaIndex (1,4,7),true,(40209/250000)⟩, ⟨areaIndex (5,7,8),true,(13693/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[84, 16, 23, 133, 126, 6, 98],⟨areaIndex (4,5,7),true,(91583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[85, 16, 128, 25, 127, 7, 99],⟨areaIndex (4,5,8),true,(6043/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[35, 95, 27, 129, 83, 30],⟨areaIndex (0,5,8),false,(87183/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[82, 19, 119, 123, 139, 137, 16],⟨areaIndex (0,5,7),true,(1476/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[79, 93, 114, 18, 5, 7, 6],⟨areaIndex (2,5,8),false,(586761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 4, 107, 110, 89, 135, 18],⟨areaIndex (0,3,7),false,(154791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 5, 108, 111, 13, 114],⟨areaIndex (2,3,7),true,(135739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 109, 112, 7, 53],⟨areaIndex (3,4,7),false,(127061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[12, 97, 35, 112, 16, 121],⟨areaIndex (1,4,8),true,(151201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[4, 20, 109, 111, 91, 6],⟨areaIndex (0,5,7),false,(627181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 21, 110, 112, 11, 129],⟨areaIndex (1,2,7),true,(9457/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 101, 104, 107, 118, 29, 110],⟨areaIndex (2,8,9),true,(8331/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(8331/62500)⟩, ⟨areaIndex (1,2,7),true,(9457/100000)⟩, ⟨areaIndex (0,5,7),false,(627181/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(151201/1000000)⟩, ⟨areaIndex (3,4,7),false,(127061/250000)⟩, ⟨areaIndex (2,3,7),true,(135739/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(154791/250000)⟩, ⟨areaIndex (2,5,8),false,(586761/1000000)⟩, ⟨areaIndex (0,5,7),true,(1476/15625)⟩,
   ⟨areaIndex (0,5,8),false,(87183/125000)⟩, ⟨areaIndex (4,5,8),true,(6043/50000)⟩, ⟨areaIndex (4,5,7),true,(91583/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[61, 100, 104, 107, 35, 8, 135],⟨areaIndex (0,7,8),true,(117759/1000000)⟩⟩, .regular ⟨.polynomial 26,[146, 0, 113],⟨areaIndex (0,2,8),true,(303759/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[141, 1, 107],⟨areaIndex (0,3,7),true,(303759/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 25, 120],⟨areaIndex (1,2,4),true,(174203/500000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 128, 116],⟨areaIndex (1,2,8),true,(28057/100000)⟩⟩, .regular ⟨.polynomial 29,[132, 8, 113],⟨areaIndex (1,3,4),true,(337201/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[123, 120, 17],⟨areaIndex (2,4,5),true,(184583/500000)⟩⟩, .regular ⟨.polynomial 32,[123, 7, 108],⟨areaIndex (2,4,9),true,(4989/15625)⟩⟩,
   .regular ⟨.polynomial 33,[18, 109, 108],⟨areaIndex (4,5,9),true,(15343/50000)⟩⟩, .regular ⟨.polynomial 38,[22, 121, 4, 123, 16],⟨areaIndex (1,2,7),true,(94819/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[157, 115, 149, 15, 16],⟨areaIndex (2,3,8),true,(31157/250000)⟩⟩, .regular ⟨.polynomial 5,[7, 112, 136, 127, 27],⟨areaIndex (1,4,8),true,(151429/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(151429/1000000)⟩, ⟨areaIndex (2,3,8),true,(31157/250000)⟩, ⟨areaIndex (1,2,7),true,(94819/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(15343/50000)⟩, ⟨areaIndex (2,4,9),true,(4989/15625)⟩, ⟨areaIndex (2,4,5),true,(184583/500000)⟩,
   ⟨areaIndex (1,3,4),true,(337201/1000000)⟩, ⟨areaIndex (1,2,8),true,(28057/100000)⟩, ⟨areaIndex (1,2,4),true,(174203/500000)⟩,
   ⟨areaIndex (0,3,7),true,(303759/1000000)⟩, ⟨areaIndex (0,2,8),true,(303759/1000000)⟩, ⟨areaIndex (0,7,8),true,(117759/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 39,[160, 132, 37, 25, 101],⟨areaIndex (0,2,5),true,(98549/1000000)⟩⟩, .regular ⟨.polynomial 35,[0, 123, 151, 133, 28],⟨areaIndex (0,3,5),true,(53661/500000)⟩⟩,
   .regular ⟨.polynomial 9,[128, 141, 126, 143, 31, 142, 105],⟨areaIndex (5,7,8),true,(68813/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 129, 124, 28, 143, 8, 74],⟨areaIndex (1,4,7),true,(5317/31250)⟩⟩,
   .regular ⟨.polynomial 12,[6, 144, 21],⟨areaIndex (1,2,3),true,(161779/500000)⟩⟩, .regular ⟨.polynomial 13,[7, 1, 134],⟨areaIndex (1,2,4),true,(357963/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 142, 130],⟨areaIndex (1,2,8),true,(280819/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 135, 127],⟨areaIndex (2,3,4),true,(77657/250000)⟩⟩,
   .regular ⟨.polynomial 19,[134, 132, 5],⟨areaIndex (2,5,8),true,(161813/500000)⟩⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,9),false,(315417/500000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,5),false,(10636/15625)⟩⟩, .regular ⟨.polynomial 21,[14],⟨areaIndex (2,5,9),false,(34657/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(34657/50000)⟩, ⟨areaIndex (2,4,5),false,(10636/15625)⟩, ⟨areaIndex (2,4,9),false,(315417/500000)⟩,
   ⟨areaIndex (2,5,8),true,(161813/500000)⟩, ⟨areaIndex (2,3,4),true,(77657/250000)⟩, ⟨areaIndex (1,2,8),true,(280819/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(357963/1000000)⟩, ⟨areaIndex (1,2,3),true,(161779/500000)⟩, ⟨areaIndex (1,4,7),true,(5317/31250)⟩,
   ⟨areaIndex (5,7,8),true,(68813/500000)⟩, ⟨areaIndex (0,3,5),true,(53661/500000)⟩, ⟨areaIndex (0,2,5),true,(98549/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[7],⟨areaIndex (1,2,5),true,(161779/500000)⟩⟩, .regular ⟨.polynomial 25,[18],⟨areaIndex (2,3,4),false,(315417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[122, 31, 23, 171, 164, 19, 136],⟨areaIndex (4,5,7),true,(187187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[123, 16, 166, 25, 165, 20, 137],⟨areaIndex (4,5,8),true,(30459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[34, 133, 27, 167, 121, 30],⟨areaIndex (0,5,8),false,(694473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[120, 34, 157, 19, 177, 16, 15],⟨areaIndex (0,5,7),true,(957/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[117, 131, 152, 18, 5, 7, 6],⟨areaIndex (2,5,8),false,(291601/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 4, 145, 148, 127, 173, 17],⟨areaIndex (0,3,7),false,(308139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 5, 146, 149, 12, 152],⟨areaIndex (2,3,7),true,(27451/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 147, 150, 7, 91],⟨areaIndex (3,4,7),false,(125067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[12, 135, 34, 150, 16, 159],⟨areaIndex (1,4,8),true,(38771/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[4, 20, 147, 149, 129, 6],⟨areaIndex (0,5,7),false,(125183/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(125183/200000)⟩, ⟨areaIndex (1,4,8),true,(38771/250000)⟩, ⟨areaIndex (3,4,7),false,(125067/250000)⟩,
   ⟨areaIndex (2,3,7),true,(27451/200000)⟩, ⟨areaIndex (0,3,7),false,(308139/500000)⟩, ⟨areaIndex (2,5,8),false,(291601/500000)⟩,
   ⟨areaIndex (0,5,7),true,(957/10000)⟩, ⟨areaIndex (0,5,8),false,(694473/1000000)⟩, ⟨areaIndex (4,5,8),true,(30459/250000)⟩,
   ⟨areaIndex (4,5,7),true,(187187/1000000)⟩, ⟨areaIndex (2,3,4),false,(315417/500000)⟩, ⟨areaIndex (1,2,5),true,(161779/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 21, 148, 150, 11, 17],⟨areaIndex (1,2,7),true,(12047/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 139, 142, 145, 156, 29, 148],⟨areaIndex (2,8,9),true,(33767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[99, 138, 142, 145, 35, 8, 173],⟨areaIndex (0,7,8),true,(118233/1000000)⟩⟩, .regular ⟨.polynomial 26,[184, 0, 151],⟨areaIndex (0,2,8),true,(304233/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[179, 1, 145],⟨areaIndex (0,3,7),true,(304233/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 25, 158],⟨areaIndex (1,2,4),true,(2247/6250)⟩⟩,
   .regular ⟨.polynomial 37,[5, 166, 154],⟨areaIndex (1,2,8),true,(35297/125000)⟩⟩, .regular ⟨.polynomial 29,[170, 8, 151],⟨areaIndex (1,3,4),true,(85271/250000)⟩⟩,
   .regular ⟨.polynomial 31,[161, 158, 17],⟨areaIndex (2,4,5),true,(373187/1000000)⟩⟩, .regular ⟨.polynomial 32,[161, 7, 146],⟨areaIndex (2,4,9),true,(80267/250000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 147, 146],⟨areaIndex (4,5,9),true,(76959/250000)⟩⟩, .regular ⟨.polynomial 38,[22, 159, 4, 161, 16],⟨areaIndex (1,2,7),true,(6039/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(6039/62500)⟩, ⟨areaIndex (4,5,9),true,(76959/250000)⟩, ⟨areaIndex (2,4,9),true,(80267/250000)⟩,
   ⟨areaIndex (2,4,5),true,(373187/1000000)⟩, ⟨areaIndex (1,3,4),true,(85271/250000)⟩, ⟨areaIndex (1,2,8),true,(35297/125000)⟩,
   ⟨areaIndex (1,2,4),true,(2247/6250)⟩, ⟨areaIndex (0,3,7),true,(304233/1000000)⟩, ⟨areaIndex (0,2,8),true,(304233/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(118233/1000000)⟩, ⟨areaIndex (2,8,9),true,(33767/250000)⟩, ⟨areaIndex (1,2,7),true,(12047/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[195, 153, 187, 15, 16],⟨areaIndex (2,3,8),true,(125441/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 150, 174, 165, 27],⟨areaIndex (1,4,8),true,(77657/500000)⟩⟩,
   .regular ⟨.polynomial 39,[198, 170, 36, 25, 139],⟨areaIndex (0,2,5),true,(100277/1000000)⟩⟩, .regular ⟨.polynomial 35,[0, 161, 189, 171, 28],⟨areaIndex (0,3,5),true,(27129/250000)⟩⟩,
   .regular ⟨.polynomial 9,[166, 179, 164, 181, 31, 180, 143],⟨areaIndex (5,7,8),true,(137719/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 167, 162, 28, 181, 8, 112],⟨areaIndex (1,4,7),true,(172767/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 182, 21],⟨areaIndex (1,2,3),true,(326879/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 1, 172],⟨areaIndex (1,2,4),true,(362391/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 180, 168],⟨areaIndex (1,2,8),true,(4416/15625)⟩⟩, .regular ⟨.polynomial 16,[8, 173, 165],⟨areaIndex (2,3,4),true,(311441/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[172, 170, 5],⟨areaIndex (2,5,8),true,(323719/1000000)⟩⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,9),false,(626813/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(626813/1000000)⟩, ⟨areaIndex (2,5,8),true,(323719/1000000)⟩, ⟨areaIndex (2,3,4),true,(311441/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(4416/15625)⟩, ⟨areaIndex (1,2,4),true,(362391/1000000)⟩, ⟨areaIndex (1,2,3),true,(326879/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(172767/1000000)⟩, ⟨areaIndex (5,7,8),true,(137719/1000000)⟩, ⟨areaIndex (0,3,5),true,(27129/250000)⟩,
   ⟨areaIndex (0,2,5),true,(100277/1000000)⟩, ⟨areaIndex (1,4,8),true,(77657/500000)⟩, ⟨areaIndex (2,3,8),true,(125441/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,5),false,(169733/250000)⟩⟩, .regular ⟨.polynomial 21,[14],⟨areaIndex (2,5,9),false,(173041/250000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (1,2,5),true,(326879/1000000)⟩⟩, .regular ⟨.polynomial 25,[18],⟨areaIndex (2,3,4),false,(626813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[160, 31, 23, 209, 202, 19, 174],⟨areaIndex (4,5,7),true,(47177/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[161, 16, 204, 25, 203, 20, 175],⟨areaIndex (4,5,8),true,(7641/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[34, 171, 27, 205, 159, 30],⟨areaIndex (0,5,8),false,(173379/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[158, 34, 195, 19, 215, 16, 15],⟨areaIndex (0,5,7),true,(19227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[155, 169, 190, 18, 5, 7, 6],⟨areaIndex (2,5,8),false,(145433/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 4, 183, 186, 165, 211, 17],⟨areaIndex (0,3,7),false,(307699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 5, 184, 187, 12, 190],⟨areaIndex (2,3,7),true,(5509/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 185, 188, 7, 129],⟨areaIndex (3,4,7),false,(31063/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(31063/62500)⟩, ⟨areaIndex (2,3,7),true,(5509/40000)⟩, ⟨areaIndex (0,3,7),false,(307699/500000)⟩,
   ⟨areaIndex (2,5,8),false,(145433/250000)⟩, ⟨areaIndex (0,5,7),true,(19227/200000)⟩, ⟨areaIndex (0,5,8),false,(173379/250000)⟩,
   ⟨areaIndex (4,5,8),true,(7641/62500)⟩, ⟨areaIndex (4,5,7),true,(47177/250000)⟩, ⟨areaIndex (2,3,4),false,(626813/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(326879/1000000)⟩, ⟨areaIndex (2,5,9),false,(173041/250000)⟩, ⟨areaIndex (2,4,5),false,(169733/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[12, 173, 34, 188, 16, 197],⟨areaIndex (1,4,8),true,(2449/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[4, 20, 185, 187, 167, 6],⟨areaIndex (0,5,7),false,(78179/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 21, 186, 188, 11, 17],⟨areaIndex (1,2,7),true,(97439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 177, 180, 183, 194, 29, 186],⟨areaIndex (2,8,9),true,(33919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[137, 176, 180, 183, 35, 8, 211],⟨areaIndex (0,7,8),true,(5917/50000)⟩⟩, .regular ⟨.polynomial 26,[222, 0, 189],⟨areaIndex (0,2,8),true,(15217/50000)⟩⟩,
   .regular ⟨.polynomial 27,[217, 1, 183],⟨areaIndex (0,3,7),true,(15217/50000)⟩⟩, .regular ⟨.polynomial 28,[4, 25, 196],⟨areaIndex (1,2,4),true,(181603/500000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 204, 192],⟨areaIndex (1,2,8),true,(283439/1000000)⟩⟩, .regular ⟨.polynomial 29,[208, 8, 189],⟨areaIndex (1,3,4),true,(21421/62500)⟩⟩,
   .regular ⟨.polynomial 31,[199, 196, 17],⟨areaIndex (2,4,5),true,(93677/250000)⟩⟩, .regular ⟨.polynomial 32,[199, 7, 184],⟨areaIndex (2,4,9),true,(80419/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(80419/250000)⟩, ⟨areaIndex (2,4,5),true,(93677/250000)⟩, ⟨areaIndex (1,3,4),true,(21421/62500)⟩,
   ⟨areaIndex (1,2,8),true,(283439/1000000)⟩, ⟨areaIndex (1,2,4),true,(181603/500000)⟩, ⟨areaIndex (0,3,7),true,(15217/50000)⟩,
   ⟨areaIndex (0,2,8),true,(15217/50000)⟩, ⟨areaIndex (0,7,8),true,(5917/50000)⟩, ⟨areaIndex (2,8,9),true,(33919/250000)⟩,
   ⟨areaIndex (1,2,7),true,(97439/1000000)⟩, ⟨areaIndex (0,5,7),false,(78179/125000)⟩, ⟨areaIndex (1,4,8),true,(2449/15625)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[18, 185, 184],⟨areaIndex (4,5,9),true,(9633/31250)⟩⟩, .regular ⟨.polynomial 38,[22, 197, 4, 199, 16],⟨areaIndex (1,2,7),true,(97569/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[233, 191, 225, 15, 16],⟨areaIndex (2,3,8),true,(125691/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 188, 212, 203, 27],⟨areaIndex (1,4,8),true,(156857/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[236, 208, 36, 25, 177],⟨areaIndex (0,2,5),true,(12629/125000)⟩⟩, .regular ⟨.polynomial 35,[0, 199, 227, 209, 28],⟨areaIndex (0,3,5),true,(108903/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[204, 217, 202, 219, 31, 218, 181],⟨areaIndex (5,7,8),true,(137731/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 205, 200, 28, 219, 8, 150],⟨areaIndex (1,4,7),true,(87057/500000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 220, 21],⟨areaIndex (1,2,3),true,(164147/500000)⟩⟩, .regular ⟨.polynomial 13,[7, 1, 210],⟨areaIndex (1,2,4),true,(364683/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 218, 206],⟨areaIndex (1,2,8),true,(283569/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 211, 203],⟨areaIndex (2,3,4),true,(311691/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(311691/1000000)⟩, ⟨areaIndex (1,2,8),true,(283569/1000000)⟩, ⟨areaIndex (1,2,4),true,(364683/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(164147/500000)⟩, ⟨areaIndex (1,4,7),true,(87057/500000)⟩, ⟨areaIndex (5,7,8),true,(137731/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(108903/1000000)⟩, ⟨areaIndex (0,2,5),true,(12629/125000)⟩, ⟨areaIndex (1,4,8),true,(156857/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(125691/1000000)⟩, ⟨areaIndex (1,2,7),true,(97569/1000000)⟩, ⟨areaIndex (4,5,9),true,(9633/31250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[210, 208, 5],⟨areaIndex (2,5,8),true,(323731/1000000)⟩⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,9),false,(156323/250000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,5),false,(169581/250000)⟩⟩, .regular ⟨.polynomial 21,[14],⟨areaIndex (2,5,9),false,(21617/31250)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (1,2,5),true,(164147/500000)⟩⟩, .regular ⟨.polynomial 25,[18],⟨areaIndex (2,3,4),false,(156323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[198, 31, 23, 247, 240, 19, 212],⟨areaIndex (4,5,7),true,(189261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[199, 16, 242, 25, 241, 20, 213],⟨areaIndex (4,5,8),true,(24483/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[34, 209, 27, 243, 197, 30],⟨areaIndex (0,5,8),false,(693207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[196, 34, 233, 19, 253, 16, 15],⟨areaIndex (0,5,7),true,(12039/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[193, 207, 228, 18, 5, 7, 6],⟨areaIndex (2,5,8),false,(11623/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 4, 221, 224, 203, 249, 17],⟨areaIndex (0,3,7),false,(307549/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(307549/500000)⟩, ⟨areaIndex (2,5,8),false,(11623/20000)⟩, ⟨areaIndex (0,5,7),true,(12039/125000)⟩,
   ⟨areaIndex (0,5,8),false,(693207/1000000)⟩, ⟨areaIndex (4,5,8),true,(24483/200000)⟩, ⟨areaIndex (4,5,7),true,(189261/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(156323/250000)⟩, ⟨areaIndex (1,2,5),true,(164147/500000)⟩, ⟨areaIndex (2,5,9),false,(21617/31250)⟩,
   ⟨areaIndex (2,4,5),false,(169581/250000)⟩, ⟨areaIndex (2,4,9),false,(156323/250000)⟩, ⟨areaIndex (2,5,8),true,(323731/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 5, 222, 225, 12, 228],⟨areaIndex (2,3,7),true,(68941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 223, 226, 7, 167],⟨areaIndex (3,4,7),false,(123947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[12, 211, 34, 226, 16, 235],⟨areaIndex (1,4,8),true,(78729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[4, 20, 223, 225, 205, 6],⟨areaIndex (0,5,7),false,(156313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 21, 224, 226, 11, 17],⟨areaIndex (1,2,7),true,(48957/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 215, 218, 221, 232, 29, 224],⟨areaIndex (2,8,9),true,(27179/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[175, 214, 218, 221, 35, 8, 249],⟨areaIndex (0,7,8),true,(59187/500000)⟩⟩, .regular ⟨.polynomial 26,[260, 0, 227],⟨areaIndex (0,2,8),true,(152187/500000)⟩⟩,
   .regular ⟨.polynomial 27,[255, 1, 221],⟨areaIndex (0,3,7),true,(152187/500000)⟩⟩, .regular ⟨.polynomial 28,[4, 25, 234],⟨areaIndex (1,2,4),true,(91257/250000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 242, 230],⟨areaIndex (1,2,8),true,(141957/500000)⟩⟩, .regular ⟨.polynomial 29,[246, 8, 227],⟨areaIndex (1,3,4),true,(171729/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(171729/500000)⟩, ⟨areaIndex (1,2,8),true,(141957/500000)⟩, ⟨areaIndex (1,2,4),true,(91257/250000)⟩,
   ⟨areaIndex (0,3,7),true,(152187/500000)⟩, ⟨areaIndex (0,2,8),true,(152187/500000)⟩, ⟨areaIndex (0,7,8),true,(59187/500000)⟩,
   ⟨areaIndex (2,8,9),true,(27179/200000)⟩, ⟨areaIndex (1,2,7),true,(48957/500000)⟩, ⟨areaIndex (0,5,7),false,(156313/250000)⟩,
   ⟨areaIndex (1,4,8),true,(78729/500000)⟩, ⟨areaIndex (3,4,7),false,(123947/250000)⟩, ⟨areaIndex (2,3,7),true,(68941/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[237, 234, 17],⟨areaIndex (2,4,5),true,(375261/1000000)⟩⟩, .regular ⟨.polynomial 32,[237, 7, 222],⟨areaIndex (2,4,9),true,(64379/200000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 223, 222],⟨areaIndex (4,5,9),true,(61683/200000)⟩⟩, .regular ⟨.polynomial 38,[22, 235, 4, 237, 16],⟨areaIndex (1,2,7),true,(9797/100000)⟩⟩,
   .regular ⟨.polynomial 34,[271, 229, 263, 15, 16],⟨areaIndex (2,3,8),true,(7861/62500)⟩⟩, .regular ⟨.polynomial 5,[7, 226, 250, 241, 27],⟨areaIndex (1,4,8),true,(157509/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[274, 246, 36, 25, 215],⟨areaIndex (0,2,5),true,(20263/200000)⟩⟩, .regular ⟨.polynomial 35,[0, 237, 265, 247, 28],⟨areaIndex (0,3,5),true,(109039/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[242, 255, 240, 257, 31, 256, 219],⟨areaIndex (5,7,8),true,(137733/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 243, 238, 28, 257, 8, 188],⟨areaIndex (1,4,7),true,(4367/25000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 258, 21],⟨areaIndex (1,2,3),true,(82213/250000)⟩⟩, .regular ⟨.polynomial 13,[7, 1, 248],⟨areaIndex (1,2,4),true,(7313/20000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(7313/20000)⟩, ⟨areaIndex (1,2,3),true,(82213/250000)⟩, ⟨areaIndex (1,4,7),true,(4367/25000)⟩,
   ⟨areaIndex (5,7,8),true,(137733/1000000)⟩, ⟨areaIndex (0,3,5),true,(109039/1000000)⟩, ⟨areaIndex (0,2,5),true,(20263/200000)⟩,
   ⟨areaIndex (1,4,8),true,(157509/1000000)⟩, ⟨areaIndex (2,3,8),true,(7861/62500)⟩, ⟨areaIndex (1,2,7),true,(9797/100000)⟩,
   ⟨areaIndex (4,5,9),true,(61683/200000)⟩, ⟨areaIndex (2,4,9),true,(64379/200000)⟩, ⟨areaIndex (2,4,5),true,(375261/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[8, 256, 244],⟨areaIndex (1,2,8),true,(28397/100000)⟩⟩, .regular ⟨.polynomial 16,[8, 249, 241],⟨areaIndex (2,3,4),true,(9743/31250)⟩⟩,
   .regular ⟨.polynomial 41,[241, 239, 5],⟨areaIndex (3,5,7),true,(323733/1000000)⟩⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,9),false,(624739/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,5),false,(135621/200000)⟩⟩, .regular ⟨.polynomial 21,[14],⟨areaIndex (2,5,9),false,(138317/200000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (1,2,5),true,(82213/250000)⟩⟩, .regular ⟨.polynomial 25,[18],⟨areaIndex (2,3,4),false,(624739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[236, 31, 23, 285, 278, 19, 250],⟨areaIndex (4,5,7),true,(189461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[237, 16, 280, 25, 279, 20, 251],⟨areaIndex (4,5,8),true,(122473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[34, 247, 27, 281, 235, 30],⟨areaIndex (0,5,8),false,(6931/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[234, 34, 271, 19, 291, 16, 15],⟨areaIndex (0,5,7),true,(48189/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(48189/500000)⟩, ⟨areaIndex (0,5,8),false,(6931/10000)⟩, ⟨areaIndex (4,5,8),true,(122473/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(189461/1000000)⟩, ⟨areaIndex (2,3,4),false,(624739/1000000)⟩, ⟨areaIndex (1,2,5),true,(82213/250000)⟩,
   ⟨areaIndex (2,5,9),false,(138317/200000)⟩, ⟨areaIndex (2,4,5),false,(135621/200000)⟩, ⟨areaIndex (2,4,9),false,(624739/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(323733/1000000)⟩, ⟨areaIndex (2,3,4),true,(9743/31250)⟩, ⟨areaIndex (1,2,8),true,(28397/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[231, 245, 266, 18, 5, 7, 6],⟨areaIndex (2,5,8),false,(58093/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 4, 259, 262, 241, 287, 17],⟨areaIndex (0,3,7),false,(614991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 5, 260, 263, 12, 266],⟨areaIndex (2,3,7),true,(137939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 261, 264, 7, 205],⟨areaIndex (3,4,7),false,(30959/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[12, 249, 34, 264, 16, 273],⟨areaIndex (1,4,8),true,(157741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[4, 20, 261, 263, 243, 6],⟨areaIndex (0,5,7),false,(125037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 21, 262, 264, 11, 17],⟨areaIndex (1,2,7),true,(19621/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 253, 256, 259, 270, 29, 262],⟨areaIndex (2,8,9),true,(67987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[213, 252, 256, 259, 35, 8, 287],⟨areaIndex (0,7,8),true,(59193/500000)⟩⟩, .regular ⟨.polynomial 26,[298, 0, 265],⟨areaIndex (0,2,8),true,(152193/500000)⟩⟩,
   .regular ⟨.polynomial 27,[293, 1, 259],⟨areaIndex (0,3,7),true,(152193/500000)⟩⟩, .regular ⟨.polynomial 28,[4, 25, 272],⟨areaIndex (1,2,4),true,(73157/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(73157/200000)⟩, ⟨areaIndex (0,3,7),true,(152193/500000)⟩, ⟨areaIndex (0,2,8),true,(152193/500000)⟩,
   ⟨areaIndex (0,7,8),true,(59193/500000)⟩, ⟨areaIndex (2,8,9),true,(67987/500000)⟩, ⟨areaIndex (1,2,7),true,(19621/200000)⟩,
   ⟨areaIndex (0,5,7),false,(125037/200000)⟩, ⟨areaIndex (1,4,8),true,(157741/1000000)⟩, ⟨areaIndex (3,4,7),false,(30959/62500)⟩,
   ⟨areaIndex (2,3,7),true,(137939/1000000)⟩, ⟨areaIndex (0,3,7),false,(614991/1000000)⟩, ⟨areaIndex (2,5,8),false,(58093/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[5, 280, 268],⟨areaIndex (1,2,8),true,(56821/200000)⟩⟩, .regular ⟨.polynomial 29,[284, 8, 265],⟨areaIndex (1,3,4),true,(343741/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[275, 272, 17],⟨areaIndex (2,4,5),true,(375461/1000000)⟩⟩, .regular ⟨.polynomial 32,[275, 7, 260],⟨areaIndex (2,4,9),true,(160987/500000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 261, 260],⟨areaIndex (4,5,9),true,(308473/1000000)⟩⟩, .regular ⟨.polynomial 38,[22, 273, 4, 275, 16],⟨areaIndex (1,2,7),true,(98127/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[309, 267, 301, 15, 16],⟨areaIndex (2,3,8),true,(125807/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 264, 288, 279, 27],⟨areaIndex (1,4,8),true,(157761/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[312, 284, 36, 25, 253],⟨areaIndex (0,2,5),true,(50711/500000)⟩⟩, .regular ⟨.polynomial 35,[0, 275, 303, 285, 28],⟨areaIndex (0,3,5),true,(109089/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 280, 275, 27, 294, 7, 225],⟨areaIndex (1,4,7),true,(174901/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 295, 20],⟨areaIndex (1,2,3),true,(164533/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(164533/500000)⟩, ⟨areaIndex (1,4,7),true,(174901/1000000)⟩, ⟨areaIndex (0,3,5),true,(109089/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(50711/500000)⟩, ⟨areaIndex (1,4,8),true,(157761/1000000)⟩, ⟨areaIndex (2,3,8),true,(125807/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(98127/1000000)⟩, ⟨areaIndex (4,5,9),true,(308473/1000000)⟩, ⟨areaIndex (2,4,9),true,(160987/500000)⟩,
   ⟨areaIndex (2,4,5),true,(375461/1000000)⟩, ⟨areaIndex (1,3,4),true,(343741/1000000)⟩, ⟨areaIndex (1,2,8),true,(56821/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 13,[6, 1, 285],⟨areaIndex (1,2,4),true,(91507/250000)⟩⟩, .regular ⟨.polynomial 40,[7, 293, 281],⟨areaIndex (1,2,8),true,(284127/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 286, 278],⟨areaIndex (2,3,4),true,(311807/1000000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,9),false,(624539/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(339013/500000)⟩⟩, .regular ⟨.polynomial 21,[12],⟨areaIndex (2,5,9),false,(691527/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(164533/500000)⟩⟩, .regular ⟨.polynomial 25,[16],⟨areaIndex (2,3,4),false,(624539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[272, 29, 21, 321, 314, 17, 286],⟨areaIndex (4,5,7),true,(189533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[273, 14, 316, 23, 315, 18, 287],⟨areaIndex (4,5,8),true,(61247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[32, 283, 25, 317, 271, 28],⟨areaIndex (0,5,8),false,(693061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[270, 32, 307, 17, 327, 14, 13],⟨areaIndex (0,5,7),true,(96403/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(96403/1000000)⟩, ⟨areaIndex (0,5,8),false,(693061/1000000)⟩, ⟨areaIndex (4,5,8),true,(61247/500000)⟩,
   ⟨areaIndex (4,5,7),true,(189533/1000000)⟩, ⟨areaIndex (2,3,4),false,(624539/1000000)⟩, ⟨areaIndex (1,2,5),true,(164533/500000)⟩,
   ⟨areaIndex (2,5,9),false,(691527/1000000)⟩, ⟨areaIndex (2,4,5),false,(339013/500000)⟩, ⟨areaIndex (2,4,9),false,(624539/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(311807/1000000)⟩, ⟨areaIndex (1,2,8),true,(284127/1000000)⟩, ⟨areaIndex (1,2,4),true,(91507/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[267, 281, 302, 16, 5, 7, 6],⟨areaIndex (2,5,8),false,(580849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 4, 295, 298, 277, 323, 15],⟨areaIndex (0,3,7),false,(76869/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 5, 296, 299, 11, 302],⟨areaIndex (2,3,7),true,(137959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 297, 300, 7, 241],⟨areaIndex (3,4,7),false,(30949/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[12, 285, 32, 300, 15, 309],⟨areaIndex (1,4,8),true,(19731/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[4, 56, 297, 299, 279, 6],⟨areaIndex (0,5,7),false,(15629/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 57, 298, 300, 11, 16],⟨areaIndex (1,2,7),true,(49089/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 289, 292, 295, 306, 27, 298],⟨areaIndex (2,8,9),true,(136003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[249, 288, 292, 295, 33, 8, 323],⟨areaIndex (0,7,8),true,(11839/100000)⟩⟩, .regular ⟨.polynomial 26,[334, 0, 301],⟨areaIndex (0,2,8),true,(30439/100000)⟩⟩,
   .regular ⟨.polynomial 27,[329, 1, 295],⟨areaIndex (0,3,7),true,(30439/100000)⟩⟩, .regular ⟨.polynomial 28,[4, 24, 308],⟨areaIndex (1,2,4),true,(366079/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(366079/1000000)⟩, ⟨areaIndex (0,3,7),true,(30439/100000)⟩, ⟨areaIndex (0,2,8),true,(30439/100000)⟩,
   ⟨areaIndex (0,7,8),true,(11839/100000)⟩, ⟨areaIndex (2,8,9),true,(136003/1000000)⟩, ⟨areaIndex (1,2,7),true,(49089/500000)⟩,
   ⟨areaIndex (0,5,7),false,(15629/25000)⟩, ⟨areaIndex (1,4,8),true,(19731/125000)⟩, ⟨areaIndex (3,4,7),false,(30949/62500)⟩,
   ⟨areaIndex (2,3,7),true,(137959/1000000)⟩, ⟨areaIndex (0,3,7),false,(76869/125000)⟩, ⟨areaIndex (2,5,8),false,(580849/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[5, 316, 304],⟨areaIndex (1,2,8),true,(142089/500000)⟩⟩, .regular ⟨.polynomial 29,[320, 8, 301],⟨areaIndex (1,3,4),true,(42981/125000)⟩⟩,
   .regular ⟨.polynomial 31,[311, 308, 17],⟨areaIndex (2,4,5),true,(375533/1000000)⟩⟩, .regular ⟨.polynomial 32,[311, 7, 296],⟨areaIndex (2,4,9),true,(322003/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 297, 296],⟨areaIndex (4,5,9),true,(154247/500000)⟩⟩, .regular ⟨.polynomial 38,[22, 309, 4, 311, 16],⟨areaIndex (1,2,7),true,(49093/500000)⟩⟩,
   .regular ⟨.polynomial 34,[345, 303, 337, 15, 16],⟨areaIndex (2,3,8),true,(62909/500000)⟩⟩, .regular ⟨.polynomial 5,[7, 300, 324, 315, 27],⟨areaIndex (1,4,8),true,(4933/31250)⟩⟩,
   .regular ⟨.polynomial 39,[348, 320, 34, 25, 289],⟨areaIndex (0,2,5),true,(50731/500000)⟩⟩, .regular ⟨.polynomial 35,[0, 311, 339, 321, 28],⟨areaIndex (0,3,5),true,(109107/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 316, 311, 27, 330, 7, 261],⟨areaIndex (1,4,7),true,(34997/200000)⟩⟩, .regular ⟨.polynomial 12,[5, 331, 20],⟨areaIndex (1,2,3),true,(65829/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(65829/200000)⟩, ⟨areaIndex (1,4,7),true,(34997/200000)⟩, ⟨areaIndex (0,3,5),true,(109107/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(50731/500000)⟩, ⟨areaIndex (1,4,8),true,(4933/31250)⟩, ⟨areaIndex (2,3,8),true,(62909/500000)⟩,
   ⟨areaIndex (1,2,7),true,(49093/500000)⟩, ⟨areaIndex (4,5,9),true,(154247/500000)⟩, ⟨areaIndex (2,4,9),true,(322003/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(375533/1000000)⟩, ⟨areaIndex (1,3,4),true,(42981/125000)⟩, ⟨areaIndex (1,2,8),true,(142089/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 13,[6, 1, 321],⟨areaIndex (1,2,4),true,(366171/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 329, 317],⟨areaIndex (1,2,8),true,(142093/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 322, 314],⟨areaIndex (2,3,4),true,(155909/500000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,9),false,(624467/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(677997/1000000)⟩⟩, .regular ⟨.polynomial 21,[12],⟨areaIndex (2,5,9),false,(345753/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(65829/200000)⟩⟩, .regular ⟨.polynomial 25,[16],⟨areaIndex (2,3,4),false,(624467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[308, 29, 21, 357, 350, 17, 322],⟨areaIndex (4,5,7),true,(189559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[309, 14, 352, 23, 351, 18, 323],⟨areaIndex (4,5,8),true,(122501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[32, 319, 25, 353, 307, 28],⟨areaIndex (0,5,8),false,(693047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[306, 32, 343, 17, 363, 14, 13],⟨areaIndex (0,5,7),true,(24103/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(24103/250000)⟩, ⟨areaIndex (0,5,8),false,(693047/1000000)⟩, ⟨areaIndex (4,5,8),true,(122501/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(189559/1000000)⟩, ⟨areaIndex (2,3,4),false,(624467/1000000)⟩, ⟨areaIndex (1,2,5),true,(65829/200000)⟩,
   ⟨areaIndex (2,5,9),false,(345753/500000)⟩, ⟨areaIndex (2,4,5),false,(677997/1000000)⟩, ⟨areaIndex (2,4,9),false,(624467/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(155909/500000)⟩, ⟨areaIndex (1,2,8),true,(142093/500000)⟩, ⟨areaIndex (1,2,4),true,(366171/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[303, 317, 338, 16, 5, 7, 6],⟨areaIndex (2,5,8),false,(29041/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 4, 331, 334, 313, 359, 15],⟨areaIndex (0,3,7),false,(307469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 5, 332, 335, 11, 338],⟨areaIndex (2,3,7),true,(68983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 333, 336, 7, 277],⟨areaIndex (3,4,7),false,(247563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[12, 321, 32, 336, 15, 345],⟨areaIndex (1,4,8),true,(2467/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[4, 92, 333, 335, 315, 6],⟨areaIndex (0,5,7),false,(625151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 93, 334, 336, 11, 16],⟨areaIndex (1,2,7),true,(19641/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 325, 328, 331, 342, 27, 334],⟨areaIndex (2,8,9),true,(136013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[285, 324, 328, 331, 33, 8, 359],⟨areaIndex (0,7,8),true,(14799/125000)⟩⟩, .regular ⟨.polynomial 26,[370, 0, 337],⟨areaIndex (0,2,8),true,(38049/125000)⟩⟩,
   .regular ⟨.polynomial 27,[365, 1, 331],⟨areaIndex (0,3,7),true,(38049/125000)⟩⟩, .regular ⟨.polynomial 28,[4, 24, 344],⟨areaIndex (1,2,4),true,(36619/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(36619/100000)⟩, ⟨areaIndex (0,3,7),true,(38049/125000)⟩, ⟨areaIndex (0,2,8),true,(38049/125000)⟩,
   ⟨areaIndex (0,7,8),true,(14799/125000)⟩, ⟨areaIndex (2,8,9),true,(136013/1000000)⟩, ⟨areaIndex (1,2,7),true,(19641/200000)⟩,
   ⟨areaIndex (0,5,7),false,(625151/1000000)⟩, ⟨areaIndex (1,4,8),true,(2467/15625)⟩, ⟨areaIndex (3,4,7),false,(247563/500000)⟩,
   ⟨areaIndex (2,3,7),true,(68983/500000)⟩, ⟨areaIndex (0,3,7),false,(307469/500000)⟩, ⟨areaIndex (2,5,8),false,(29041/50000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 37,[5, 352, 340],⟨areaIndex (1,2,8),true,(56841/200000)⟩⟩, .regular ⟨.polynomial 29,[356, 8, 337],⟨areaIndex (1,3,4),true,(21493/62500)⟩⟩,
   .regular ⟨.polynomial 31,[347, 344, 17],⟨areaIndex (2,4,5),true,(375559/1000000)⟩⟩, .regular ⟨.polynomial 32,[347, 7, 332],⟨areaIndex (2,4,9),true,(322013/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 333, 332],⟨areaIndex (4,5,9),true,(308501/1000000)⟩⟩, .regular ⟨.polynomial 38,[22, 345, 4, 347, 16],⟨areaIndex (1,2,7),true,(3069/31250)⟩⟩,
   .regular ⟨.polynomial 34,[381, 339, 373, 15, 16],⟨areaIndex (2,3,8),true,(62911/500000)⟩⟩, .regular ⟨.polynomial 5,[7, 336, 360, 351, 27],⟨areaIndex (1,4,8),true,(15789/100000)⟩⟩,
   .regular ⟨.polynomial 39,[384, 356, 34, 25, 325],⟨areaIndex (0,2,5),true,(25369/250000)⟩⟩, .regular ⟨.polynomial 35,[0, 347, 375, 357, 28],⟨areaIndex (0,3,5),true,(54557/500000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 352, 347, 27, 366, 7, 297],⟨areaIndex (1,4,7),true,(21877/125000)⟩⟩, .regular ⟨.polynomial 12,[5, 367, 20],⟨areaIndex (1,2,3),true,(164587/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(164587/500000)⟩, ⟨areaIndex (1,4,7),true,(21877/125000)⟩, ⟨areaIndex (0,3,5),true,(54557/500000)⟩,
   ⟨areaIndex (0,2,5),true,(25369/250000)⟩, ⟨areaIndex (1,4,8),true,(15789/100000)⟩, ⟨areaIndex (2,3,8),true,(62911/500000)⟩,
   ⟨areaIndex (1,2,7),true,(3069/31250)⟩, ⟨areaIndex (4,5,9),true,(308501/1000000)⟩, ⟨areaIndex (2,4,9),true,(322013/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(375559/1000000)⟩, ⟨areaIndex (1,3,4),true,(21493/62500)⟩, ⟨areaIndex (1,2,8),true,(56841/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 13,[6, 1, 357],⟨areaIndex (1,2,4),true,(22889/62500)⟩⟩, .regular ⟨.polynomial 40,[7, 365, 353],⟨areaIndex (1,2,8),true,(17763/62500)⟩⟩,
   .regular ⟨.polynomial 16,[7, 358, 350],⟨areaIndex (2,3,4),true,(155911/500000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,9),false,(624441/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(677987/1000000)⟩⟩, .regular ⟨.polynomial 21,[12],⟨areaIndex (2,5,9),false,(691499/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(164587/500000)⟩⟩, .regular ⟨.polynomial 25,[16],⟨areaIndex (2,3,4),false,(624441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[344, 29, 21, 393, 386, 17, 358],⟨areaIndex (4,5,7),true,(2962/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[345, 14, 388, 23, 387, 18, 359],⟨areaIndex (4,5,8),true,(15313/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[32, 355, 25, 389, 343, 28],⟨areaIndex (0,5,8),false,(346521/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[338, 352, 373, 15, 4, 6, 5],⟨areaIndex (2,5,8),false,(58081/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(58081/100000)⟩, ⟨areaIndex (0,5,8),false,(346521/500000)⟩, ⟨areaIndex (4,5,8),true,(15313/125000)⟩,
   ⟨areaIndex (4,5,7),true,(2962/15625)⟩, ⟨areaIndex (2,3,4),false,(624441/1000000)⟩, ⟨areaIndex (1,2,5),true,(164587/500000)⟩,
   ⟨areaIndex (2,5,9),false,(691499/1000000)⟩, ⟨areaIndex (2,4,5),false,(677987/1000000)⟩, ⟨areaIndex (2,4,9),false,(624441/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(155911/500000)⟩, ⟨areaIndex (1,2,8),true,(17763/62500)⟩, ⟨areaIndex (1,2,4),true,(22889/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 3, 366, 369, 348, 394, 14],⟨areaIndex (0,3,7),false,(614933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 4, 367, 370, 10, 373],⟨areaIndex (2,3,7),true,(137969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 368, 371, 6, 312],⟨areaIndex (3,4,7),false,(247553/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[11, 356, 31, 371, 14, 380],⟨areaIndex (1,4,8),true,(78951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[4, 127, 368, 370, 350, 5],⟨areaIndex (0,5,7),false,(156287/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 128, 369, 371, 10, 15],⟨areaIndex (1,2,7),true,(19643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 360, 363, 366, 377, 26, 369],⟨areaIndex (2,8,9),true,(136017/1000000)⟩⟩, .regular ⟨.polynomial 28,[1, 20, 376],⟨areaIndex (1,2,4),true,(366231/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 384, 372],⟨areaIndex (1,2,8),true,(56843/200000)⟩⟩, .regular ⟨.polynomial 29,[388, 5, 369],⟨areaIndex (1,3,4),true,(171951/500000)⟩⟩,
   .regular ⟨.polynomial 31,[379, 376, 13],⟨areaIndex (2,4,5),true,(23473/62500)⟩⟩, .regular ⟨.polynomial 32,[379, 4, 364],⟨areaIndex (2,4,9),true,(322017/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(322017/1000000)⟩, ⟨areaIndex (2,4,5),true,(23473/62500)⟩, ⟨areaIndex (1,3,4),true,(171951/500000)⟩,
   ⟨areaIndex (1,2,8),true,(56843/200000)⟩, ⟨areaIndex (1,2,4),true,(366231/1000000)⟩, ⟨areaIndex (2,8,9),true,(136017/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(19643/200000)⟩, ⟨areaIndex (0,5,7),false,(156287/250000)⟩, ⟨areaIndex (1,4,8),true,(78951/500000)⟩,
   ⟨areaIndex (3,4,7),false,(247553/500000)⟩, ⟨areaIndex (2,3,7),true,(137969/1000000)⟩, ⟨areaIndex (0,3,7),false,(614933/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 33,[14, 365, 364],⟨areaIndex (4,5,9),true,(38563/125000)⟩⟩, .regular ⟨.polynomial 38,[18, 377, 4, 379, 13],⟨areaIndex (1,2,7),true,(12277/125000)⟩⟩,
   .regular ⟨.polynomial 34,[413, 371, 405, 12, 13],⟨areaIndex (2,3,8),true,(125823/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 368, 392, 383, 23],⟨areaIndex (1,4,8),true,(157903/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[416, 388, 30, 21, 357],⟨areaIndex (0,2,5),true,(50741/500000)⟩⟩, .regular ⟨.polynomial 11,[411, 383, 378, 0, 42, 6, 328],⟨areaIndex (0,4,7),true,(169521/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 384, 379, 23, 398, 7, 329],⟨areaIndex (1,4,7),true,(175027/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 399, 17],⟨areaIndex (1,2,3),true,(65837/200000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 396, 384],⟨areaIndex (1,2,8),true,(35527/125000)⟩⟩, .regular ⟨.polynomial 16,[6, 389, 381],⟨areaIndex (2,3,4),true,(311823/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10],⟨areaIndex (2,4,5),false,(677983/1000000)⟩⟩, .regular ⟨.polynomial 21,[10],⟨areaIndex (2,5,9),false,(86437/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(86437/125000)⟩, ⟨areaIndex (2,4,5),false,(677983/1000000)⟩, ⟨areaIndex (2,3,4),true,(311823/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(35527/125000)⟩, ⟨areaIndex (1,2,3),true,(65837/200000)⟩, ⟨areaIndex (1,4,7),true,(175027/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(169521/1000000)⟩, ⟨areaIndex (0,2,5),true,(50741/500000)⟩, ⟨areaIndex (1,4,8),true,(157903/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(125823/1000000)⟩, ⟨areaIndex (1,2,7),true,(12277/125000)⟩, ⟨areaIndex (4,5,9),true,(38563/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (1,2,5),true,(65837/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[373, 10, 416, 51, 415, 14, 387],⟨areaIndex (4,5,8),true,(24501/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[25, 383, 53, 417, 371, 21],⟨areaIndex (0,5,8),false,(8663/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[366, 380, 401, 11, 2, 4, 3],⟨areaIndex (2,5,8),false,(116161/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[339, 145, 394, 26, 6, 5],⟨areaIndex (2,4,7),false,(167251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[1, 152, 393, 395, 375, 2],⟨areaIndex (0,5,7),false,(625147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[2, 153, 394, 396, 5, 9],⟨areaIndex (1,2,7),true,(98219/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(98219/1000000)⟩, ⟨areaIndex (0,5,7),false,(625147/1000000)⟩, ⟨areaIndex (2,4,7),false,(167251/500000)⟩,
   ⟨areaIndex (2,5,8),false,(116161/200000)⟩, ⟨areaIndex (0,5,8),false,(8663/12500)⟩, ⟨areaIndex (4,5,8),true,(24501/200000)⟩,
   ⟨areaIndex (1,2,5),true,(65837/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(169521/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(625147/1000000)⟩, ⟨areaIndex (0,5,9),false,(429011/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),false,(773189/1000000)⟩, ⟨areaIndex (1,2,7),true,(98219/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(175027/1000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,8),false,(145881/500000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),false,(167251/500000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(24501/200000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(137733/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmpmStage2
