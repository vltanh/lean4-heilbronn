module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((138539/1000000),(699353/1000000)), ((53977/500000),(201211/500000)), ((467273/1000000),(881577/1000000)), ((151899/250000),(907/1000)), ((53977/500000),(156541/200000)), ((151899/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((424491/1000000),(170477/200000)), ((146909/1000000),(140433/250000)), ((100477/500000),(145587/200000)), ((360191/1000000),(111039/125000)), ((806377/1000000),(1)), ((60103/500000),(148559/250000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(15477731799/20000000000)⟩, ⟨areaIndex (3,5,9),false,(804800939/1000000000)⟩, ⟨areaIndex (2,8,9),false,(157871031027/250000000000)⟩,
   ⟨areaIndex (2,4,9),false,(186561821321/250000000000)⟩, ⟨areaIndex (2,4,5),false,(25671961509/31250000000)⟩, ⟨areaIndex (2,3,5),false,(956543611/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(858629333/1000000000)⟩, ⟨areaIndex (1,5,9),false,(119524519143/125000000000)⟩, ⟨areaIndex (1,4,9),false,(446023/500000)⟩,
   ⟨areaIndex (1,3,5),false,(494980139/500000000)⟩, ⟨areaIndex (1,3,4),false,(446023/500000)⟩, ⟨areaIndex (1,2,4),false,(773623/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(175162066153/200000000000)⟩, ⟨areaIndex (0,2,9),false,(650234664059/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(108484921499/125000000000)⟩, ⟨areaIndex (0,1,9),false,(344002599691/500000000000)⟩, ⟨areaIndex (0,1,3),false,(391457360517/500000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(36726872639/125000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(151899/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(357716671561/1000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(53977/500000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (15477731799/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (804800939/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (157871031027/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (186561821321/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (25671961509/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956543611/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (858629333/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (119524519143/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (446023/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (494980139/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (446023/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (773623/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (175162066153/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (650234664059/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (108484921499/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (344002599691/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (391457360517/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (36726872639/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (151899/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (357716671561/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (53977/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 9 2 3 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 1 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 3 5 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 8 0 1 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 8 0 1 4 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 9 1 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 1 2 3 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 8 9 0 2 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,1,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (4,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((439897/500000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-1),[(0,2,9),(2,8,9)]), ((-1023/1000),[(0,2,9)]), ((1023/1000),[(0,2,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 0) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,4,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,4,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,2,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,3,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,3,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,4,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,5,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,8,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (3,5,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 0 8 1 2 3 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 9 0 2 4 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,2,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,2,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 7 2 3 5 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,2,3,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[69, 48, 67, 52, 17],⟨areaIndex (1,2,5),true,(21063/200000)⟩⟩, .regular ⟨.polynomial 1,[68, 47, 67, 49, 8],⟨areaIndex (0,1,3),true,(10221/50000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 37, 41, 38, 8],⟨areaIndex (2,5,7),true,(105387/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 27, 63, 49, 12],⟨areaIndex (0,3,9),true,(68121/500000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 37, 48, 38, 15],⟨areaIndex (4,8,9),true,(116967/1000000)⟩⟩, .regular ⟨.polynomial 5,[72, 45, 65, 4, 14],⟨areaIndex (0,2,5),true,(94877/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 24, 38, 31, 7],⟨areaIndex (2,5,8),true,(28109/250000)⟩⟩, .regular ⟨.polynomial 7,[62, 49, 60, 51, 23],⟨areaIndex (4,7,9),true,(131523/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 61, 43, 4, 47, 63, 22],⟨areaIndex (3,4,7),true,(49647/500000)⟩⟩, .regular ⟨.polynomial 9,[51, 73, 62, 60, 75, 44, 12],⟨areaIndex (0,1,7),true,(104309/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 43, 28, 51, 34, 44, 14],⟨areaIndex (3,8,9),true,(47377/500000)⟩⟩, .regular ⟨.polynomial 11,[79, 0, 55, 70, 77, 38, 24],⟨areaIndex (1,3,8),true,(114999/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(114999/1000000)⟩, ⟨areaIndex (3,8,9),true,(47377/500000)⟩, ⟨areaIndex (0,1,7),true,(104309/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(49647/500000)⟩, ⟨areaIndex (4,7,9),true,(131523/1000000)⟩, ⟨areaIndex (2,5,8),true,(28109/250000)⟩,
   ⟨areaIndex (0,2,5),true,(94877/1000000)⟩, ⟨areaIndex (4,8,9),true,(116967/1000000)⟩, ⟨areaIndex (0,3,9),true,(68121/500000)⟩,
   ⟨areaIndex (2,5,7),true,(105387/1000000)⟩, ⟨areaIndex (0,1,3),true,(10221/50000)⟩, ⟨areaIndex (1,2,5),true,(21063/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[80, 30, 56, 66, 78, 33, 25],⟨areaIndex (1,5,8),true,(114783/1000000)⟩⟩, .regular ⟨.polynomial 13,[64, 31, 47, 56, 58, 45, 13],⟨areaIndex (1,2,8),true,(25591/250000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 33, 62, 45, 13, 37, 19],⟨areaIndex (1,7,8),true,(48219/500000)⟩⟩, .regular ⟨.polynomial 15,[63, 68, 75, 57, 82, 37, 32],⟨areaIndex (5,7,9),true,(116363/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[81, 34, 76, 45, 10, 5, 21],⟨areaIndex (0,8,9),true,(62777/500000)⟩⟩, .regular ⟨.polynomial 17,[7, 70, 59],⟨areaIndex (0,1,9),true,(290309/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[74, 1, 13],⟨areaIndex (0,4,9),true,(335521/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 64, 53],⟨areaIndex (1,2,4),true,(72091/250000)⟩⟩,
   .regular ⟨.polynomial 20,[65, 5, 40],⟨areaIndex (1,4,7),true,(141219/500000)⟩⟩, .regular ⟨.polynomial 21,[60, 56, 12],⟨areaIndex (2,3,4),true,(142647/500000)⟩⟩,
   .regular ⟨.polynomial 22,[56, 15, 43],⟨areaIndex (2,4,5),true,(74609/250000)⟩⟩, .regular ⟨.polynomial 23,[58, 53, 15],⟨areaIndex (2,4,9),true,(317523/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(317523/1000000)⟩, ⟨areaIndex (2,4,5),true,(74609/250000)⟩, ⟨areaIndex (2,3,4),true,(142647/500000)⟩,
   ⟨areaIndex (1,4,7),true,(141219/500000)⟩, ⟨areaIndex (1,2,4),true,(72091/250000)⟩, ⟨areaIndex (0,4,9),true,(335521/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(290309/1000000)⟩, ⟨areaIndex (0,8,9),true,(62777/500000)⟩, ⟨areaIndex (5,7,9),true,(116363/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(48219/500000)⟩, ⟨areaIndex (1,2,8),true,(25591/250000)⟩, ⟨areaIndex (1,5,8),true,(114783/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[21, 54, 8],⟨areaIndex (2,5,9),true,(1259/4000)⟩⟩, .regular ⟨.polynomial 25,[50, 14, 43],⟨areaIndex (3,5,9),true,(140377/500000)⟩⟩,
   .regular ⟨.polynomial 26,[47, 21, 44],⟨areaIndex (4,5,9),true,(302967/1000000)⟩⟩, .regular ⟨.polynomial 27,[88],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 27,[26],⟨areaIndex (0,3,4),false,(39779/50000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,9),false,(175391/250000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(682477/1000000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (2,5,9),false,(697033/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (4,5,9),false,(2741/4000)⟩⟩, .regular ⟨.polynomial 30,[61],⟨areaIndex (3,5,9),false,(393397/500000)⟩⟩,
   .support 31 ⟨areaIndex (0,2,9), areaIndex (2,8,9), areaIndex (0,2,8), (1023/1000)⟩ [96, 36] ⟨areaIndex (0,2,8),true,(106777/1000000)⟩, .regular ⟨.polynomial 32,[87],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(106777/1000000)⟩, ⟨areaIndex (3,5,9),false,(393397/500000)⟩,
   ⟨areaIndex (4,5,9),false,(2741/4000)⟩, ⟨areaIndex (2,5,9),false,(697033/1000000)⟩, ⟨areaIndex (2,4,5),false,(682477/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(175391/250000)⟩, ⟨areaIndex (0,3,4),false,(39779/50000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩,
   ⟨areaIndex (4,5,9),true,(302967/1000000)⟩, ⟨areaIndex (3,5,9),true,(140377/500000)⟩, ⟨areaIndex (2,5,9),true,(1259/4000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 33,[77],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 34,[15],⟨areaIndex (2,3,4),false,(175391/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[55, 81, 92, 29, 107, 47],⟨areaIndex (1,4,7),false,(159073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[56, 82, 93, 30, 21, 84],⟨areaIndex (4,7,9),true,(139163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[57, 83, 94, 31, 95, 28, 59],⟨areaIndex (5,7,8),true,(11993/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[57, 76, 98, 7, 38, 79, 68],⟨areaIndex (3,8,9),true,(97633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[57, 73, 96, 106, 104, 21, 69],⟨areaIndex (3,4,7),true,(29421/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[58, 74, 97, 107, 103, 82, 1],⟨areaIndex (3,7,8),true,(24053/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[16, 72, 101, 104, 114, 97, 25],⟨areaIndex (1,2,8),true,(137579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[17, 73, 102, 105, 36, 93, 25],⟨areaIndex (1,7,8),true,(58233/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[18, 74, 103, 106, 100, 69, 6],⟨areaIndex (7,8,9),true,(24599/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(24599/250000)⟩, ⟨areaIndex (1,7,8),true,(58233/500000)⟩, ⟨areaIndex (1,2,8),true,(137579/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(24053/200000)⟩, ⟨areaIndex (3,4,7),true,(29421/200000)⟩, ⟨areaIndex (3,8,9),true,(97633/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(11993/125000)⟩, ⟨areaIndex (4,7,9),true,(139163/1000000)⟩, ⟨areaIndex (1,4,7),false,(159073/250000)⟩,
   ⟨areaIndex (2,3,4),false,(175391/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[59, 82, 93, 2, 60, 9],⟨areaIndex (2,3,8),false,(308159/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[59, 76, 94, 37, 116, 109, 107],⟨areaIndex (0,5,8),true,(112391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[10, 70, 3, 95, 96, 76, 72],⟨areaIndex (3,8,9),true,(24037/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[11, 71, 4, 96, 95, 10],⟨areaIndex (4,8,9),true,(60887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[13, 8, 87, 91, 92, 29],⟨areaIndex (2,5,7),true,(65779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 9, 88, 92, 16, 81],⟨areaIndex (3,5,7),false,(654207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[15, 10, 89, 93, 23, 16],⟨areaIndex (4,5,7),false,(271051/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[6, 10, 86, 94, 49, 115, 5],⟨areaIndex (0,5,7),true,(125303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[24, 40, 86, 3, 125, 123, 38],⟨areaIndex (0,1,7),true,(407/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 15, 12, 82, 97, 4],⟨areaIndex (2,5,8),true,(120481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[24, 76, 7, 83, 56, 125, 40],⟨areaIndex (0,1,8),true,(32373/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[25, 77, 8, 84, 124, 53, 121],⟨areaIndex (0,2,8),true,(36927/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(36927/250000)⟩, ⟨areaIndex (0,1,8),true,(32373/250000)⟩, ⟨areaIndex (2,5,8),true,(120481/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(407/3125)⟩, ⟨areaIndex (0,5,7),true,(125303/1000000)⟩, ⟨areaIndex (4,5,7),false,(271051/500000)⟩,
   ⟨areaIndex (3,5,7),false,(654207/1000000)⟩, ⟨areaIndex (2,5,7),true,(65779/500000)⟩, ⟨areaIndex (4,8,9),true,(60887/500000)⟩,
   ⟨areaIndex (3,8,9),true,(24037/200000)⟩, ⟨areaIndex (0,5,8),true,(112391/1000000)⟩, ⟨areaIndex (2,3,8),false,(308159/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 18, 80, 81, 40, 24, 110],⟨areaIndex (1,2,8),true,(31897/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 19, 81, 82, 87, 35, 83],⟨areaIndex (3,8,9),true,(12521/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[29, 80, 10, 83, 119, 6, 115],⟨areaIndex (0,7,8),true,(123983/1000000)⟩⟩, .regular ⟨.polynomial 35,[83, 15],⟨areaIndex (1,4,9),true,(349123/500000)⟩⟩,
   .regular ⟨.polynomial 36,[95, 22],⟨areaIndex (2,3,5),true,(347897/500000)⟩⟩, .regular ⟨.polynomial 37,[8, 118, 107],⟨areaIndex (0,1,9),true,(3953/12500)⟩⟩,
   .regular ⟨.polynomial 38,[6, 122, 100],⟨areaIndex (0,2,4),true,(83427/250000)⟩⟩, .regular ⟨.polynomial 39,[126, 17, 92],⟨areaIndex (0,3,5),true,(298391/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[124, 5, 88],⟨areaIndex (0,4,7),true,(309983/1000000)⟩⟩, .regular ⟨.polynomial 41,[125, 52, 17],⟨areaIndex (0,4,9),true,(42541/125000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 115, 104],⟨areaIndex (1,2,4),true,(69097/200000)⟩⟩, .regular ⟨.polynomial 43,[110, 106, 27],⟨areaIndex (2,3,4),true,(66621/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(66621/200000)⟩, ⟨areaIndex (1,2,4),true,(69097/200000)⟩, ⟨areaIndex (0,4,9),true,(42541/125000)⟩,
   ⟨areaIndex (0,4,7),true,(309983/1000000)⟩, ⟨areaIndex (0,3,5),true,(298391/1000000)⟩, ⟨areaIndex (0,2,4),true,(83427/250000)⟩,
   ⟨areaIndex (0,1,9),true,(3953/12500)⟩, ⟨areaIndex (2,3,5),true,(347897/500000)⟩, ⟨areaIndex (1,4,9),true,(349123/500000)⟩,
   ⟨areaIndex (0,7,8),true,(123983/1000000)⟩, ⟨areaIndex (3,8,9),true,(12521/100000)⟩, ⟨areaIndex (1,2,8),true,(31897/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[111, 103, 27],⟨areaIndex (2,3,8),true,(61253/200000)⟩⟩, .regular ⟨.polynomial 45,[107, 15, 94],⟨areaIndex (2,4,5),true,(306481/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[109, 104, 33],⟨areaIndex (2,4,9),true,(325163/1000000)⟩⟩, .regular ⟨.polynomial 47,[22, 105, 59],⟨areaIndex (2,5,9),true,(340921/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[107, 106, 28],⟨areaIndex (2,8,9),true,(71099/250000)⟩⟩, .regular ⟨.polynomial 49,[102, 15, 95],⟨areaIndex (3,5,9),true,(31121/100000)⟩⟩,
   .regular ⟨.polynomial 1,[145, 124, 12, 126, 85],⟨areaIndex (0,1,3),true,(57021/250000)⟩⟩, .regular ⟨.polynomial 2,[14, 114, 118, 5, 40],⟨areaIndex (2,5,7),true,(66431/500000)⟩⟩,
   .regular ⟨.polynomial 4,[125, 5, 16, 114, 91],⟨areaIndex (4,8,9),true,(123027/1000000)⟩⟩, .regular ⟨.polynomial 5,[148, 16, 13, 45, 90],⟨areaIndex (0,2,5),true,(7473/50000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 100, 6, 107, 48],⟨areaIndex (2,5,8),true,(6127/50000)⟩⟩, .regular ⟨.polynomial 7,[13, 125, 136, 19, 99],⟨areaIndex (4,7,9),true,(140387/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(140387/1000000)⟩, ⟨areaIndex (2,5,8),true,(6127/50000)⟩, ⟨areaIndex (0,2,5),true,(7473/50000)⟩,
   ⟨areaIndex (4,8,9),true,(123027/1000000)⟩, ⟨areaIndex (2,5,7),true,(66431/500000)⟩, ⟨areaIndex (0,1,3),true,(57021/250000)⟩,
   ⟨areaIndex (3,5,9),true,(31121/100000)⟩, ⟨areaIndex (2,8,9),true,(71099/250000)⟩, ⟨areaIndex (2,5,9),true,(340921/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(325163/1000000)⟩, ⟨areaIndex (2,4,5),true,(306481/1000000)⟩, ⟨areaIndex (2,3,8),true,(61253/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[136, 34, 19, 25, 48, 143, 93],⟨areaIndex (0,2,8),true,(74449/500000)⟩⟩, .regular ⟨.polynomial 51,[18, 127, 120, 19, 16, 134, 93],⟨areaIndex (0,2,7),true,(100077/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[128, 19, 139, 15, 20, 121, 56],⟨areaIndex (0,1,7),true,(26391/200000)⟩⟩, .regular ⟨.polynomial 10,[112, 12, 105, 15, 9, 121, 56],⟨areaIndex (3,8,9),true,(132109/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[156, 0, 24, 147, 22, 115, 101],⟨areaIndex (1,3,8),true,(124009/1000000)⟩⟩, .regular ⟨.polynomial 12,[157, 107, 25, 39, 23, 110, 102],⟨areaIndex (1,5,8),true,(16831/125000)⟩⟩,
   .regular ⟨.polynomial 15,[138, 143, 22, 132, 157, 112, 62],⟨areaIndex (5,7,9),true,(16107/125000)⟩⟩, .regular ⟨.polynomial 16,[156, 109, 23, 14, 9, 3, 54],⟨areaIndex (0,8,9),true,(15201/100000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 145, 134],⟨areaIndex (0,1,9),true,(63591/200000)⟩⟩, .regular ⟨.polynomial 52,[8, 149, 127],⟨areaIndex (0,2,4),true,(167449/500000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 147, 124],⟨areaIndex (0,2,9),true,(286077/1000000)⟩⟩, .regular ⟨.polynomial 18,[151, 3, 14],⟨areaIndex (0,4,9),true,(368037/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(368037/1000000)⟩, ⟨areaIndex (0,2,9),true,(286077/1000000)⟩, ⟨areaIndex (0,2,4),true,(167449/500000)⟩,
   ⟨areaIndex (0,1,9),true,(63591/200000)⟩, ⟨areaIndex (0,8,9),true,(15201/100000)⟩, ⟨areaIndex (5,7,9),true,(16107/125000)⟩,
   ⟨areaIndex (1,5,8),true,(16831/125000)⟩, ⟨areaIndex (1,3,8),true,(124009/1000000)⟩, ⟨areaIndex (3,8,9),true,(132109/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(26391/200000)⟩, ⟨areaIndex (0,2,7),true,(100077/1000000)⟩, ⟨areaIndex (0,2,8),true,(74449/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[130, 13, 117],⟨areaIndex (2,4,5),true,(15427/50000)⟩⟩, .regular ⟨.polynomial 23,[132, 127, 13],⟨areaIndex (2,4,9),true,(326387/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 128, 7],⟨areaIndex (2,5,9),true,(177359/500000)⟩⟩, .regular ⟨.polynomial 25,[124, 11, 117],⟨areaIndex (3,5,9),true,(318109/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[121, 19, 118],⟨areaIndex (4,5,9),true,(309027/1000000)⟩⟩, .regular ⟨.polynomial 27,[22],⟨areaIndex (0,3,4),false,(192979/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,9),false,(34573/50000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,5,9),false,(690973/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (4,5,9),false,(322641/500000)⟩⟩, .regular ⟨.polynomial 33,[40],⟨areaIndex (3,4,5),false,(152103/500000)⟩⟩,
   .regular ⟨.polynomial 34,[34],⟨areaIndex (2,4,5),false,(133379/200000)⟩⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (2,3,4),false,(34573/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(34573/50000)⟩, ⟨areaIndex (2,4,5),false,(133379/200000)⟩, ⟨areaIndex (3,4,5),false,(152103/500000)⟩,
   ⟨areaIndex (4,5,9),false,(322641/500000)⟩, ⟨areaIndex (2,5,9),false,(690973/1000000)⟩, ⟨areaIndex (2,4,9),false,(34573/50000)⟩,
   ⟨areaIndex (0,3,4),false,(192979/250000)⟩, ⟨areaIndex (4,5,9),true,(309027/1000000)⟩, ⟨areaIndex (3,5,9),true,(318109/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(177359/500000)⟩, ⟨areaIndex (2,4,9),true,(326387/1000000)⟩, ⟨areaIndex (2,4,5),true,(15427/50000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[124, 150, 161, 21, 12, 44],⟨areaIndex (4,7,9),true,(144133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[125, 151, 162, 22, 59, 19, 127],⟨areaIndex (5,7,8),true,(81/800)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[124, 140, 163, 24, 171, 38, 136],⟨areaIndex (3,4,7),true,(153943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[125, 141, 164, 25, 170, 38, 23],⟨areaIndex (3,7,8),true,(129521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 139, 168, 171, 165, 134, 3],⟨areaIndex (7,8,9),true,(2479/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[124, 147, 158, 52, 125, 5],⟨areaIndex (2,3,8),false,(610049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[125, 148, 159, 53, 50, 16],⟨areaIndex (4,8,9),true,(61587/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[125, 142, 160, 26, 182, 47, 173],⟨areaIndex (0,5,8),true,(28603/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 5, 151, 155, 51, 19],⟨areaIndex (2,5,7),true,(3377/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 6, 152, 156, 80, 145],⟨areaIndex (3,5,7),false,(650513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 7, 153, 157, 11, 12],⟨areaIndex (4,5,7),false,(264209/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 7, 150, 158, 37, 51, 3],⟨areaIndex (0,5,7),true,(1499/10000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(1499/10000)⟩, ⟨areaIndex (4,5,7),false,(264209/500000)⟩, ⟨areaIndex (3,5,7),false,(650513/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(3377/25000)⟩, ⟨areaIndex (0,5,8),true,(28603/250000)⟩, ⟨areaIndex (4,8,9),true,(61587/500000)⟩,
   ⟨areaIndex (2,3,8),false,(610049/1000000)⟩, ⟨areaIndex (7,8,9),true,(2479/25000)⟩, ⟨areaIndex (3,7,8),true,(129521/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(153943/1000000)⟩, ⟨areaIndex (5,7,8),true,(81/800)⟩, ⟨areaIndex (4,7,9),true,(144133/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[16, 29, 150, 3, 189, 187, 27],⟨areaIndex (0,1,7),true,(136977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 11, 9, 146, 56, 4],⟨areaIndex (2,5,8),true,(127609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 12, 142, 143, 51, 86, 172],⟨areaIndex (1,2,8),true,(87057/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 13, 143, 144, 149, 23, 145],⟨areaIndex (3,8,9),true,(66309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[19, 142, 9, 145, 30, 42, 29],⟨areaIndex (0,2,8),true,(1567/8000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 143, 10, 146, 56, 5, 178],⟨areaIndex (0,7,8),true,(135133/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[146, 13],⟨areaIndex (1,4,9),true,(69901/100000)⟩⟩, .regular ⟨.polynomial 36,[158, 17],⟨areaIndex (2,3,5),true,(7011/10000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 181, 170],⟨areaIndex (0,1,9),true,(322977/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 185, 163],⟨areaIndex (0,2,4),true,(611/1600)⟩⟩,
   .regular ⟨.polynomial 39,[189, 14, 155],⟨areaIndex (0,3,5),true,(75103/250000)⟩⟩, .regular ⟨.polynomial 40,[187, 5, 151],⟨areaIndex (0,4,7),true,(321133/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(321133/1000000)⟩, ⟨areaIndex (0,3,5),true,(75103/250000)⟩, ⟨areaIndex (0,2,4),true,(611/1600)⟩,
   ⟨areaIndex (0,1,9),true,(322977/1000000)⟩, ⟨areaIndex (2,3,5),true,(7011/10000)⟩, ⟨areaIndex (1,4,9),true,(69901/100000)⟩,
   ⟨areaIndex (0,7,8),true,(135133/1000000)⟩, ⟨areaIndex (0,2,8),true,(1567/8000)⟩, ⟨areaIndex (3,8,9),true,(66309/500000)⟩,
   ⟨areaIndex (1,2,8),true,(87057/500000)⟩, ⟨areaIndex (2,5,8),true,(127609/1000000)⟩, ⟨areaIndex (0,1,7),true,(136977/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 41,[188, 40, 17],⟨areaIndex (0,4,9),true,(46023/125000)⟩⟩, .regular ⟨.polynomial 42,[10, 178, 167],⟨areaIndex (1,2,4),true,(180057/500000)⟩⟩,
   .regular ⟨.polynomial 43,[173, 169, 23],⟨areaIndex (2,3,4),true,(339943/1000000)⟩⟩, .regular ⟨.polynomial 44,[174, 166, 23],⟨areaIndex (2,3,8),true,(315521/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[170, 14, 157],⟨areaIndex (2,4,5),true,(313609/1000000)⟩⟩, .regular ⟨.polynomial 46,[172, 167, 28],⟨areaIndex (2,4,9),true,(330133/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[169, 168, 25],⟨areaIndex (2,8,9),true,(7129/25000)⟩⟩, .regular ⟨.polynomial 49,[164, 15, 157],⟨areaIndex (3,5,9),true,(159309/500000)⟩⟩,
   .regular ⟨.polynomial 1,[207, 186, 11, 188, 147],⟨areaIndex (0,1,3),true,(46473/200000)⟩⟩, .regular ⟨.polynomial 2,[13, 176, 180, 4, 33],⟨areaIndex (2,5,7),true,(34119/250000)⟩⟩,
   .regular ⟨.polynomial 4,[187, 4, 15, 176, 153],⟨areaIndex (4,8,9),true,(30929/250000)⟩⟩, .regular ⟨.polynomial 5,[210, 15, 12, 107, 152],⟨areaIndex (0,2,5),true,(2352/15625)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(2352/15625)⟩, ⟨areaIndex (4,8,9),true,(30929/250000)⟩, ⟨areaIndex (2,5,7),true,(34119/250000)⟩,
   ⟨areaIndex (0,1,3),true,(46473/200000)⟩, ⟨areaIndex (3,5,9),true,(159309/500000)⟩, ⟨areaIndex (2,8,9),true,(7129/25000)⟩,
   ⟨areaIndex (2,4,9),true,(330133/1000000)⟩, ⟨areaIndex (2,4,5),true,(313609/1000000)⟩, ⟨areaIndex (2,3,8),true,(315521/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(339943/1000000)⟩, ⟨areaIndex (1,2,4),true,(180057/500000)⟩, ⟨areaIndex (0,4,9),true,(46023/125000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 54,[16, 34, 2, 169, 26],⟨areaIndex (2,5,8),true,(64317/500000)⟩⟩, .regular ⟨.polynomial 7,[12, 187, 198, 18, 161],⟨areaIndex (4,7,9),true,(2254/15625)⟩⟩,
   .regular ⟨.polynomial 55,[18, 199, 6, 60, 183, 26, 42],⟨areaIndex (0,3,7),true,(32137/200000)⟩⟩, .regular ⟨.polynomial 51,[17, 189, 182, 18, 15, 196, 155],⟨areaIndex (0,2,7),true,(106963/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[190, 18, 201, 14, 19, 183, 45],⟨areaIndex (0,1,7),true,(28647/200000)⟩⟩, .regular ⟨.polynomial 10,[174, 11, 167, 14, 9, 183, 42],⟨areaIndex (3,8,9),true,(1103/8000)⟩⟩,
   .regular ⟨.polynomial 11,[218, 0, 23, 209, 21, 177, 163],⟨areaIndex (1,3,8),true,(31379/250000)⟩⟩, .regular ⟨.polynomial 12,[219, 169, 24, 35, 22, 172, 164],⟨areaIndex (1,5,8),true,(5483/40000)⟩⟩,
   .regular ⟨.polynomial 15,[200, 205, 21, 194, 219, 174, 124],⟨areaIndex (5,7,9),true,(129117/1000000)⟩⟩, .regular ⟨.polynomial 16,[218, 171, 22, 14, 9, 3, 116],⟨areaIndex (0,8,9),true,(15401/100000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 207, 196],⟨areaIndex (0,1,9),true,(65847/200000)⟩⟩, .regular ⟨.polynomial 56,[7, 8, 194],⟨areaIndex (0,2,3),true,(45081/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(45081/125000)⟩, ⟨areaIndex (0,1,9),true,(65847/200000)⟩, ⟨areaIndex (0,8,9),true,(15401/100000)⟩,
   ⟨areaIndex (5,7,9),true,(129117/1000000)⟩, ⟨areaIndex (1,5,8),true,(5483/40000)⟩, ⟨areaIndex (1,3,8),true,(31379/250000)⟩,
   ⟨areaIndex (3,8,9),true,(1103/8000)⟩, ⟨areaIndex (0,1,7),true,(28647/200000)⟩, ⟨areaIndex (0,2,7),true,(106963/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(32137/200000)⟩, ⟨areaIndex (4,7,9),true,(2254/15625)⟩, ⟨areaIndex (2,5,8),true,(64317/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 53,[8, 209, 186],⟨areaIndex (0,2,9),true,(292963/1000000)⟩⟩, .regular ⟨.polynomial 18,[213, 3, 14],⟨areaIndex (0,4,9),true,(185363/500000)⟩⟩,
   .regular ⟨.polynomial 22,[192, 13, 179],⟨areaIndex (2,4,5),true,(157317/500000)⟩⟩, .regular ⟨.polynomial 23,[194, 189, 13],⟨areaIndex (2,4,9),true,(20641/62500)⟩⟩,
   .regular ⟨.polynomial 24,[18, 190, 7],⟨areaIndex (2,5,9),true,(358593/1000000)⟩⟩, .regular ⟨.polynomial 25,[186, 11, 179],⟨areaIndex (3,5,9),true,(2591/8000)⟩⟩,
   .regular ⟨.polynomial 26,[183, 19, 180],⟨areaIndex (4,5,9),true,(77429/250000)⟩⟩, .regular ⟨.polynomial 27,[22],⟨areaIndex (0,3,4),false,(153527/200000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,9),false,(342683/500000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,5,9),false,(172571/250000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (4,5,9),false,(641407/1000000)⟩⟩, .regular ⟨.polynomial 33,[39],⟨areaIndex (3,4,5),false,(2989/10000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(2989/10000)⟩, ⟨areaIndex (4,5,9),false,(641407/1000000)⟩, ⟨areaIndex (2,5,9),false,(172571/250000)⟩,
   ⟨areaIndex (2,4,9),false,(342683/500000)⟩, ⟨areaIndex (0,3,4),false,(153527/200000)⟩, ⟨areaIndex (4,5,9),true,(77429/250000)⟩,
   ⟨areaIndex (3,5,9),true,(2591/8000)⟩, ⟨areaIndex (2,5,9),true,(358593/1000000)⟩, ⟨areaIndex (2,4,9),true,(20641/62500)⟩,
   ⟨areaIndex (2,4,5),true,(157317/500000)⟩, ⟨areaIndex (0,4,9),true,(185363/500000)⟩, ⟨areaIndex (0,2,9),true,(292963/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 34,[33],⟨areaIndex (2,4,5),false,(660057/1000000)⟩⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (2,3,4),false,(342683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[186, 212, 223, 21, 12, 43],⟨areaIndex (4,7,9),true,(144599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[187, 213, 224, 22, 55, 19, 189],⟨areaIndex (5,7,8),true,(25463/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[186, 202, 225, 24, 233, 37, 198],⟨areaIndex (3,4,7),true,(154921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[187, 203, 226, 25, 232, 37, 23],⟨areaIndex (3,7,8),true,(8263/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 201, 230, 233, 227, 196, 3],⟨areaIndex (7,8,9),true,(99251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[186, 209, 220, 52, 187, 5],⟨areaIndex (2,3,8),false,(608629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[187, 210, 221, 53, 49, 16],⟨areaIndex (4,8,9),true,(123731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[187, 204, 222, 26, 244, 46, 235],⟨areaIndex (0,5,8),true,(114623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 5, 213, 217, 50, 19],⟨areaIndex (2,5,7),true,(34457/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 6, 214, 218, 142, 207],⟨areaIndex (3,5,7),false,(81029/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(81029/125000)⟩, ⟨areaIndex (2,5,7),true,(34457/250000)⟩, ⟨areaIndex (0,5,8),true,(114623/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(123731/1000000)⟩, ⟨areaIndex (2,3,8),false,(608629/1000000)⟩, ⟨areaIndex (7,8,9),true,(99251/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(8263/62500)⟩, ⟨areaIndex (3,4,7),true,(154921/1000000)⟩, ⟨areaIndex (5,7,8),true,(25463/250000)⟩,
   ⟨areaIndex (4,7,9),true,(144599/1000000)⟩, ⟨areaIndex (2,3,4),false,(342683/500000)⟩, ⟨areaIndex (2,4,5),false,(660057/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 7, 215, 219, 11, 12],⟨areaIndex (4,5,7),false,(104297/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 7, 212, 220, 37, 50, 3],⟨areaIndex (0,5,7),true,(150811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 10, 8, 207, 54, 3],⟨areaIndex (2,5,8),true,(32483/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 11, 203, 204, 49, 147, 233],⟨areaIndex (1,2,8),true,(178341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[17, 202, 7, 205, 54, 40, 27],⟨areaIndex (0,2,8),true,(51181/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[18, 203, 8, 206, 53, 3, 238],⟨areaIndex (0,7,8),true,(137229/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[206, 11],⟨areaIndex (1,4,9),true,(699101/1000000)⟩⟩, .regular ⟨.polynomial 36,[218, 15],⟨areaIndex (2,3,5),true,(350851/500000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 244, 222],⟨areaIndex (0,2,4),true,(97681/250000)⟩⟩, .regular ⟨.polynomial 39,[248, 11, 214],⟨areaIndex (0,3,5),true,(300623/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[246, 4, 210],⟨areaIndex (0,4,7),true,(323229/1000000)⟩⟩, .regular ⟨.polynomial 41,[247, 37, 14],⟨areaIndex (0,4,9),true,(370741/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(370741/1000000)⟩, ⟨areaIndex (0,4,7),true,(323229/1000000)⟩, ⟨areaIndex (0,3,5),true,(300623/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(97681/250000)⟩, ⟨areaIndex (2,3,5),true,(350851/500000)⟩, ⟨areaIndex (1,4,9),true,(699101/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(137229/1000000)⟩, ⟨areaIndex (0,2,8),true,(51181/250000)⟩, ⟨areaIndex (1,2,8),true,(178341/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(32483/250000)⟩, ⟨areaIndex (0,5,7),true,(150811/1000000)⟩, ⟨areaIndex (4,5,7),false,(104297/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 42,[8, 237, 226],⟨areaIndex (1,2,4),true,(364341/1000000)⟩⟩, .regular ⟨.polynomial 43,[232, 228, 20],⟨areaIndex (2,3,4),true,(340921/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[233, 225, 20],⟨areaIndex (2,3,8),true,(4972/15625)⟩⟩, .regular ⟨.polynomial 45,[229, 12, 216],⟨areaIndex (2,4,5),true,(78983/250000)⟩⟩,
   .regular ⟨.polynomial 46,[231, 226, 25],⟨areaIndex (2,4,9),true,(330599/1000000)⟩⟩, .regular ⟨.polynomial 48,[228, 227, 22],⟨areaIndex (2,8,9),true,(285251/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[265, 244, 43, 246, 205],⟨areaIndex (0,1,3),true,(236341/1000000)⟩⟩, .regular ⟨.polynomial 2,[11, 234, 238, 3, 29],⟨areaIndex (2,5,7),true,(69043/500000)⟩⟩,
   .regular ⟨.polynomial 4,[245, 3, 13, 234, 211],⟨areaIndex (4,8,9),true,(123783/1000000)⟩⟩, .regular ⟨.polynomial 5,[268, 13, 11, 165, 210],⟨areaIndex (0,2,5),true,(37661/250000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 30, 2, 227, 22],⟨areaIndex (2,5,8),true,(8129/62500)⟩⟩, .regular ⟨.polynomial 7,[11, 245, 256, 16, 219],⟨areaIndex (4,7,9),true,(72307/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(72307/500000)⟩, ⟨areaIndex (2,5,8),true,(8129/62500)⟩, ⟨areaIndex (0,2,5),true,(37661/250000)⟩,
   ⟨areaIndex (4,8,9),true,(123783/1000000)⟩, ⟨areaIndex (2,5,7),true,(69043/500000)⟩, ⟨areaIndex (0,1,3),true,(236341/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(285251/1000000)⟩, ⟨areaIndex (2,4,9),true,(330599/1000000)⟩, ⟨areaIndex (2,4,5),true,(78983/250000)⟩,
   ⟨areaIndex (2,3,8),true,(4972/15625)⟩, ⟨areaIndex (2,3,4),true,(340921/1000000)⟩, ⟨areaIndex (1,2,4),true,(364341/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 55,[16, 257, 42, 56, 241, 22, 38],⟨areaIndex (0,3,7),true,(82521/500000)⟩⟩, .regular ⟨.polynomial 51,[16, 247, 240, 50, 14, 254, 213],⟨areaIndex (0,2,7),true,(108757/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[248, 17, 259, 13, 51, 241, 41],⟨areaIndex (0,1,7),true,(36783/250000)⟩⟩, .regular ⟨.polynomial 10,[232, 10, 225, 13, 45, 241, 38],⟨areaIndex (3,8,9),true,(17531/125000)⟩⟩,
   .regular ⟨.polynomial 11,[276, 0, 21, 267, 53, 235, 221],⟨areaIndex (1,3,8),true,(126483/1000000)⟩⟩, .regular ⟨.polynomial 12,[277, 227, 22, 31, 54, 230, 222],⟨areaIndex (1,5,8),true,(137919/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[258, 263, 20, 252, 277, 232, 182],⟨areaIndex (5,7,9),true,(16143/125000)⟩⟩, .regular ⟨.polynomial 16,[55, 229, 21, 13, 9, 3, 174],⟨areaIndex (0,8,9),true,(77409/500000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 265, 254],⟨areaIndex (0,1,9),true,(83283/250000)⟩⟩, .regular ⟨.polynomial 56,[7, 8, 252],⟨areaIndex (0,2,3),true,(366799/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 267, 244],⟨areaIndex (0,2,9),true,(294757/1000000)⟩⟩, .regular ⟨.polynomial 18,[271, 3, 14],⟨areaIndex (0,4,9),true,(371601/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(371601/1000000)⟩, ⟨areaIndex (0,2,9),true,(294757/1000000)⟩, ⟨areaIndex (0,2,3),true,(366799/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(83283/250000)⟩, ⟨areaIndex (0,8,9),true,(77409/500000)⟩, ⟨areaIndex (5,7,9),true,(16143/125000)⟩,
   ⟨areaIndex (1,5,8),true,(137919/1000000)⟩, ⟨areaIndex (1,3,8),true,(126483/1000000)⟩, ⟨areaIndex (3,8,9),true,(17531/125000)⟩,
   ⟨areaIndex (0,1,7),true,(36783/250000)⟩, ⟨areaIndex (0,2,7),true,(108757/1000000)⟩, ⟨areaIndex (0,3,7),true,(82521/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 22,[250, 13, 237],⟨areaIndex (2,4,5),true,(9877/31250)⟩⟩, .regular ⟨.polynomial 23,[252, 247, 13],⟨areaIndex (2,4,9),true,(165307/500000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 248, 7],⟨areaIndex (2,5,9),true,(36023/100000)⟩⟩, .regular ⟨.polynomial 25,[244, 11, 237],⟨areaIndex (3,5,9),true,(40781/125000)⟩⟩,
   .regular ⟨.polynomial 26,[241, 19, 238],⟨areaIndex (4,5,9),true,(309783/1000000)⟩⟩, .regular ⟨.polynomial 27,[22],⟨areaIndex (0,3,4),false,(763659/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,9),false,(21373/31250)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,5,9),false,(690217/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (4,5,9),false,(63977/100000)⟩⟩, .regular ⟨.polynomial 33,[37],⟨areaIndex (3,4,5),false,(149149/500000)⟩⟩,
   .regular ⟨.polynomial 34,[32],⟨areaIndex (2,4,5),false,(659079/1000000)⟩⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (2,3,4),false,(21373/31250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(21373/31250)⟩, ⟨areaIndex (2,4,5),false,(659079/1000000)⟩, ⟨areaIndex (3,4,5),false,(149149/500000)⟩,
   ⟨areaIndex (4,5,9),false,(63977/100000)⟩, ⟨areaIndex (2,5,9),false,(690217/1000000)⟩, ⟨areaIndex (2,4,9),false,(21373/31250)⟩,
   ⟨areaIndex (0,3,4),false,(763659/1000000)⟩, ⟨areaIndex (4,5,9),true,(309783/1000000)⟩, ⟨areaIndex (3,5,9),true,(40781/125000)⟩,
   ⟨areaIndex (2,5,9),true,(36023/100000)⟩, ⟨areaIndex (2,4,9),true,(165307/500000)⟩, ⟨areaIndex (2,4,5),true,(9877/31250)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[244, 270, 281, 21, 12, 41],⟨areaIndex (4,7,9),true,(14473/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[245, 271, 282, 22, 51, 19, 247],⟨areaIndex (5,7,8),true,(50997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[244, 260, 283, 24, 291, 36, 256],⟨areaIndex (3,4,7),true,(155061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[245, 261, 284, 25, 290, 36, 23],⟨areaIndex (3,7,8),true,(133113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[10, 259, 288, 291, 19, 278, 45],⟨areaIndex (1,8,9),true,(336753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 260, 289, 292, 286, 255, 4],⟨areaIndex (7,8,9),true,(99299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[245, 268, 279, 50, 47, 16],⟨areaIndex (4,8,9),true,(24757/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[245, 262, 280, 26, 302, 45, 293],⟨areaIndex (0,5,8),true,(22929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[244, 1, 3, 281, 248, 8, 273],⟨areaIndex (2,3,8),false,(608153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 6, 272, 276, 49, 20],⟨areaIndex (2,5,7),true,(138393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 7, 273, 277, 201, 266],⟨areaIndex (3,5,7),false,(647691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 8, 274, 278, 12, 13],⟨areaIndex (4,5,7),false,(520401/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(520401/1000000)⟩, ⟨areaIndex (3,5,7),false,(647691/1000000)⟩, ⟨areaIndex (2,5,7),true,(138393/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(608153/1000000)⟩, ⟨areaIndex (0,5,8),true,(22929/200000)⟩, ⟨areaIndex (4,8,9),true,(24757/200000)⟩,
   ⟨areaIndex (7,8,9),true,(99299/1000000)⟩, ⟨areaIndex (1,8,9),true,(336753/1000000)⟩, ⟨areaIndex (3,7,8),true,(133113/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(155061/1000000)⟩, ⟨areaIndex (5,7,8),true,(50997/500000)⟩, ⟨areaIndex (4,7,9),true,(14473/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 8, 271, 279, 38, 50, 4],⟨areaIndex (0,5,7),true,(37741/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 11, 9, 266, 53, 3],⟨areaIndex (2,5,8),true,(13037/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 12, 262, 263, 49, 206, 292],⟨areaIndex (1,2,8),true,(8971/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[18, 261, 8, 264, 54, 41, 28],⟨areaIndex (0,2,8),true,(51623/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[19, 262, 9, 265, 53, 3, 297],⟨areaIndex (0,7,8),true,(68841/500000)⟩⟩, .regular ⟨.polynomial 35,[265, 11],⟨areaIndex (1,4,9),true,(699149/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[277, 16],⟨areaIndex (2,3,5),true,(175461/250000)⟩⟩, .regular ⟨.polynomial 38,[3, 303, 281],⟨areaIndex (0,2,4),true,(98123/250000)⟩⟩,
   .regular ⟨.polynomial 39,[307, 12, 273],⟨areaIndex (0,3,5),true,(60129/200000)⟩⟩, .regular ⟨.polynomial 40,[305, 4, 269],⟨areaIndex (0,4,7),true,(161841/500000)⟩⟩,
   .regular ⟨.polynomial 41,[306, 38, 15],⟨areaIndex (0,4,9),true,(371603/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 296, 285],⟨areaIndex (1,2,4),true,(18271/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(18271/50000)⟩, ⟨areaIndex (0,4,9),true,(371603/1000000)⟩, ⟨areaIndex (0,4,7),true,(161841/500000)⟩,
   ⟨areaIndex (0,3,5),true,(60129/200000)⟩, ⟨areaIndex (0,2,4),true,(98123/250000)⟩, ⟨areaIndex (2,3,5),true,(175461/250000)⟩,
   ⟨areaIndex (1,4,9),true,(699149/1000000)⟩, ⟨areaIndex (0,7,8),true,(68841/500000)⟩, ⟨areaIndex (0,2,8),true,(51623/250000)⟩,
   ⟨areaIndex (1,2,8),true,(8971/50000)⟩, ⟨areaIndex (2,5,8),true,(13037/100000)⟩, ⟨areaIndex (0,5,7),true,(37741/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 43,[291, 287, 21],⟨areaIndex (2,3,4),true,(341061/1000000)⟩⟩, .regular ⟨.polynomial 44,[292, 284, 21],⟨areaIndex (2,3,8),true,(319113/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[288, 12, 275],⟨areaIndex (2,4,5),true,(31637/100000)⟩⟩, .regular ⟨.polynomial 46,[290, 285, 26],⟨areaIndex (2,4,9),true,(33073/100000)⟩⟩,
   .regular ⟨.polynomial 48,[287, 286, 22],⟨areaIndex (2,8,9),true,(285299/1000000)⟩⟩, .regular ⟨.polynomial 1,[324, 303, 44, 305, 264],⟨areaIndex (0,1,3),true,(238817/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 293, 297, 3, 30],⟨areaIndex (2,5,7),true,(69227/500000)⟩⟩, .regular ⟨.polynomial 4,[304, 3, 13, 293, 270],⟨areaIndex (4,8,9),true,(24761/200000)⟩⟩,
   .regular ⟨.polynomial 5,[327, 13, 11, 224, 269],⟨areaIndex (0,2,5),true,(18833/125000)⟩⟩, .regular ⟨.polynomial 54,[14, 31, 2, 286, 22],⟨areaIndex (2,5,8),true,(130401/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 304, 315, 16, 278],⟨areaIndex (4,7,9),true,(144737/1000000)⟩⟩, .regular ⟨.polynomial 55,[16, 316, 43, 57, 300, 22, 39],⟨areaIndex (0,3,7),true,(83157/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(83157/500000)⟩, ⟨areaIndex (4,7,9),true,(144737/1000000)⟩, ⟨areaIndex (2,5,8),true,(130401/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(18833/125000)⟩, ⟨areaIndex (4,8,9),true,(24761/200000)⟩, ⟨areaIndex (2,5,7),true,(69227/500000)⟩,
   ⟨areaIndex (0,1,3),true,(238817/1000000)⟩, ⟨areaIndex (2,8,9),true,(285299/1000000)⟩, ⟨areaIndex (2,4,9),true,(33073/100000)⟩,
   ⟨areaIndex (2,4,5),true,(31637/100000)⟩, ⟨areaIndex (2,3,8),true,(319113/1000000)⟩, ⟨areaIndex (2,3,4),true,(341061/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 51,[16, 306, 299, 51, 14, 313, 272],⟨areaIndex (0,2,7),true,(21879/200000)⟩⟩, .regular ⟨.polynomial 9,[307, 17, 318, 13, 52, 300, 42],⟨areaIndex (0,1,7),true,(148357/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[291, 10, 284, 13, 46, 300, 39],⟨areaIndex (3,8,9),true,(140829/1000000)⟩⟩, .regular ⟨.polynomial 11,[335, 0, 21, 326, 54, 294, 280],⟨areaIndex (1,3,8),true,(63487/500000)⟩⟩,
   .regular ⟨.polynomial 12,[336, 286, 22, 32, 55, 289, 281],⟨areaIndex (1,5,8),true,(138357/1000000)⟩⟩, .regular ⟨.polynomial 15,[317, 322, 20, 311, 336, 291, 241],⟨areaIndex (5,7,9),true,(129147/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 288, 21, 13, 9, 3, 233],⟨areaIndex (0,8,9),true,(38893/250000)⟩⟩, .regular ⟨.polynomial 17,[5, 324, 313],⟨areaIndex (0,1,9),true,(334357/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[7, 8, 311],⟨areaIndex (0,2,3),true,(368709/1000000)⟩⟩, .regular ⟨.polynomial 53,[8, 326, 303],⟨areaIndex (0,2,9),true,(59079/200000)⟩⟩,
   .regular ⟨.polynomial 18,[330, 3, 14],⟨areaIndex (0,4,9),true,(372377/1000000)⟩⟩, .regular ⟨.polynomial 22,[309, 13, 296],⟨areaIndex (2,4,5),true,(316401/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(316401/1000000)⟩, ⟨areaIndex (0,4,9),true,(372377/1000000)⟩, ⟨areaIndex (0,2,9),true,(59079/200000)⟩,
   ⟨areaIndex (0,2,3),true,(368709/1000000)⟩, ⟨areaIndex (0,1,9),true,(334357/1000000)⟩, ⟨areaIndex (0,8,9),true,(38893/250000)⟩,
   ⟨areaIndex (5,7,9),true,(129147/1000000)⟩, ⟨areaIndex (1,5,8),true,(138357/1000000)⟩, ⟨areaIndex (1,3,8),true,(63487/500000)⟩,
   ⟨areaIndex (3,8,9),true,(140829/1000000)⟩, ⟨areaIndex (0,1,7),true,(148357/1000000)⟩, ⟨areaIndex (0,2,7),true,(21879/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 23,[311, 306, 13],⟨areaIndex (2,4,9),true,(330737/1000000)⟩⟩, .regular ⟨.polynomial 24,[18, 307, 7],⟨areaIndex (2,5,9),true,(360601/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[303, 11, 296],⟨areaIndex (3,5,9),true,(326829/1000000)⟩⟩, .regular ⟨.polynomial 26,[300, 19, 297],⟨areaIndex (4,5,9),true,(61961/200000)⟩⟩,
   .regular ⟨.polynomial 27,[22],⟨areaIndex (0,3,4),false,(761183/1000000)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,9),false,(683599/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,5,9),false,(138039/200000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (4,5,9),false,(639399/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[37],⟨areaIndex (3,4,5),false,(74539/250000)⟩⟩, .regular ⟨.polynomial 34,[32],⟨areaIndex (2,4,5),false,(658939/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10],⟨areaIndex (2,3,4),false,(683599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[303, 329, 340, 21, 12, 41],⟨areaIndex (4,7,9),true,(144841/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(144841/1000000)⟩, ⟨areaIndex (2,3,4),false,(683599/1000000)⟩, ⟨areaIndex (2,4,5),false,(658939/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(74539/250000)⟩, ⟨areaIndex (4,5,9),false,(639399/1000000)⟩, ⟨areaIndex (2,5,9),false,(138039/200000)⟩,
   ⟨areaIndex (2,4,9),false,(683599/1000000)⟩, ⟨areaIndex (0,3,4),false,(761183/1000000)⟩, ⟨areaIndex (4,5,9),true,(61961/200000)⟩,
   ⟨areaIndex (3,5,9),true,(326829/1000000)⟩, ⟨areaIndex (2,5,9),true,(360601/1000000)⟩, ⟨areaIndex (2,4,9),true,(330737/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[304, 330, 341, 22, 52, 19, 306],⟨areaIndex (5,7,8),true,(12757/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[303, 319, 342, 24, 350, 36, 315],⟨areaIndex (3,4,7),true,(155081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[304, 320, 343, 25, 349, 36, 23],⟨areaIndex (3,7,8),true,(66693/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[10, 318, 347, 350, 19, 337, 45],⟨areaIndex (1,8,9),true,(42137/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 319, 348, 351, 345, 314, 4],⟨areaIndex (7,8,9),true,(99333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[304, 327, 338, 50, 47, 16],⟨areaIndex (4,8,9),true,(61903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[304, 321, 339, 26, 361, 45, 352],⟨areaIndex (0,5,8),true,(114647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[303, 1, 3, 340, 307, 8, 332],⟨areaIndex (2,3,8),false,(304011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 6, 331, 335, 49, 20],⟨areaIndex (2,5,7),true,(69263/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 7, 332, 336, 260, 325],⟨areaIndex (3,5,7),false,(647563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 8, 333, 337, 12, 13],⟨areaIndex (4,5,7),false,(130053/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 8, 330, 338, 38, 50, 4],⟨areaIndex (0,5,7),true,(150997/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(150997/1000000)⟩, ⟨areaIndex (4,5,7),false,(130053/250000)⟩, ⟨areaIndex (3,5,7),false,(647563/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(69263/500000)⟩, ⟨areaIndex (2,3,8),false,(304011/500000)⟩, ⟨areaIndex (0,5,8),true,(114647/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(61903/500000)⟩, ⟨areaIndex (7,8,9),true,(99333/1000000)⟩, ⟨areaIndex (1,8,9),true,(42137/125000)⟩,
   ⟨areaIndex (3,7,8),true,(66693/500000)⟩, ⟨areaIndex (3,4,7),true,(155081/1000000)⟩, ⟨areaIndex (5,7,8),true,(12757/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 11, 9, 325, 53, 3],⟨areaIndex (2,5,8),true,(26101/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 12, 321, 322, 49, 265, 351],⟨areaIndex (1,2,8),true,(35939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[18, 320, 8, 323, 54, 41, 28],⟨areaIndex (0,2,8),true,(25861/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[19, 321, 9, 324, 53, 3, 356],⟨areaIndex (0,7,8),true,(68891/500000)⟩⟩,
   .regular ⟨.polynomial 35,[324, 11],⟨areaIndex (1,4,9),true,(699183/1000000)⟩⟩, .regular ⟨.polynomial 36,[336, 16],⟨areaIndex (2,3,5),true,(350953/500000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 362, 340],⟨areaIndex (0,2,4),true,(49111/125000)⟩⟩, .regular ⟨.polynomial 39,[366, 12, 332],⟨areaIndex (0,3,5),true,(300647/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[364, 4, 328],⟨areaIndex (0,4,7),true,(161891/500000)⟩⟩, .regular ⟨.polynomial 41,[365, 38, 15],⟨areaIndex (0,4,9),true,(186189/500000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 355, 344],⟨areaIndex (1,2,4),true,(73139/200000)⟩⟩, .regular ⟨.polynomial 43,[350, 346, 21],⟨areaIndex (2,3,4),true,(341081/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(341081/1000000)⟩, ⟨areaIndex (1,2,4),true,(73139/200000)⟩, ⟨areaIndex (0,4,9),true,(186189/500000)⟩,
   ⟨areaIndex (0,4,7),true,(161891/500000)⟩, ⟨areaIndex (0,3,5),true,(300647/1000000)⟩, ⟨areaIndex (0,2,4),true,(49111/125000)⟩,
   ⟨areaIndex (2,3,5),true,(350953/500000)⟩, ⟨areaIndex (1,4,9),true,(699183/1000000)⟩, ⟨areaIndex (0,7,8),true,(68891/500000)⟩,
   ⟨areaIndex (0,2,8),true,(25861/125000)⟩, ⟨areaIndex (1,2,8),true,(35939/200000)⟩, ⟨areaIndex (2,5,8),true,(26101/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[351, 343, 21],⟨areaIndex (2,3,8),true,(159693/500000)⟩⟩, .regular ⟨.polynomial 45,[347, 12, 334],⟨areaIndex (2,4,5),true,(63301/200000)⟩⟩,
   .regular ⟨.polynomial 46,[349, 344, 26],⟨areaIndex (2,4,9),true,(330841/1000000)⟩⟩, .regular ⟨.polynomial 48,[346, 345, 22],⟨areaIndex (2,8,9),true,(285333/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[383, 362, 44, 364, 323],⟨areaIndex (0,1,3),true,(59899/250000)⟩⟩, .regular ⟨.polynomial 2,[11, 352, 356, 3, 30],⟨areaIndex (2,5,7),true,(138549/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[363, 3, 13, 352, 329],⟨areaIndex (4,8,9),true,(61911/500000)⟩⟩, .regular ⟨.polynomial 5,[386, 13, 11, 283, 328],⟨areaIndex (0,2,5),true,(15067/100000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 31, 2, 345, 22],⟨areaIndex (2,5,8),true,(65259/500000)⟩⟩, .regular ⟨.polynomial 7,[11, 363, 374, 16, 337],⟨areaIndex (4,7,9),true,(72423/500000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 375, 43, 57, 359, 22, 39],⟨areaIndex (0,3,7),true,(6669/40000)⟩⟩, .regular ⟨.polynomial 51,[16, 365, 358, 51, 14, 372, 331],⟨areaIndex (0,2,7),true,(54787/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(54787/500000)⟩, ⟨areaIndex (0,3,7),true,(6669/40000)⟩, ⟨areaIndex (4,7,9),true,(72423/500000)⟩,
   ⟨areaIndex (2,5,8),true,(65259/500000)⟩, ⟨areaIndex (0,2,5),true,(15067/100000)⟩, ⟨areaIndex (4,8,9),true,(61911/500000)⟩,
   ⟨areaIndex (2,5,7),true,(138549/1000000)⟩, ⟨areaIndex (0,1,3),true,(59899/250000)⟩, ⟨areaIndex (2,8,9),true,(285333/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(330841/1000000)⟩, ⟨areaIndex (2,4,5),true,(63301/200000)⟩, ⟨areaIndex (2,3,8),true,(159693/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 9,[366, 17, 377, 13, 52, 359, 42],⟨areaIndex (0,1,7),true,(9293/62500)⟩⟩, .regular ⟨.polynomial 10,[350, 10, 343, 13, 46, 359, 39],⟨areaIndex (3,8,9),true,(140959/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[394, 0, 21, 385, 54, 353, 339],⟨areaIndex (1,3,8),true,(127123/1000000)⟩⟩, .regular ⟨.polynomial 12,[395, 345, 22, 32, 55, 348, 340],⟨areaIndex (1,5,8),true,(138493/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 346, 20, 12, 8, 2, 291],⟨areaIndex (0,8,9),true,(77901/500000)⟩⟩, .regular ⟨.polynomial 17,[4, 382, 371],⟨areaIndex (0,1,9),true,(10459/31250)⟩⟩,
   .regular ⟨.polynomial 56,[6, 7, 369],⟨areaIndex (0,2,3),true,(369299/1000000)⟩⟩, .regular ⟨.polynomial 53,[7, 384, 361],⟨areaIndex (0,2,9),true,(147787/500000)⟩⟩,
   .regular ⟨.polynomial 18,[388, 3, 13],⟨areaIndex (0,4,9),true,(23289/62500)⟩⟩, .regular ⟨.polynomial 22,[367, 12, 354],⟨areaIndex (2,4,5),true,(158259/500000)⟩⟩,
   .regular ⟨.polynomial 23,[369, 364, 12],⟨areaIndex (2,4,9),true,(165423/500000)⟩⟩, .regular ⟨.polynomial 24,[17, 365, 65],⟨areaIndex (2,5,9),true,(45087/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(45087/125000)⟩, ⟨areaIndex (2,4,9),true,(165423/500000)⟩, ⟨areaIndex (2,4,5),true,(158259/500000)⟩,
   ⟨areaIndex (0,4,9),true,(23289/62500)⟩, ⟨areaIndex (0,2,9),true,(147787/500000)⟩, ⟨areaIndex (0,2,3),true,(369299/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(10459/31250)⟩, ⟨areaIndex (0,8,9),true,(77901/500000)⟩, ⟨areaIndex (1,5,8),true,(138493/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(127123/1000000)⟩, ⟨areaIndex (3,8,9),true,(140959/1000000)⟩, ⟨areaIndex (0,1,7),true,(9293/62500)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 25,[361, 10, 354],⟨areaIndex (3,5,9),true,(326959/1000000)⟩⟩, .regular ⟨.polynomial 26,[358, 18, 355],⟨areaIndex (4,5,9),true,(154911/500000)⟩⟩,
   .regular ⟨.polynomial 27,[21],⟨areaIndex (0,3,4),false,(190101/250000)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,9),false,(341741/500000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,5,9),false,(345089/500000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (4,5,9),false,(79913/125000)⟩⟩,
   .regular ⟨.polynomial 33,[36],⟨areaIndex (3,4,5),false,(149047/500000)⟩⟩, .regular ⟨.polynomial 34,[31],⟨areaIndex (2,4,5),false,(658919/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10],⟨areaIndex (2,3,4),false,(341741/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[361, 387, 398, 20, 12, 40],⟨areaIndex (4,7,9),true,(144879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[362, 388, 399, 21, 51, 18, 364],⟨areaIndex (5,7,8),true,(4083/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[361, 377, 400, 23, 408, 35, 373],⟨areaIndex (3,4,7),true,(38771/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(38771/250000)⟩, ⟨areaIndex (5,7,8),true,(4083/40000)⟩, ⟨areaIndex (4,7,9),true,(144879/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(341741/500000)⟩, ⟨areaIndex (2,4,5),false,(658919/1000000)⟩, ⟨areaIndex (3,4,5),false,(149047/500000)⟩,
   ⟨areaIndex (4,5,9),false,(79913/125000)⟩, ⟨areaIndex (2,5,9),false,(345089/500000)⟩, ⟨areaIndex (2,4,9),false,(341741/500000)⟩,
   ⟨areaIndex (0,3,4),false,(190101/250000)⟩, ⟨areaIndex (4,5,9),true,(154911/500000)⟩, ⟨areaIndex (3,5,9),true,(326959/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[362, 378, 401, 24, 407, 35, 22],⟨areaIndex (3,7,8),true,(6673/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[10, 376, 405, 408, 19, 395, 44],⟨areaIndex (1,8,9),true,(843/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 377, 406, 409, 403, 372, 4],⟨areaIndex (7,8,9),true,(6209/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[362, 385, 396, 49, 46, 16],⟨areaIndex (4,8,9),true,(123823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[362, 379, 397, 25, 419, 44, 410],⟨areaIndex (0,5,8),true,(14331/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[361, 1, 3, 398, 365, 8, 390],⟨areaIndex (2,3,8),false,(75997/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 6, 389, 393, 48, 20],⟨areaIndex (2,5,7),true,(69287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 7, 390, 394, 318, 383],⟨areaIndex (3,5,7),false,(647519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 8, 391, 395, 12, 13],⟨areaIndex (4,5,7),false,(104033/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 8, 388, 396, 37, 49, 4],⟨areaIndex (0,5,7),true,(151007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 11, 9, 383, 52, 3],⟨areaIndex (2,5,8),true,(130551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 12, 379, 380, 48, 323, 409],⟨areaIndex (1,2,8),true,(179767/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(179767/1000000)⟩, ⟨areaIndex (2,5,8),true,(130551/1000000)⟩, ⟨areaIndex (0,5,7),true,(151007/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(104033/200000)⟩, ⟨areaIndex (3,5,7),false,(647519/1000000)⟩, ⟨areaIndex (2,5,7),true,(69287/500000)⟩,
   ⟨areaIndex (2,3,8),false,(75997/125000)⟩, ⟨areaIndex (0,5,8),true,(14331/125000)⟩, ⟨areaIndex (4,8,9),true,(123823/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(6209/62500)⟩, ⟨areaIndex (1,8,9),true,(843/2500)⟩, ⟨areaIndex (3,7,8),true,(6673/50000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[18, 378, 8, 381, 53, 40, 28],⟨areaIndex (0,2,8),true,(25873/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[19, 379, 9, 382, 52, 3, 414],⟨areaIndex (0,7,8),true,(137807/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[382, 11],⟨areaIndex (1,4,9),true,(349597/500000)⟩⟩, .regular ⟨.polynomial 36,[394, 16],⟨areaIndex (2,3,5),true,(28077/40000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 420, 398],⟨areaIndex (0,2,4),true,(49123/125000)⟩⟩, .regular ⟨.polynomial 39,[424, 12, 390],⟨areaIndex (0,3,5),true,(37581/125000)⟩⟩,
   .regular ⟨.polynomial 40,[422, 4, 386],⟨areaIndex (0,4,7),true,(323807/1000000)⟩⟩, .regular ⟨.polynomial 41,[423, 38, 15],⟨areaIndex (0,4,9),true,(2981/8000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 413, 402],⟨areaIndex (1,2,4),true,(365767/1000000)⟩⟩, .regular ⟨.polynomial 43,[408, 404, 21],⟨areaIndex (2,3,4),true,(85271/250000)⟩⟩,
   .regular ⟨.polynomial 44,[409, 401, 21],⟨areaIndex (2,3,8),true,(15973/50000)⟩⟩, .regular ⟨.polynomial 45,[405, 12, 392],⟨areaIndex (2,4,5),true,(316551/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(316551/1000000)⟩, ⟨areaIndex (2,3,8),true,(15973/50000)⟩, ⟨areaIndex (2,3,4),true,(85271/250000)⟩,
   ⟨areaIndex (1,2,4),true,(365767/1000000)⟩, ⟨areaIndex (0,4,9),true,(2981/8000)⟩, ⟨areaIndex (0,4,7),true,(323807/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(37581/125000)⟩, ⟨areaIndex (0,2,4),true,(49123/125000)⟩, ⟨areaIndex (2,3,5),true,(28077/40000)⟩,
   ⟨areaIndex (1,4,9),true,(349597/500000)⟩, ⟨areaIndex (0,7,8),true,(137807/1000000)⟩, ⟨areaIndex (0,2,8),true,(25873/125000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 46,[407, 402, 26],⟨areaIndex (2,4,9),true,(330879/1000000)⟩⟩, .regular ⟨.polynomial 48,[404, 403, 22],⟨areaIndex (2,8,9),true,(8917/31250)⟩⟩,
   .regular ⟨.polynomial 1,[441, 420, 44, 422, 381],⟨areaIndex (0,1,3),true,(119903/500000)⟩⟩, .regular ⟨.polynomial 2,[11, 410, 414, 3, 30],⟨areaIndex (2,5,7),true,(138581/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[421, 3, 13, 410, 387],⟨areaIndex (4,8,9),true,(30957/250000)⟩⟩, .regular ⟨.polynomial 5,[444, 13, 11, 341, 386],⟨areaIndex (0,2,5),true,(9417/62500)⟩⟩,
   .regular ⟨.polynomial 54,[14, 31, 2, 403, 22],⟨areaIndex (2,5,8),true,(26111/200000)⟩⟩, .regular ⟨.polynomial 7,[11, 421, 432, 16, 395],⟨areaIndex (4,7,9),true,(144881/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 433, 43, 56, 417, 22, 39],⟨areaIndex (0,3,7),true,(166839/1000000)⟩⟩, .regular ⟨.polynomial 51,[16, 423, 416, 51, 14, 430, 389],⟨areaIndex (0,2,7),true,(109621/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[424, 17, 435, 13, 52, 417, 42],⟨areaIndex (0,1,7),true,(74391/500000)⟩⟩, .regular ⟨.polynomial 10,[408, 10, 401, 13, 46, 417, 39],⟨areaIndex (3,8,9),true,(35247/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(35247/250000)⟩, ⟨areaIndex (0,1,7),true,(74391/500000)⟩, ⟨areaIndex (0,2,7),true,(109621/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(166839/1000000)⟩, ⟨areaIndex (4,7,9),true,(144881/1000000)⟩, ⟨areaIndex (2,5,8),true,(26111/200000)⟩,
   ⟨areaIndex (0,2,5),true,(9417/62500)⟩, ⟨areaIndex (4,8,9),true,(30957/250000)⟩, ⟨areaIndex (2,5,7),true,(138581/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(119903/500000)⟩, ⟨areaIndex (2,8,9),true,(8917/31250)⟩, ⟨areaIndex (2,4,9),true,(330879/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 12,[452, 402, 21, 31, 54, 405, 397],⟨areaIndex (1,5,8),true,(138531/1000000)⟩⟩, .regular ⟨.polynomial 16,[54, 403, 19, 11, 7, 1, 348],⟨areaIndex (0,8,9),true,(155871/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 439, 428],⟨areaIndex (0,1,9),true,(167391/500000)⟩⟩, .regular ⟨.polynomial 56,[5, 6, 426],⟨areaIndex (0,2,3),true,(18473/50000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 441, 418],⟨areaIndex (0,2,9),true,(295621/1000000)⟩⟩, .regular ⟨.polynomial 18,[445, 3, 12],⟨areaIndex (0,4,9),true,(372699/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[424, 11, 411],⟨areaIndex (2,4,5),true,(63311/200000)⟩⟩, .regular ⟨.polynomial 23,[426, 421, 11],⟨areaIndex (2,4,9),true,(330881/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 422, 122],⟨areaIndex (2,5,9),true,(45091/125000)⟩⟩, .regular ⟨.polynomial 25,[418, 9, 411],⟨areaIndex (3,5,9),true,(81747/250000)⟩⟩,
   .regular ⟨.polynomial 27,[19],⟨areaIndex (0,3,4),false,(380097/500000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,9),false,(136689/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(136689/200000)⟩, ⟨areaIndex (0,3,4),false,(380097/500000)⟩, ⟨areaIndex (3,5,9),true,(81747/250000)⟩,
   ⟨areaIndex (2,5,9),true,(45091/125000)⟩, ⟨areaIndex (2,4,9),true,(330881/1000000)⟩, ⟨areaIndex (2,4,5),true,(63311/200000)⟩,
   ⟨areaIndex (0,4,9),true,(372699/1000000)⟩, ⟨areaIndex (0,2,9),true,(295621/1000000)⟩, ⟨areaIndex (0,2,3),true,(18473/50000)⟩,
   ⟨areaIndex (0,1,9),true,(167391/500000)⟩, ⟨areaIndex (0,8,9),true,(155871/1000000)⟩, ⟨areaIndex (1,5,8),true,(138531/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 29,[3],⟨areaIndex (4,5,9),false,(79909/125000)⟩⟩, .regular ⟨.polynomial 33,[33],⟨areaIndex (3,4,5),false,(11923/40000)⟩⟩,
   .regular ⟨.polynomial 34,[28],⟨areaIndex (2,4,5),false,(164729/250000)⟩⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (2,3,4),false,(136689/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[416, 442, 453, 17, 10, 37],⟨areaIndex (4,7,9),true,(144891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[417, 443, 454, 18, 48, 16, 419],⟨areaIndex (5,7,8),true,(319/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[416, 432, 455, 20, 461, 31, 18],⟨areaIndex (3,7,8),true,(133479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 430, 459, 462, 16, 449, 40],⟨areaIndex (1,8,9),true,(337229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 431, 460, 463, 457, 426, 3],⟨areaIndex (7,8,9),true,(24837/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[416, 439, 450, 45, 42, 13],⟨areaIndex (4,8,9),true,(123829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[414, 0, 2, 451, 418, 6, 443],⟨areaIndex (2,3,8),false,(303981/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 59, 442, 446, 43, 16],⟨areaIndex (2,5,7),true,(138589/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(138589/1000000)⟩, ⟨areaIndex (2,3,8),false,(303981/500000)⟩, ⟨areaIndex (4,8,9),true,(123829/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(24837/250000)⟩, ⟨areaIndex (1,8,9),true,(337229/1000000)⟩, ⟨areaIndex (3,7,8),true,(133479/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(319/3125)⟩, ⟨areaIndex (4,7,9),true,(144891/1000000)⟩, ⟨areaIndex (2,3,4),false,(136689/200000)⟩,
   ⟨areaIndex (2,4,5),false,(164729/250000)⟩, ⟨areaIndex (3,4,5),false,(11923/40000)⟩, ⟨areaIndex (4,5,9),false,(79909/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 60, 443, 447, 371, 436],⟨areaIndex (3,5,7),false,(129501/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 61, 444, 448, 10, 11],⟨areaIndex (4,5,7),false,(520153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 7, 441, 449, 32, 44, 57],⟨areaIndex (0,5,7),true,(151009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 9, 8, 436, 47, 3],⟨areaIndex (2,5,8),true,(32641/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 10, 432, 433, 43, 376, 462],⟨areaIndex (1,2,8),true,(89893/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[16, 431, 7, 434, 48, 35, 24],⟨areaIndex (0,2,8),true,(207009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 432, 8, 435, 47, 3, 467],⟨areaIndex (0,7,8),true,(137813/1000000)⟩⟩, .regular ⟨.polynomial 35,[435, 10],⟨areaIndex (1,4,9),true,(349599/500000)⟩⟩,
   .regular ⟨.polynomial 36,[447, 14],⟨areaIndex (2,3,5),true,(70193/100000)⟩⟩, .regular ⟨.polynomial 38,[3, 473, 451],⟨areaIndex (0,2,4),true,(393009/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[474, 3, 438],⟨areaIndex (0,4,7),true,(323813/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 464, 453],⟨areaIndex (1,2,4),true,(182893/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(182893/500000)⟩, ⟨areaIndex (0,4,7),true,(323813/1000000)⟩, ⟨areaIndex (0,2,4),true,(393009/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(70193/100000)⟩, ⟨areaIndex (1,4,9),true,(349599/500000)⟩, ⟨areaIndex (0,7,8),true,(137813/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(207009/1000000)⟩, ⟨areaIndex (1,2,8),true,(89893/500000)⟩, ⟨areaIndex (2,5,8),true,(32641/250000)⟩,
   ⟨areaIndex (0,5,7),true,(151009/1000000)⟩, ⟨areaIndex (4,5,7),false,(520153/1000000)⟩, ⟨areaIndex (3,5,7),false,(129501/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 44,[459, 451, 17],⟨areaIndex (2,3,8),true,(319479/1000000)⟩⟩, .regular ⟨.polynomial 45,[455, 9, 442],⟨areaIndex (2,4,5),true,(79141/250000)⟩⟩,
   .regular ⟨.polynomial 46,[457, 452, 21],⟨areaIndex (2,4,9),true,(330891/1000000)⟩⟩, .regular ⟨.polynomial 48,[454, 453, 18],⟨areaIndex (2,8,9),true,(71337/250000)⟩⟩,
   .regular ⟨.polynomial 1,[491, 470, 37, 472, 431],⟨areaIndex (0,1,3),true,(119933/500000)⟩⟩, .regular ⟨.polynomial 2,[8, 460, 464, 3, 25],⟨areaIndex (2,5,7),true,(138591/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[471, 3, 10, 460, 437],⟨areaIndex (4,8,9),true,(12383/100000)⟩⟩, .regular ⟨.polynomial 54,[10, 25, 1, 452, 18],⟨areaIndex (2,5,8),true,(26113/200000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 470, 463, 41, 9, 477, 436],⟨areaIndex (0,2,7),true,(54817/500000)⟩⟩, .regular ⟨.polynomial 9,[471, 11, 482, 9, 42, 464, 33],⟨areaIndex (0,1,7),true,(18601/125000)⟩⟩,
   .regular ⟨.polynomial 10,[455, 7, 448, 60, 36, 464, 31],⟨areaIndex (3,8,9),true,(70497/500000)⟩⟩, .regular ⟨.polynomial 12,[499, 449, 15, 78, 44, 452, 444],⟨areaIndex (1,5,8),true,(138541/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(138541/1000000)⟩, ⟨areaIndex (3,8,9),true,(70497/500000)⟩, ⟨areaIndex (0,1,7),true,(18601/125000)⟩,
   ⟨areaIndex (0,2,7),true,(54817/500000)⟩, ⟨areaIndex (2,5,8),true,(26113/200000)⟩, ⟨areaIndex (4,8,9),true,(12383/100000)⟩,
   ⟨areaIndex (2,5,7),true,(138591/1000000)⟩, ⟨areaIndex (0,1,3),true,(119933/500000)⟩, ⟨areaIndex (2,8,9),true,(71337/250000)⟩,
   ⟨areaIndex (2,4,9),true,(330891/1000000)⟩, ⟨areaIndex (2,4,5),true,(79141/250000)⟩, ⟨areaIndex (2,3,8),true,(319479/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 16,[44, 450, 66, 8, 54, 1, 395],⟨areaIndex (0,8,9),true,(15589/100000)⟩⟩, .regular ⟨.polynomial 17,[3, 486, 475],⟨areaIndex (0,1,9),true,(41851/125000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 487, 464],⟨areaIndex (0,2,9),true,(147817/500000)⟩⟩, .regular ⟨.polynomial 18,[491, 2, 8],⟨areaIndex (0,4,9),true,(4659/12500)⟩⟩,
   .regular ⟨.polynomial 22,[470, 8, 457],⟨areaIndex (2,4,5),true,(63313/200000)⟩⟩, .regular ⟨.polynomial 24,[11, 467, 167],⟨areaIndex (2,5,9),true,(180369/500000)⟩⟩,
   .regular ⟨.polynomial 25,[463, 7, 456],⟨areaIndex (3,5,9),true,(163497/500000)⟩⟩, .regular ⟨.polynomial 27,[14],⟨areaIndex (0,3,4),false,(380067/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,9),false,(136687/200000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (4,5,9),false,(319631/500000)⟩⟩,
   .regular ⟨.polynomial 33,[25],⟨areaIndex (3,4,5),false,(29807/100000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(136687/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(136687/200000)⟩, ⟨areaIndex (3,4,5),false,(29807/100000)⟩, ⟨areaIndex (4,5,9),false,(319631/500000)⟩,
   ⟨areaIndex (2,4,9),false,(136687/200000)⟩, ⟨areaIndex (0,3,4),false,(380067/500000)⟩, ⟨areaIndex (3,5,9),true,(163497/500000)⟩,
   ⟨areaIndex (2,5,9),true,(180369/500000)⟩, ⟨areaIndex (2,4,5),true,(63313/200000)⟩, ⟨areaIndex (0,4,9),true,(4659/12500)⟩,
   ⟨areaIndex (0,2,9),true,(147817/500000)⟩, ⟨areaIndex (0,1,9),true,(41851/125000)⟩, ⟨areaIndex (0,8,9),true,(15589/100000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[460, 486, 497, 14, 8, 28],⟨areaIndex (4,7,9),true,(72447/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[461, 487, 498, 15, 92, 13, 463],⟨areaIndex (5,7,8),true,(51041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[460, 476, 499, 17, 505, 25, 15],⟨areaIndex (3,7,8),true,(33371/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[7, 474, 503, 506, 13, 493, 31],⟨areaIndex (1,8,9),true,(337237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 475, 504, 507, 501, 470, 3],⟨areaIndex (7,8,9),true,(99349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[457, 22, 1, 494, 461, 5, 486],⟨areaIndex (2,3,8),false,(303979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 102, 485, 489, 33, 13],⟨areaIndex (2,5,7),true,(69297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 103, 486, 490, 414, 479],⟨areaIndex (3,5,7),false,(647501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 104, 487, 491, 53, 9],⟨areaIndex (4,5,7),false,(10403/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 6, 484, 492, 75, 87, 100],⟨areaIndex (0,5,7),true,(15101/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 8, 7, 479, 37, 3],⟨areaIndex (2,5,8),true,(130569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 9, 475, 476, 35, 419, 505],⟨areaIndex (1,2,8),true,(179791/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(179791/1000000)⟩, ⟨areaIndex (2,5,8),true,(130569/1000000)⟩, ⟨areaIndex (0,5,7),true,(15101/100000)⟩,
   ⟨areaIndex (4,5,7),false,(10403/20000)⟩, ⟨areaIndex (3,5,7),false,(647501/1000000)⟩, ⟨areaIndex (2,5,7),true,(69297/500000)⟩,
   ⟨areaIndex (2,3,8),false,(303979/500000)⟩, ⟨areaIndex (7,8,9),true,(99349/1000000)⟩, ⟨areaIndex (1,8,9),true,(337237/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(33371/250000)⟩, ⟨areaIndex (5,7,8),true,(51041/500000)⟩, ⟨areaIndex (4,7,9),true,(72447/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[14, 474, 29, 477, 38, 78, 21],⟨areaIndex (0,2,8),true,(25877/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[15, 475, 30, 478, 38, 3, 510],⟨areaIndex (0,7,8),true,(27563/200000)⟩⟩,
   .regular ⟨.polynomial 35,[478, 9],⟨areaIndex (1,4,9),true,(699199/1000000)⟩⟩, .regular ⟨.polynomial 36,[490, 13],⟨areaIndex (2,3,5),true,(175483/250000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 516, 494],⟨areaIndex (0,2,4),true,(49127/125000)⟩⟩, .regular ⟨.polynomial 40,[517, 3, 481],⟨areaIndex (0,4,7),true,(64763/200000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 507, 496],⟨areaIndex (1,2,4),true,(365791/1000000)⟩⟩, .regular ⟨.polynomial 44,[502, 494, 16],⟨areaIndex (2,3,8),true,(79871/250000)⟩⟩,
   .regular ⟨.polynomial 45,[498, 9, 485],⟨areaIndex (2,4,5),true,(316569/1000000)⟩⟩, .regular ⟨.polynomial 46,[500, 495, 20],⟨areaIndex (2,4,9),true,(165447/500000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 496, 196],⟨areaIndex (2,5,9),true,(360741/1000000)⟩⟩, .regular ⟨.polynomial 1,[534, 513, 33, 515, 474],⟨areaIndex (0,1,3),true,(119941/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(119941/500000)⟩, ⟨areaIndex (2,5,9),true,(360741/1000000)⟩, ⟨areaIndex (2,4,9),true,(165447/500000)⟩,
   ⟨areaIndex (2,4,5),true,(316569/1000000)⟩, ⟨areaIndex (2,3,8),true,(79871/250000)⟩, ⟨areaIndex (1,2,4),true,(365791/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(64763/200000)⟩, ⟨areaIndex (0,2,4),true,(49127/125000)⟩, ⟨areaIndex (2,3,5),true,(175483/250000)⟩,
   ⟨areaIndex (1,4,9),true,(699199/1000000)⟩, ⟨areaIndex (0,7,8),true,(27563/200000)⟩, ⟨areaIndex (0,2,8),true,(25877/125000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 4,[513, 2, 9, 502, 479],⟨areaIndex (4,8,9),true,(123831/1000000)⟩⟩, .regular ⟨.polynomial 5,[536, 9, 103, 433, 478],⟨areaIndex (0,2,5),true,(150673/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 512, 505, 36, 8, 519, 478],⟨areaIndex (0,2,7),true,(54819/500000)⟩⟩, .regular ⟨.polynomial 9,[513, 10, 524, 8, 37, 506, 30],⟨areaIndex (0,1,7),true,(9301/62500)⟩⟩,
   .regular ⟨.polynomial 10,[497, 6, 490, 102, 33, 506, 73],⟨areaIndex (3,8,9),true,(28199/200000)⟩⟩, .regular ⟨.polynomial 14,[525, 27, 521, 504, 437, 26, 436],⟨areaIndex (1,7,8),true,(67381/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 527, 516],⟨areaIndex (0,1,9),true,(10463/31250)⟩⟩, .regular ⟨.polynomial 53,[4, 528, 505],⟨areaIndex (0,2,9),true,(147819/500000)⟩⟩,
   .regular ⟨.polynomial 20,[521, 2, 496],⟨areaIndex (1,4,7),true,(160381/500000)⟩⟩, .regular ⟨.polynomial 27,[9],⟨areaIndex (0,3,4),false,(380059/500000)⟩⟩,
   .regular ⟨.polynomial 28,[13],⟨areaIndex (2,4,9),false,(683431/1000000)⟩⟩, .regular ⟨.polynomial 29,[12],⟨areaIndex (4,5,9),false,(639259/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(639259/1000000)⟩, ⟨areaIndex (2,4,9),false,(683431/1000000)⟩, ⟨areaIndex (0,3,4),false,(380059/500000)⟩,
   ⟨areaIndex (1,4,7),true,(160381/500000)⟩, ⟨areaIndex (0,2,9),true,(147819/500000)⟩, ⟨areaIndex (0,1,9),true,(10463/31250)⟩,
   ⟨areaIndex (1,7,8),true,(67381/500000)⟩, ⟨areaIndex (3,8,9),true,(28199/200000)⟩, ⟨areaIndex (0,1,7),true,(9301/62500)⟩,
   ⟨areaIndex (0,2,7),true,(54819/500000)⟩, ⟨areaIndex (0,2,5),true,(150673/1000000)⟩, ⟨areaIndex (4,8,9),true,(123831/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 33,[20],⟨areaIndex (3,4,5),false,(74517/250000)⟩⟩, .regular ⟨.polynomial 34,[16],⟨areaIndex (2,3,4),false,(683431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[496, 512, 535, 11, 541, 18, 9],⟨areaIndex (3,7,8),true,(26697/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[5, 510, 539, 542, 8, 529, 24],⟨areaIndex (1,8,9),true,(8431/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[2, 136, 519, 523, 85, 3],⟨areaIndex (4,5,7),false,(520149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 39, 505, 506, 22, 449, 535],⟨areaIndex (1,2,8),true,(11237/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[6, 504, 17, 507, 25, 16, 10],⟨areaIndex (0,2,8),true,(103509/500000)⟩⟩, .regular ⟨.polynomial 38,[0, 543, 521],⟨areaIndex (0,2,4),true,(196509/500000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 533, 522],⟨areaIndex (1,2,4),true,(11431/31250)⟩⟩, .regular ⟨.polynomial 44,[528, 520, 6],⟨areaIndex (2,3,8),true,(63897/200000)⟩⟩,
   .regular ⟨.polynomial 9,[532, 2, 543, 1, 15, 525, 11],⟨areaIndex (0,1,7),true,(74409/500000)⟩⟩, .regular ⟨.polynomial 17,[0, 544, 533],⟨areaIndex (0,1,9),true,(167409/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(167409/500000)⟩, ⟨areaIndex (0,1,7),true,(74409/500000)⟩, ⟨areaIndex (2,3,8),true,(63897/200000)⟩,
   ⟨areaIndex (1,2,4),true,(11431/31250)⟩, ⟨areaIndex (0,2,4),true,(196509/500000)⟩, ⟨areaIndex (0,2,8),true,(103509/500000)⟩,
   ⟨areaIndex (1,2,8),true,(11237/62500)⟩, ⟨areaIndex (4,5,7),false,(520149/1000000)⟩, ⟨areaIndex (1,8,9),true,(8431/25000)⟩,
   ⟨areaIndex (3,7,8),true,(26697/200000)⟩, ⟨areaIndex (2,3,4),false,(683431/1000000)⟩, ⟨areaIndex (3,4,5),false,(74517/250000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(167409/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(11431/31250)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(160381/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(699199/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(8431/25000)⟩,
   ⟨areaIndex (2,3,4),true,(85271/250000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(63897/200000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmmmStage0
