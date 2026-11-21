module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((132887/1000000),(164707/250000)), ((21449/200000),(201211/500000)), ((237983/500000),(881577/1000000)), ((607113/1000000),(907/1000)), ((21449/200000),(796239/1000000)), ((607113/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((166517/500000),(777891/1000000)), ((6261/50000),(531943/1000000)), ((264849/1000000),(907/1000)), ((416601/1000000),(88237/100000)), ((203329/250000),(1)), ((120103/1000000),(13927/25000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(9864814241/12500000000)⟩, ⟨areaIndex (2,4,5),false,(414883595403/500000000000)⟩, ⟨areaIndex (1,5,9),false,(4762495223/5000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178551/200000)⟩, ⟨areaIndex (1,3,9),false,(140501246247/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198005243/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178551/200000)⟩, ⟨areaIndex (1,2,9),false,(2696030441/6250000000)⟩, ⟨areaIndex (1,2,8),false,(17081183171/25000000000)⟩,
   ⟨areaIndex (1,2,4),false,(193583/250000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(54830757461/62500000000)⟩,
   ⟨areaIndex (0,3,5),false,(867113/1000000)⟩, ⟨areaIndex (0,2,9),false,(76299926429/125000000000)⟩, ⟨areaIndex (0,1,9),false,(32395801787/50000000000)⟩,
   ⟨areaIndex (0,1,3),false,(94837234073/125000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(607113/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(89650613079/250000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21449/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (9864814241/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (414883595403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (4762495223/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140501246247/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198005243/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (2696030441/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (17081183171/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (193583/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (54830757461/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (867113/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (76299926429/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (32395801787/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (94837234073/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (607113/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (89650613079/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 8 1 3 4 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 4 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 1 3 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 8 0 1 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,4,8,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,9) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,3,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,3,4) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,4,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (4,7,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 4 0 3 5 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 5 1 3 4 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 3 5 0 2 4 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,3,4,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,3,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,2,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 35, 16],⟨areaIndex (1,4,8),false,(104151/200000)⟩⟩, .regular ⟨.polynomial 1,[60, 49, 57, 51, 16],⟨areaIndex (0,5,9),true,(113997/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[61, 40, 58, 43, 4],⟨areaIndex (0,1,3),true,(12817/62500)⟩⟩, .regular ⟨.polynomial 3,[45, 39, 43, 40, 7],⟨areaIndex (1,4,7),true,(16101/125000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 31, 37, 34, 5],⟨areaIndex (2,3,7),true,(109053/1000000)⟩⟩, .regular ⟨.polynomial 5,[60, 25, 54, 38, 17],⟨areaIndex (2,3,8),true,(56447/500000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 22, 41, 35, 5],⟨areaIndex (2,8,9),true,(99651/1000000)⟩⟩, .regular ⟨.polynomial 7,[28, 64, 44, 56, 45, 53, 13],⟨areaIndex (0,8,9),true,(111047/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 48, 35, 50, 38, 49, 18],⟨areaIndex (4,5,7),true,(156131/1000000)⟩⟩, .regular ⟨.polynomial 9,[36, 48, 34, 50, 35, 49, 19],⟨areaIndex (5,7,8),true,(65603/500000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 38, 46, 44, 48, 40, 19],⟨areaIndex (3,7,9),true,(50263/500000)⟩⟩, .regular ⟨.polynomial 11,[71, 30, 48, 60, 67, 33, 22],⟨areaIndex (1,3,8),true,(57257/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(57257/500000)⟩, ⟨areaIndex (3,7,9),true,(50263/500000)⟩, ⟨areaIndex (5,7,8),true,(65603/500000)⟩,
   ⟨areaIndex (4,5,7),true,(156131/1000000)⟩, ⟨areaIndex (0,8,9),true,(111047/1000000)⟩, ⟨areaIndex (2,8,9),true,(99651/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(56447/500000)⟩, ⟨areaIndex (2,3,7),true,(109053/1000000)⟩, ⟨areaIndex (1,4,7),true,(16101/125000)⟩,
   ⟨areaIndex (0,1,3),true,(12817/62500)⟩, ⟨areaIndex (0,5,9),true,(113997/1000000)⟩, ⟨areaIndex (1,4,8),false,(104151/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 57, 62, 48, 71, 1, 27],⟨areaIndex (5,7,9),true,(6047/50000)⟩⟩, .regular ⟨.polynomial 13,[59, 5, 29],⟨areaIndex (0,4,9),true,(297047/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 54, 9],⟨areaIndex (1,2,3),true,(295053/1000000)⟩⟩, .regular ⟨.polynomial 15,[59, 11, 45],⟨areaIndex (1,2,4),true,(39351/125000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 52, 5],⟨areaIndex (1,3,9),true,(143263/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 46, 39],⟨areaIndex (2,3,4),true,(149447/500000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 45, 9],⟨areaIndex (2,4,5),true,(342131/1000000)⟩⟩, .regular ⟨.polynomial 19,[48, 12, 35],⟨areaIndex (2,4,9),true,(285651/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 45, 10],⟨areaIndex (2,5,8),true,(158603/500000)⟩⟩, .regular ⟨.polynomial 21,[48, 45, 8],⟨areaIndex (2,5,9),true,(15347/50000)⟩⟩,
   .regular ⟨.polynomial 22,[73],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 22,[20],⟨areaIndex (0,3,4),false,(49683/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(49683/62500)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(15347/50000)⟩,
   ⟨areaIndex (2,5,8),true,(158603/500000)⟩, ⟨areaIndex (2,4,9),true,(285651/1000000)⟩, ⟨areaIndex (2,4,5),true,(342131/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(149447/500000)⟩, ⟨areaIndex (1,3,9),true,(143263/500000)⟩, ⟨areaIndex (1,2,4),true,(39351/125000)⟩,
   ⟨areaIndex (1,2,3),true,(295053/1000000)⟩, ⟨areaIndex (0,4,9),true,(297047/1000000)⟩, ⟨areaIndex (5,7,9),true,(6047/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[5],⟨areaIndex (2,4,9),false,(657869/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (4,5,9),false,(34653/50000)⟩⟩,
   .regular ⟨.polynomial 25,[11],⟨areaIndex (1,2,5),true,(295053/1000000)⟩⟩, .regular ⟨.polynomial 26,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 26,[61],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 27,[11],⟨areaIndex (2,4,5),false,(350553/500000)⟩⟩,
   .regular ⟨.polynomial 27,[11],⟨areaIndex (2,3,4),false,(657869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[45, 67, 76, 89, 80, 19, 50],⟨areaIndex (3,7,8),true,(12011/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[8, 54, 78, 81, 90, 72, 28],⟨areaIndex (1,7,8),true,(97189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 55, 79, 82, 85, 65, 13],⟨areaIndex (2,8,9),true,(137299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 56, 80, 83, 79, 23, 51],⟨areaIndex (7,8,9),true,(2891/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[45, 30, 75, 79, 92, 88, 84],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(4717/40000)⟩, ⟨areaIndex (7,8,9),true,(2891/25000)⟩, ⟨areaIndex (2,8,9),true,(137299/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(97189/1000000)⟩, ⟨areaIndex (3,7,8),true,(12011/125000)⟩, ⟨areaIndex (2,3,4),false,(657869/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(350553/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(295053/1000000)⟩, ⟨areaIndex (4,5,9),false,(34653/50000)⟩, ⟨areaIndex (2,4,9),false,(657869/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[44, 61, 3, 80, 19, 68, 55],⟨areaIndex (3,7,9),true,(119341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[41, 0, 73, 77, 97, 88, 23],⟨areaIndex (0,4,7),true,(155109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[42, 1, 74, 78, 97, 88, 36],⟨areaIndex (0,5,7),true,(60201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 30, 66, 69, 21, 72],⟨areaIndex (2,3,7),true,(16463/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 31, 67, 70, 9, 11],⟨areaIndex (3,4,7),false,(52393/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 32, 68, 71, 13, 64],⟨areaIndex (3,5,7),false,(327021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[12, 33, 69, 72, 17, 16],⟨areaIndex (4,7,9),false,(593291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[18, 59, 9, 72, 52, 50],⟨areaIndex (1,2,8),false,(123277/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[19, 60, 10, 73, 28, 81],⟨areaIndex (1,4,8),true,(14261/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[45, 32, 69, 72, 106, 104, 101],⟨areaIndex (0,1,7),true,(57459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 64, 14, 68, 96, 93, 7],⟨areaIndex (0,5,8),true,(130879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 37, 15, 67, 80, 7],⟨areaIndex (2,3,8),true,(24137/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(24137/200000)⟩, ⟨areaIndex (0,5,8),true,(130879/1000000)⟩, ⟨areaIndex (0,1,7),true,(57459/500000)⟩,
   ⟨areaIndex (1,4,8),true,(14261/100000)⟩, ⟨areaIndex (1,2,8),false,(123277/200000)⟩, ⟨areaIndex (4,7,9),false,(593291/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(327021/500000)⟩, ⟨areaIndex (3,4,7),false,(52393/100000)⟩, ⟨areaIndex (2,3,7),true,(16463/125000)⟩,
   ⟨areaIndex (0,5,7),true,(60201/500000)⟩, ⟨areaIndex (0,4,7),true,(155109/1000000)⟩, ⟨areaIndex (3,7,9),true,(119341/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[5, 13, 64, 66, 108, 2, 104],⟨areaIndex (0,1,8),true,(13537/100000)⟩⟩, .regular ⟨.polynomial 28,[16, 67],⟨areaIndex (1,4,9),true,(697039/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[75, 18],⟨areaIndex (2,3,5),true,(347969/500000)⟩⟩, .regular ⟨.polynomial 30,[5, 96, 87],⟨areaIndex (0,1,9),true,(150459/500000)⟩⟩,
   .regular ⟨.polynomial 31,[106, 14, 82],⟨areaIndex (0,2,4),true,(341109/1000000)⟩⟩, .regular ⟨.polynomial 32,[107, 17, 78],⟨areaIndex (0,2,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 33,[103, 7, 74],⟨areaIndex (0,3,5),true,(316879/1000000)⟩⟩, .regular ⟨.polynomial 34,[43, 10, 77],⟨areaIndex (1,3,4),true,(87531/250000)⟩⟩,
   .regular ⟨.polynomial 35,[96, 92, 19],⟨areaIndex (1,3,9),true,(305341/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 86, 79],⟨areaIndex (2,3,4),true,(61337/200000)⟩⟩,
   .regular ⟨.polynomial 37,[87, 24, 74],⟨areaIndex (2,4,9),true,(323299/1000000)⟩⟩, .regular ⟨.polynomial 38,[81, 27, 77],⟨areaIndex (3,4,7),true,(35261/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(35261/125000)⟩, ⟨areaIndex (2,4,9),true,(323299/1000000)⟩, ⟨areaIndex (2,3,4),true,(61337/200000)⟩,
   ⟨areaIndex (1,3,9),true,(305341/1000000)⟩, ⟨areaIndex (1,3,4),true,(87531/250000)⟩, ⟨areaIndex (0,3,5),true,(316879/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(12157/40000)⟩, ⟨areaIndex (0,2,4),true,(341109/1000000)⟩, ⟨areaIndex (0,1,9),true,(150459/500000)⟩,
   ⟨areaIndex (2,3,5),true,(347969/500000)⟩, ⟨areaIndex (1,4,9),true,(697039/1000000)⟩, ⟨areaIndex (0,1,8),true,(13537/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[78, 76, 25],⟨areaIndex (4,7,9),true,(7541/25000)⟩⟩, .regular ⟨.polynomial 2,[120, 4, 9, 102, 63],⟨areaIndex (0,1,3),true,(110807/500000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 89, 11, 92, 32],⟨areaIndex (2,3,7),true,(26599/200000)⟩⟩, .regular ⟨.polynomial 40,[12, 31, 0, 83, 21],⟨areaIndex (2,3,8),true,(60577/500000)⟩⟩,
   .regular ⟨.polynomial 41,[123, 13, 9, 37, 69],⟨areaIndex (0,2,5),true,(39953/250000)⟩⟩, .regular ⟨.polynomial 8,[46, 105, 92, 9, 95, 106, 75],⟨areaIndex (4,5,7),true,(87061/500000)⟩⟩,
   .regular ⟨.polynomial 9,[93, 54, 91, 107, 45, 106, 76],⟨areaIndex (5,7,8),true,(139209/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 96, 87, 14, 116, 48, 36],⟨areaIndex (0,5,8),true,(70691/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 95, 8, 41, 108, 49, 40],⟨areaIndex (1,4,7),true,(81373/500000)⟩⟩, .regular ⟨.polynomial 44,[16, 89, 98, 14, 15, 92, 41],⟨areaIndex (0,4,8),true,(9863/100000)⟩⟩,
   .regular ⟨.polynomial 11,[130, 89, 20, 119, 18, 92, 81],⟨areaIndex (1,3,8),true,(2929/25000)⟩⟩, .regular ⟨.polynomial 12,[112, 116, 16, 107, 130, 34, 48],⟨areaIndex (5,7,9),true,(8411/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(8411/62500)⟩, ⟨areaIndex (1,3,8),true,(2929/25000)⟩, ⟨areaIndex (0,4,8),true,(9863/100000)⟩,
   ⟨areaIndex (1,4,7),true,(81373/500000)⟩, ⟨areaIndex (0,5,8),true,(70691/500000)⟩, ⟨areaIndex (5,7,8),true,(139209/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(87061/500000)⟩, ⟨areaIndex (0,2,5),true,(39953/250000)⟩, ⟨areaIndex (2,3,8),true,(60577/500000)⟩,
   ⟨areaIndex (2,3,7),true,(26599/200000)⟩, ⟨areaIndex (0,1,3),true,(110807/500000)⟩, ⟨areaIndex (4,7,9),true,(7541/25000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[121, 2, 94],⟨areaIndex (0,3,4),true,(28463/100000)⟩⟩, .regular ⟨.polynomial 46,[122, 5, 93],⟨areaIndex (0,3,5),true,(163691/500000)⟩⟩,
   .regular ⟨.polynomial 14,[118, 114, 11],⟨areaIndex (1,2,3),true,(63799/200000)⟩⟩, .regular ⟨.polynomial 15,[119, 6, 105],⟨areaIndex (1,2,4),true,(174373/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 105, 98],⟨areaIndex (2,3,4),true,(153577/500000)⟩⟩, .regular ⟨.polynomial 18,[107, 104, 11],⟨areaIndex (2,4,5),true,(180061/500000)⟩⟩,
   .regular ⟨.polynomial 20,[105, 103, 11],⟨areaIndex (2,5,8),true,(325209/1000000)⟩⟩, .regular ⟨.polynomial 21,[106, 103, 7],⟨areaIndex (2,5,9),true,(5009/15625)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,1,3),false,(71537/100000)⟩⟩, .regular ⟨.polynomial 22,[19],⟨areaIndex (0,3,4),false,(389193/500000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,9),false,(319939/500000)⟩⟩, .regular ⟨.polynomial 23,[24],⟨areaIndex (2,4,5),false,(676701/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(676701/1000000)⟩, ⟨areaIndex (2,4,9),false,(319939/500000)⟩, ⟨areaIndex (0,3,4),false,(389193/500000)⟩,
   ⟨areaIndex (0,1,3),false,(71537/100000)⟩, ⟨areaIndex (2,5,9),true,(5009/15625)⟩, ⟨areaIndex (2,5,8),true,(325209/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(180061/500000)⟩, ⟨areaIndex (2,3,4),true,(153577/500000)⟩, ⟨areaIndex (1,2,4),true,(174373/500000)⟩,
   ⟨areaIndex (1,2,3),true,(63799/200000)⟩, ⟨areaIndex (0,3,5),true,(163691/500000)⟩, ⟨areaIndex (0,3,4),true,(28463/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[4],⟨areaIndex (4,5,9),false,(10616/15625)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(63799/200000)⟩⟩,
   .regular ⟨.polynomial 26,[35],⟨areaIndex (3,4,5),false,(152031/500000)⟩⟩, .regular ⟨.polynomial 27,[9],⟨areaIndex (2,3,4),false,(319939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[101, 112, 133, 142, 137, 24, 107],⟨areaIndex (3,7,8),true,(97289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 111, 19, 138, 43, 129, 20],⟨areaIndex (1,7,8),true,(103951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[8, 112, 20, 139, 142, 122, 31],⟨areaIndex (2,8,9),true,(71369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 113, 21, 140, 136, 54, 30],⟨areaIndex (7,8,9),true,(24253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[102, 29, 132, 136, 152, 39, 19],⟨areaIndex (0,4,7),true,(81177/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[103, 30, 133, 137, 152, 28, 19],⟨areaIndex (0,5,7),true,(133361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[104, 31, 134, 138, 45, 40, 143],⟨areaIndex (0,7,8),true,(16173/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[51, 120, 5, 139, 38, 127, 114],⟨areaIndex (3,7,9),true,(125037/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(125037/1000000)⟩, ⟨areaIndex (0,7,8),true,(16173/125000)⟩, ⟨areaIndex (0,5,7),true,(133361/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(81177/500000)⟩, ⟨areaIndex (7,8,9),true,(24253/200000)⟩, ⟨areaIndex (2,8,9),true,(71369/500000)⟩,
   ⟨areaIndex (1,7,8),true,(103951/1000000)⟩, ⟨areaIndex (3,7,8),true,(97289/1000000)⟩, ⟨areaIndex (2,3,4),false,(319939/500000)⟩,
   ⟨areaIndex (3,4,5),false,(152031/500000)⟩, ⟨areaIndex (1,2,5),true,(63799/200000)⟩, ⟨areaIndex (4,5,9),false,(10616/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 30, 123, 126, 19, 45],⟨areaIndex (2,3,7),true,(2154/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 31, 124, 127, 9, 10],⟨areaIndex (3,4,7),false,(505787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 32, 125, 128, 70, 121],⟨areaIndex (3,5,7),false,(644919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[15, 33, 126, 129, 16, 14],⟨areaIndex (4,7,9),false,(4607/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[17, 116, 9, 129, 109, 107],⟨areaIndex (1,2,8),false,(76493/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[18, 117, 10, 130, 25, 51],⟨areaIndex (1,4,8),true,(75997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[102, 30, 126, 129, 163, 161, 50],⟨areaIndex (0,1,7),true,(117501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 121, 14, 125, 29, 150, 9],⟨areaIndex (0,5,8),true,(143517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 37, 15, 124, 53, 7],⟨areaIndex (2,3,8),true,(1951/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[5, 13, 121, 123, 165, 2, 53],⟨areaIndex (0,1,8),true,(70089/500000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 124],⟨areaIndex (1,4,9),true,(703801/1000000)⟩⟩, .regular ⟨.polynomial 29,[132, 18],⟨areaIndex (2,3,5),true,(697139/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(697139/1000000)⟩, ⟨areaIndex (1,4,9),true,(703801/1000000)⟩, ⟨areaIndex (0,1,8),true,(70089/500000)⟩,
   ⟨areaIndex (2,3,8),true,(1951/15625)⟩, ⟨areaIndex (0,5,8),true,(143517/1000000)⟩, ⟨areaIndex (0,1,7),true,(117501/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(75997/500000)⟩, ⟨areaIndex (1,2,8),false,(76493/125000)⟩, ⟨areaIndex (4,7,9),false,(4607/8000)⟩,
   ⟨areaIndex (3,5,7),false,(644919/1000000)⟩, ⟨areaIndex (3,4,7),false,(505787/1000000)⟩, ⟨areaIndex (2,3,7),true,(2154/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[5, 153, 144],⟨areaIndex (0,1,9),true,(303501/1000000)⟩⟩, .regular ⟨.polynomial 31,[163, 16, 139],⟨areaIndex (0,2,4),true,(174177/500000)⟩⟩,
   .regular ⟨.polynomial 32,[164, 15, 135],⟨areaIndex (0,2,8),true,(39423/125000)⟩⟩, .regular ⟨.polynomial 33,[160, 7, 131],⟨areaIndex (0,3,5),true,(329517/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[41, 10, 134],⟨areaIndex (1,3,4),true,(181077/500000)⟩⟩, .regular ⟨.polynomial 35,[153, 149, 17],⟨areaIndex (1,3,9),true,(311037/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 143, 136],⟨areaIndex (2,3,4),true,(19429/62500)⟩⟩, .regular ⟨.polynomial 37,[144, 24, 131],⟨areaIndex (2,4,9),true,(164369/500000)⟩⟩,
   .regular ⟨.polynomial 38,[138, 27, 134],⟨areaIndex (3,4,7),true,(283289/1000000)⟩⟩, .regular ⟨.polynomial 39,[135, 133, 25],⟨areaIndex (4,7,9),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 2,[177, 4, 9, 159, 120],⟨areaIndex (0,1,3),true,(223817/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 146, 11, 149, 35],⟨areaIndex (2,3,7),true,(138531/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(138531/1000000)⟩, ⟨areaIndex (0,1,3),true,(223817/1000000)⟩, ⟨areaIndex (4,7,9),true,(61453/200000)⟩,
   ⟨areaIndex (3,4,7),true,(283289/1000000)⟩, ⟨areaIndex (2,4,9),true,(164369/500000)⟩, ⟨areaIndex (2,3,4),true,(19429/62500)⟩,
   ⟨areaIndex (1,3,9),true,(311037/1000000)⟩, ⟨areaIndex (1,3,4),true,(181077/500000)⟩, ⟨areaIndex (0,3,5),true,(329517/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(39423/125000)⟩, ⟨areaIndex (0,2,4),true,(174177/500000)⟩, ⟨areaIndex (0,1,9),true,(303501/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[12, 31, 0, 140, 21],⟨areaIndex (2,3,8),true,(125143/1000000)⟩⟩, .regular ⟨.polynomial 8,[43, 161, 148, 8, 151, 162, 131],⟨areaIndex (4,5,7),true,(35629/200000)⟩⟩,
   .regular ⟨.polynomial 9,[149, 51, 147, 163, 43, 162, 132],⟨areaIndex (5,7,8),true,(35159/250000)⟩⟩, .regular ⟨.polynomial 42,[11, 152, 143, 13, 172, 45, 35],⟨areaIndex (0,5,8),true,(75431/500000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 151, 7, 38, 164, 46, 96],⟨areaIndex (1,4,7),true,(43423/250000)⟩⟩, .regular ⟨.polynomial 44,[15, 145, 154, 13, 14, 148, 97],⟨areaIndex (0,4,8),true,(25461/250000)⟩⟩,
   .regular ⟨.polynomial 11,[186, 145, 19, 175, 17, 148, 137],⟨areaIndex (1,3,8),true,(2363/20000)⟩⟩, .regular ⟨.polynomial 12,[168, 172, 15, 163, 186, 31, 46],⟨areaIndex (5,7,9),true,(138019/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[177, 2, 150],⟨areaIndex (0,3,4),true,(71961/250000)⟩⟩, .regular ⟨.polynomial 46,[178, 5, 149],⟨areaIndex (0,3,5),true,(168431/500000)⟩⟩,
   .regular ⟨.polynomial 14,[174, 170, 10],⟨areaIndex (1,2,3),true,(324531/1000000)⟩⟩, .regular ⟨.polynomial 15,[175, 6, 161],⟨areaIndex (1,2,4),true,(89923/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(89923/250000)⟩, ⟨areaIndex (1,2,3),true,(324531/1000000)⟩, ⟨areaIndex (0,3,5),true,(168431/500000)⟩,
   ⟨areaIndex (0,3,4),true,(71961/250000)⟩, ⟨areaIndex (5,7,9),true,(138019/1000000)⟩, ⟨areaIndex (1,3,8),true,(2363/20000)⟩,
   ⟨areaIndex (0,4,8),true,(25461/250000)⟩, ⟨areaIndex (1,4,7),true,(43423/250000)⟩, ⟨areaIndex (0,5,8),true,(75431/500000)⟩,
   ⟨areaIndex (5,7,8),true,(35159/250000)⟩, ⟨areaIndex (4,5,7),true,(35629/200000)⟩, ⟨areaIndex (2,3,8),true,(125143/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 17,[11, 161, 154],⟨areaIndex (2,3,4),true,(311143/1000000)⟩⟩, .regular ⟨.polynomial 18,[163, 160, 11],⟨areaIndex (2,4,5),true,(72829/200000)⟩⟩,
   .regular ⟨.polynomial 20,[161, 159, 11],⟨areaIndex (2,5,8),true,(81659/250000)⟩⟩, .regular ⟨.polynomial 21,[162, 159, 7],⟨areaIndex (2,5,9),true,(324019/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,1,3),false,(178039/250000)⟩⟩, .regular ⟨.polynomial 22,[18],⟨areaIndex (0,3,4),false,(776183/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,9),false,(127171/200000)⟩⟩, .regular ⟨.polynomial 23,[23],⟨areaIndex (2,4,5),false,(335631/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (4,5,9),false,(675981/1000000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(324531/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,4),false,(127171/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[156, 167, 188, 197, 192, 22, 162],⟨areaIndex (3,7,8),true,(97897/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(97897/1000000)⟩, ⟨areaIndex (2,3,4),false,(127171/200000)⟩, ⟨areaIndex (1,2,5),true,(324531/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(675981/1000000)⟩, ⟨areaIndex (2,4,5),false,(335631/500000)⟩, ⟨areaIndex (2,4,9),false,(127171/200000)⟩,
   ⟨areaIndex (0,3,4),false,(776183/1000000)⟩, ⟨areaIndex (0,1,3),false,(178039/250000)⟩, ⟨areaIndex (2,5,9),true,(324019/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(81659/250000)⟩, ⟨areaIndex (2,4,5),true,(72829/200000)⟩, ⟨areaIndex (2,3,4),true,(311143/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[6, 166, 18, 193, 41, 184, 19],⟨areaIndex (1,7,8),true,(105603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[7, 167, 19, 194, 197, 177, 29],⟨areaIndex (2,8,9),true,(143531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 168, 20, 195, 191, 50, 28],⟨areaIndex (7,8,9),true,(30719/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[157, 27, 187, 191, 207, 37, 18],⟨areaIndex (0,4,7),true,(40939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[158, 28, 188, 192, 42, 37, 197],⟨areaIndex (0,7,8),true,(66109/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[48, 174, 4, 193, 35, 181, 168],⟨areaIndex (3,7,9),true,(15767/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[10, 28, 177, 180, 18, 8],⟨areaIndex (1,2,7),true,(18959/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 29, 178, 181, 18, 43],⟨areaIndex (2,3,7),true,(34923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 30, 179, 182, 124, 175],⟨areaIndex (3,5,7),false,(128559/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[13, 31, 180, 183, 14, 12],⟨areaIndex (4,7,9),false,(571679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[15, 170, 8, 183, 163, 161],⟨areaIndex (1,2,8),false,(610917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[16, 171, 9, 184, 23, 48],⟨areaIndex (1,4,8),true,(77773/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(77773/500000)⟩, ⟨areaIndex (1,2,8),false,(610917/1000000)⟩, ⟨areaIndex (4,7,9),false,(571679/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(128559/200000)⟩, ⟨areaIndex (2,3,7),true,(34923/250000)⟩, ⟨areaIndex (1,2,7),true,(18959/200000)⟩,
   ⟨areaIndex (3,7,9),true,(15767/125000)⟩, ⟨areaIndex (0,7,8),true,(66109/500000)⟩, ⟨areaIndex (0,4,7),true,(40939/250000)⟩,
   ⟨areaIndex (7,8,9),true,(30719/250000)⟩, ⟨areaIndex (2,8,9),true,(143531/1000000)⟩, ⟨areaIndex (1,7,8),true,(105603/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[156, 28, 180, 183, 217, 215, 47],⟨areaIndex (0,1,7),true,(58903/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 34, 13, 177, 49, 5],⟨areaIndex (2,3,8),true,(7899/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[4, 11, 174, 176, 218, 1, 49],⟨areaIndex (0,1,8),true,(140889/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 177],⟨areaIndex (1,4,9),true,(705453/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[185, 16],⟨areaIndex (2,3,5),true,(697747/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 206, 197],⟨areaIndex (0,1,9),true,(151903/500000)⟩⟩,
   .regular ⟨.polynomial 31,[216, 14, 192],⟨areaIndex (0,2,4),true,(87439/250000)⟩⟩, .regular ⟨.polynomial 32,[217, 14, 188],⟨areaIndex (0,2,8),true,(159109/500000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 39, 194],⟨areaIndex (1,2,4),true,(361487/1000000)⟩⟩, .regular ⟨.polynomial 34,[38, 9, 187],⟨areaIndex (1,3,4),true,(45837/125000)⟩⟩,
   .regular ⟨.polynomial 35,[206, 202, 16],⟨areaIndex (1,3,9),true,(39017/125000)⟩⟩, .regular ⟨.polynomial 36,[9, 196, 189],⟨areaIndex (2,3,4),true,(4881/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(4881/15625)⟩, ⟨areaIndex (1,3,9),true,(39017/125000)⟩, ⟨areaIndex (1,3,4),true,(45837/125000)⟩,
   ⟨areaIndex (1,2,4),true,(361487/1000000)⟩, ⟨areaIndex (0,2,8),true,(159109/500000)⟩, ⟨areaIndex (0,2,4),true,(87439/250000)⟩,
   ⟨areaIndex (0,1,9),true,(151903/500000)⟩, ⟨areaIndex (2,3,5),true,(697747/1000000)⟩, ⟨areaIndex (1,4,9),true,(705453/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(140889/1000000)⟩, ⟨areaIndex (2,3,8),true,(7899/62500)⟩, ⟨areaIndex (0,1,7),true,(58903/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[197, 22, 184],⟨areaIndex (2,4,9),true,(329531/1000000)⟩⟩, .regular ⟨.polynomial 38,[191, 25, 187],⟨areaIndex (3,4,7),true,(283897/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[188, 186, 23],⟨areaIndex (4,7,9),true,(77219/250000)⟩⟩, .regular ⟨.polynomial 2,[230, 4, 9, 212, 173],⟨areaIndex (0,1,3),true,(224119/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 199, 30, 202, 32],⟨areaIndex (1,2,7),true,(23761/250000)⟩⟩, .regular ⟨.polynomial 4,[5, 200, 12, 203, 33],⟨areaIndex (2,3,7),true,(34987/250000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 30, 0, 194, 21],⟨areaIndex (2,3,8),true,(126513/1000000)⟩⟩, .regular ⟨.polynomial 8,[41, 215, 202, 9, 205, 216, 185],⟨areaIndex (4,5,7),true,(179293/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[203, 49, 201, 217, 41, 216, 186],⟨areaIndex (5,7,8),true,(881/6250)⟩⟩, .regular ⟨.polynomial 42,[47, 206, 197, 14, 226, 43, 34],⟨areaIndex (0,5,8),true,(38421/250000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 205, 8, 36, 218, 44, 150],⟨areaIndex (1,4,7),true,(176517/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 199, 208, 49, 15, 202, 151],⟨areaIndex (0,4,8),true,(103031/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(103031/1000000)⟩, ⟨areaIndex (1,4,7),true,(176517/1000000)⟩, ⟨areaIndex (0,5,8),true,(38421/250000)⟩,
   ⟨areaIndex (5,7,8),true,(881/6250)⟩, ⟨areaIndex (4,5,7),true,(179293/1000000)⟩, ⟨areaIndex (2,3,8),true,(126513/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(34987/250000)⟩, ⟨areaIndex (1,2,7),true,(23761/250000)⟩, ⟨areaIndex (0,1,3),true,(224119/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(77219/250000)⟩, ⟨areaIndex (3,4,7),true,(283897/1000000)⟩, ⟨areaIndex (2,4,9),true,(329531/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[240, 199, 20, 229, 18, 202, 191],⟨areaIndex (1,3,8),true,(59179/500000)⟩⟩, .regular ⟨.polynomial 12,[222, 226, 51, 217, 240, 31, 44],⟨areaIndex (5,7,9),true,(27949/200000)⟩⟩,
   .regular ⟨.polynomial 45,[231, 2, 204],⟨areaIndex (0,3,4),true,(289031/1000000)⟩⟩, .regular ⟨.polynomial 46,[232, 5, 203],⟨areaIndex (0,3,5),true,(84921/250000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 224, 10],⟨areaIndex (1,2,3),true,(40999/125000)⟩⟩, .regular ⟨.polynomial 15,[12, 6, 215],⟨areaIndex (1,2,4),true,(364561/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 215, 208],⟨areaIndex (2,3,4),true,(312513/1000000)⟩⟩, .regular ⟨.polynomial 18,[217, 214, 11],⟨areaIndex (2,4,5),true,(365293/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[215, 213, 11],⟨areaIndex (2,5,8),true,(4087/12500)⟩⟩, .regular ⟨.polynomial 21,[216, 213, 7],⟨areaIndex (2,5,9),true,(65149/200000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,1,3),false,(710969/1000000)⟩⟩, .regular ⟨.polynomial 22,[19],⟨areaIndex (0,3,4),false,(775881/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(775881/1000000)⟩, ⟨areaIndex (0,1,3),false,(710969/1000000)⟩, ⟨areaIndex (2,5,9),true,(65149/200000)⟩,
   ⟨areaIndex (2,5,8),true,(4087/12500)⟩, ⟨areaIndex (2,4,5),true,(365293/1000000)⟩, ⟨areaIndex (2,3,4),true,(312513/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(364561/1000000)⟩, ⟨areaIndex (1,2,3),true,(40999/125000)⟩, ⟨areaIndex (0,3,5),true,(84921/250000)⟩,
   ⟨areaIndex (0,3,4),true,(289031/1000000)⟩, ⟨areaIndex (5,7,9),true,(27949/200000)⟩, ⟨areaIndex (1,3,8),true,(59179/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,9),false,(634707/1000000)⟩⟩, .regular ⟨.polynomial 23,[24],⟨areaIndex (2,4,5),false,(670469/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (4,5,9),false,(134851/200000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(40999/125000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,4),false,(634707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[210, 221, 242, 251, 246, 22, 216],⟨areaIndex (3,7,8),true,(49053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[6, 220, 18, 247, 41, 238, 19],⟨areaIndex (1,7,8),true,(1656/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[7, 221, 19, 248, 251, 231, 30],⟨areaIndex (2,8,9),true,(71823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 222, 20, 249, 245, 50, 29],⟨areaIndex (7,8,9),true,(4931/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[211, 27, 241, 28, 261, 38, 18],⟨areaIndex (0,4,7),true,(82319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[212, 28, 242, 29, 43, 38, 251],⟨areaIndex (0,7,8),true,(132837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[48, 228, 4, 30, 36, 235, 222],⟨areaIndex (3,7,9),true,(126359/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(126359/1000000)⟩, ⟨areaIndex (0,7,8),true,(132837/1000000)⟩, ⟨areaIndex (0,4,7),true,(82319/500000)⟩,
   ⟨areaIndex (7,8,9),true,(4931/40000)⟩, ⟨areaIndex (2,8,9),true,(71823/500000)⟩, ⟨areaIndex (1,7,8),true,(1656/15625)⟩,
   ⟨areaIndex (3,7,8),true,(49053/500000)⟩, ⟨areaIndex (2,3,4),false,(634707/1000000)⟩, ⟨areaIndex (1,2,5),true,(40999/125000)⟩,
   ⟨areaIndex (4,5,9),false,(134851/200000)⟩, ⟨areaIndex (2,4,5),false,(670469/1000000)⟩, ⟨areaIndex (2,4,9),false,(634707/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[10, 28, 231, 234, 18, 8],⟨areaIndex (1,2,7),true,(96063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 29, 232, 235, 18, 44],⟨areaIndex (2,3,7),true,(35033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 30, 233, 236, 178, 229],⟨areaIndex (3,5,7),false,(642483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[13, 31, 234, 237, 14, 12],⟨areaIndex (4,7,9),false,(114031/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[15, 224, 8, 237, 217, 215],⟨areaIndex (1,2,8),false,(610621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[16, 225, 9, 238, 23, 49],⟨areaIndex (1,4,8),true,(156783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[210, 28, 234, 237, 271, 269, 48],⟨areaIndex (0,1,7),true,(58921/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 34, 13, 231, 50, 5],⟨areaIndex (2,3,8),true,(31707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[4, 11, 228, 230, 272, 1, 50],⟨areaIndex (0,1,8),true,(28207/200000)⟩⟩, .regular ⟨.polynomial 28,[14, 231],⟨areaIndex (1,4,9),true,(352917/500000)⟩⟩,
   .regular ⟨.polynomial 29,[239, 16],⟨areaIndex (2,3,5),true,(174489/250000)⟩⟩, .regular ⟨.polynomial 30,[4, 260, 251],⟨areaIndex (0,1,9),true,(151921/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(151921/500000)⟩, ⟨areaIndex (2,3,5),true,(174489/250000)⟩, ⟨areaIndex (1,4,9),true,(352917/500000)⟩,
   ⟨areaIndex (0,1,8),true,(28207/200000)⟩, ⟨areaIndex (2,3,8),true,(31707/250000)⟩, ⟨areaIndex (0,1,7),true,(58921/500000)⟩,
   ⟨areaIndex (1,4,8),true,(156783/1000000)⟩, ⟨areaIndex (1,2,8),false,(610621/1000000)⟩, ⟨areaIndex (4,7,9),false,(114031/200000)⟩,
   ⟨areaIndex (3,5,7),false,(642483/1000000)⟩, ⟨areaIndex (2,3,7),true,(35033/250000)⟩, ⟨areaIndex (1,2,7),true,(96063/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[270, 14, 246],⟨areaIndex (0,2,4),true,(175319/500000)⟩⟩, .regular ⟨.polynomial 32,[271, 14, 242],⟨areaIndex (0,2,8),true,(318837/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 39, 248],⟨areaIndex (1,2,4),true,(18279/50000)⟩⟩, .regular ⟨.polynomial 34,[38, 9, 241],⟨areaIndex (1,3,4),true,(368141/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[260, 256, 16],⟨areaIndex (1,3,9),true,(312359/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 250, 243],⟨areaIndex (2,3,4),true,(78207/250000)⟩⟩,
   .regular ⟨.polynomial 37,[251, 22, 238],⟨areaIndex (2,4,9),true,(164823/500000)⟩⟩, .regular ⟨.polynomial 38,[245, 25, 241],⟨areaIndex (3,4,7),true,(142053/500000)⟩⟩,
   .regular ⟨.polynomial 39,[242, 240, 23],⟨areaIndex (4,7,9),true,(12371/40000)⟩⟩, .regular ⟨.polynomial 2,[284, 4, 9, 266, 227],⟨areaIndex (0,1,3),true,(224163/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 253, 30, 256, 32],⟨areaIndex (1,2,7),true,(24051/250000)⟩⟩, .regular ⟨.polynomial 4,[5, 254, 12, 257, 33],⟨areaIndex (2,3,7),true,(35051/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(35051/250000)⟩, ⟨areaIndex (1,2,7),true,(24051/250000)⟩, ⟨areaIndex (0,1,3),true,(224163/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(12371/40000)⟩, ⟨areaIndex (3,4,7),true,(142053/500000)⟩, ⟨areaIndex (2,4,9),true,(164823/500000)⟩,
   ⟨areaIndex (2,3,4),true,(78207/250000)⟩, ⟨areaIndex (1,3,9),true,(312359/1000000)⟩, ⟨areaIndex (1,3,4),true,(368141/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(18279/50000)⟩, ⟨areaIndex (0,2,8),true,(318837/1000000)⟩, ⟨areaIndex (0,2,4),true,(175319/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 40,[13, 30, 0, 248, 21],⟨areaIndex (2,3,8),true,(126871/1000000)⟩⟩, .regular ⟨.polynomial 8,[41, 269, 256, 9, 259, 270, 239],⟨areaIndex (4,5,7),true,(179641/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[257, 49, 255, 271, 41, 270, 240],⟨areaIndex (5,7,8),true,(141031/1000000)⟩⟩, .regular ⟨.polynomial 42,[47, 260, 251, 14, 280, 43, 34],⟨areaIndex (0,5,8),true,(154673/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 259, 8, 36, 272, 44, 204],⟨areaIndex (1,4,7),true,(88971/500000)⟩⟩, .regular ⟨.polynomial 44,[16, 253, 262, 49, 15, 256, 205],⟨areaIndex (0,4,8),true,(51737/500000)⟩⟩,
   .regular ⟨.polynomial 11,[294, 253, 20, 283, 18, 256, 245],⟨areaIndex (1,3,8),true,(59201/500000)⟩⟩, .regular ⟨.polynomial 12,[276, 280, 51, 271, 294, 31, 44],⟨areaIndex (5,7,9),true,(17547/125000)⟩⟩,
   .regular ⟨.polynomial 45,[285, 2, 258],⟨areaIndex (0,3,4),true,(144737/500000)⟩⟩, .regular ⟨.polynomial 46,[286, 5, 257],⟨areaIndex (0,3,5),true,(340673/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 278, 10],⟨areaIndex (1,2,3),true,(5147/15625)⟩⟩, .regular ⟨.polynomial 15,[12, 6, 269],⟨areaIndex (1,2,4),true,(183573/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(183573/500000)⟩, ⟨areaIndex (1,2,3),true,(5147/15625)⟩, ⟨areaIndex (0,3,5),true,(340673/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(144737/500000)⟩, ⟨areaIndex (5,7,9),true,(17547/125000)⟩, ⟨areaIndex (1,3,8),true,(59201/500000)⟩,
   ⟨areaIndex (0,4,8),true,(51737/500000)⟩, ⟨areaIndex (1,4,7),true,(88971/500000)⟩, ⟨areaIndex (0,5,8),true,(154673/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(141031/1000000)⟩, ⟨areaIndex (4,5,7),true,(179641/1000000)⟩, ⟨areaIndex (2,3,8),true,(126871/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 17,[11, 269, 262],⟨areaIndex (2,3,4),true,(312871/1000000)⟩⟩, .regular ⟨.polynomial 18,[271, 268, 11],⟨areaIndex (2,4,5),true,(365641/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[269, 267, 11],⟨areaIndex (2,5,8),true,(327031/1000000)⟩⟩, .regular ⟨.polynomial 21,[270, 267, 7],⟨areaIndex (2,5,9),true,(40797/125000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,1,3),false,(355263/500000)⟩⟩, .regular ⟨.polynomial 22,[19],⟨areaIndex (0,3,4),false,(775837/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,9),false,(634359/1000000)⟩⟩, .regular ⟨.polynomial 23,[24],⟨areaIndex (2,4,5),false,(335177/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (4,5,9),false,(84203/125000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(5147/15625)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,4),false,(634359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[264, 275, 296, 305, 300, 22, 270],⟨areaIndex (3,7,8),true,(1227/12500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(1227/12500)⟩, ⟨areaIndex (2,3,4),false,(634359/1000000)⟩, ⟨areaIndex (1,2,5),true,(5147/15625)⟩,
   ⟨areaIndex (4,5,9),false,(84203/125000)⟩, ⟨areaIndex (2,4,5),false,(335177/500000)⟩, ⟨areaIndex (2,4,9),false,(634359/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(775837/1000000)⟩, ⟨areaIndex (0,1,3),false,(355263/500000)⟩, ⟨areaIndex (2,5,9),true,(40797/125000)⟩,
   ⟨areaIndex (2,5,8),true,(327031/1000000)⟩, ⟨areaIndex (2,4,5),true,(365641/1000000)⟩, ⟨areaIndex (2,3,4),true,(312871/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[6, 274, 18, 301, 41, 292, 19],⟨areaIndex (1,7,8),true,(106159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[7, 275, 19, 302, 305, 285, 30],⟨areaIndex (2,8,9),true,(71831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 276, 20, 303, 299, 50, 29],⟨areaIndex (7,8,9),true,(61687/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[265, 27, 295, 28, 315, 38, 18],⟨areaIndex (0,4,7),true,(82561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[266, 28, 296, 29, 43, 38, 305],⟨areaIndex (0,7,8),true,(132967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[48, 282, 4, 30, 36, 289, 276],⟨areaIndex (3,7,9),true,(126409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[10, 28, 285, 288, 18, 8],⟨areaIndex (1,2,7),true,(48317/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 29, 286, 289, 18, 44],⟨areaIndex (2,3,7),true,(70117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 30, 287, 290, 232, 283],⟨areaIndex (3,5,7),false,(642437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[13, 31, 288, 291, 14, 12],⟨areaIndex (4,7,9),false,(569649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[15, 278, 8, 291, 271, 269],⟨areaIndex (1,2,8),false,(610531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[16, 279, 9, 292, 23, 49],⟨areaIndex (1,4,8),true,(157303/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(157303/1000000)⟩, ⟨areaIndex (1,2,8),false,(610531/1000000)⟩, ⟨areaIndex (4,7,9),false,(569649/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(642437/1000000)⟩, ⟨areaIndex (2,3,7),true,(70117/500000)⟩, ⟨areaIndex (1,2,7),true,(48317/500000)⟩,
   ⟨areaIndex (3,7,9),true,(126409/1000000)⟩, ⟨areaIndex (0,7,8),true,(132967/1000000)⟩, ⟨areaIndex (0,4,7),true,(82561/500000)⟩,
   ⟨areaIndex (7,8,9),true,(61687/500000)⟩, ⟨areaIndex (2,8,9),true,(71831/500000)⟩, ⟨areaIndex (1,7,8),true,(106159/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[264, 28, 288, 291, 325, 323, 48],⟨areaIndex (0,1,7),true,(58923/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 34, 13, 285, 50, 5],⟨areaIndex (2,3,8),true,(126943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[4, 11, 282, 284, 326, 1, 50],⟨areaIndex (0,1,8),true,(141071/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 285],⟨areaIndex (1,4,9),true,(706009/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[293, 16],⟨areaIndex (2,3,5),true,(69801/100000)⟩⟩, .regular ⟨.polynomial 30,[4, 314, 305],⟨areaIndex (0,1,9),true,(151923/500000)⟩⟩,
   .regular ⟨.polynomial 31,[324, 14, 300],⟨areaIndex (0,2,4),true,(175561/500000)⟩⟩, .regular ⟨.polynomial 32,[325, 14, 296],⟨areaIndex (0,2,8),true,(318967/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 39, 302],⟨areaIndex (1,2,4),true,(45947/125000)⟩⟩, .regular ⟨.polynomial 34,[38, 9, 295],⟨areaIndex (1,3,4),true,(73741/200000)⟩⟩,
   .regular ⟨.polynomial 35,[314, 310, 16],⟨areaIndex (1,3,9),true,(312409/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 304, 297],⟨areaIndex (2,3,4),true,(312943/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(312943/1000000)⟩, ⟨areaIndex (1,3,9),true,(312409/1000000)⟩, ⟨areaIndex (1,3,4),true,(73741/200000)⟩,
   ⟨areaIndex (1,2,4),true,(45947/125000)⟩, ⟨areaIndex (0,2,8),true,(318967/1000000)⟩, ⟨areaIndex (0,2,4),true,(175561/500000)⟩,
   ⟨areaIndex (0,1,9),true,(151923/500000)⟩, ⟨areaIndex (2,3,5),true,(69801/100000)⟩, ⟨areaIndex (1,4,9),true,(706009/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(141071/1000000)⟩, ⟨areaIndex (2,3,8),true,(126943/1000000)⟩, ⟨areaIndex (0,1,7),true,(58923/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[305, 22, 292],⟨areaIndex (2,4,9),true,(164831/500000)⟩⟩, .regular ⟨.polynomial 38,[299, 25, 295],⟨areaIndex (3,4,7),true,(888/3125)⟩⟩,
   .regular ⟨.polynomial 39,[296, 294, 23],⟨areaIndex (4,7,9),true,(154687/500000)⟩⟩, .regular ⟨.polynomial 2,[338, 4, 9, 320, 281],⟨areaIndex (0,1,3),true,(224171/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 307, 30, 310, 32],⟨areaIndex (1,2,7),true,(48347/500000)⟩⟩, .regular ⟨.polynomial 4,[5, 308, 12, 311, 33],⟨areaIndex (2,3,7),true,(35063/250000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 30, 0, 302, 21],⟨areaIndex (2,3,8),true,(63477/500000)⟩⟩, .regular ⟨.polynomial 8,[41, 323, 310, 9, 313, 324, 293],⟨areaIndex (4,5,7),true,(179763/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[311, 49, 309, 325, 41, 324, 294],⟨areaIndex (5,7,8),true,(141047/1000000)⟩⟩, .regular ⟨.polynomial 42,[47, 314, 305, 14, 334, 43, 34],⟨areaIndex (0,5,8),true,(6201/40000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 313, 8, 36, 326, 44, 258],⟨areaIndex (1,4,7),true,(178499/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 307, 316, 49, 15, 310, 259],⟨areaIndex (0,4,8),true,(103639/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(103639/1000000)⟩, ⟨areaIndex (1,4,7),true,(178499/1000000)⟩, ⟨areaIndex (0,5,8),true,(6201/40000)⟩,
   ⟨areaIndex (5,7,8),true,(141047/1000000)⟩, ⟨areaIndex (4,5,7),true,(179763/1000000)⟩, ⟨areaIndex (2,3,8),true,(63477/500000)⟩,
   ⟨areaIndex (2,3,7),true,(35063/250000)⟩, ⟨areaIndex (1,2,7),true,(48347/500000)⟩, ⟨areaIndex (0,1,3),true,(224171/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(154687/500000)⟩, ⟨areaIndex (3,4,7),true,(888/3125)⟩, ⟨areaIndex (2,4,9),true,(164831/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 11,[348, 307, 20, 337, 18, 310, 299],⟨areaIndex (1,3,8),true,(118421/1000000)⟩⟩, .regular ⟨.polynomial 12,[330, 334, 51, 325, 348, 31, 44],⟨areaIndex (5,7,9),true,(703/5000)⟩⟩,
   .regular ⟨.polynomial 45,[339, 2, 312],⟨areaIndex (0,3,4),true,(289639/1000000)⟩⟩, .regular ⟨.polynomial 46,[340, 5, 311],⟨areaIndex (0,3,5),true,(13641/40000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 332, 10],⟨areaIndex (1,2,3),true,(164973/500000)⟩⟩, .regular ⟨.polynomial 15,[12, 6, 323],⟨areaIndex (1,2,4),true,(368193/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 323, 316],⟨areaIndex (2,3,4),true,(156477/500000)⟩⟩, .regular ⟨.polynomial 18,[325, 322, 11],⟨areaIndex (2,4,5),true,(365763/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[323, 321, 11],⟨areaIndex (2,5,8),true,(327047/1000000)⟩⟩, .regular ⟨.polynomial 21,[324, 321, 7],⟨areaIndex (2,5,9),true,(1633/5000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,1,3),false,(710361/1000000)⟩⟩, .regular ⟨.polynomial 22,[19],⟨areaIndex (0,3,4),false,(775829/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(775829/1000000)⟩, ⟨areaIndex (0,1,3),false,(710361/1000000)⟩, ⟨areaIndex (2,5,9),true,(1633/5000)⟩,
   ⟨areaIndex (2,5,8),true,(327047/1000000)⟩, ⟨areaIndex (2,4,5),true,(365763/1000000)⟩, ⟨areaIndex (2,3,4),true,(156477/500000)⟩,
   ⟨areaIndex (1,2,4),true,(368193/1000000)⟩, ⟨areaIndex (1,2,3),true,(164973/500000)⟩, ⟨areaIndex (0,3,5),true,(13641/40000)⟩,
   ⟨areaIndex (0,3,4),true,(289639/1000000)⟩, ⟨areaIndex (5,7,9),true,(703/5000)⟩, ⟨areaIndex (1,3,8),true,(118421/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,9),false,(634237/1000000)⟩⟩, .regular ⟨.polynomial 23,[24],⟨areaIndex (2,4,5),false,(335169/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (4,5,9),false,(3367/5000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(164973/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,4),false,(634237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[318, 329, 350, 359, 354, 22, 324],⟨areaIndex (3,7,8),true,(98173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[6, 328, 18, 355, 41, 346, 19],⟨areaIndex (1,7,8),true,(106227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[7, 329, 19, 356, 359, 339, 30],⟨areaIndex (2,8,9),true,(28733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 330, 20, 357, 353, 50, 29],⟨areaIndex (7,8,9),true,(617/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[319, 27, 349, 28, 369, 38, 18],⟨areaIndex (0,4,7),true,(82669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[320, 28, 350, 29, 43, 38, 359],⟨areaIndex (0,7,8),true,(26599/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[48, 336, 4, 30, 36, 343, 330],⟨areaIndex (3,7,9),true,(126421/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(126421/1000000)⟩, ⟨areaIndex (0,7,8),true,(26599/200000)⟩, ⟨areaIndex (0,4,7),true,(82669/500000)⟩,
   ⟨areaIndex (7,8,9),true,(617/5000)⟩, ⟨areaIndex (2,8,9),true,(28733/200000)⟩, ⟨areaIndex (1,7,8),true,(106227/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(98173/1000000)⟩, ⟨areaIndex (2,3,4),false,(634237/1000000)⟩, ⟨areaIndex (1,2,5),true,(164973/500000)⟩,
   ⟨areaIndex (4,5,9),false,(3367/5000)⟩, ⟨areaIndex (2,4,5),false,(335169/500000)⟩, ⟨areaIndex (2,4,9),false,(634237/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[10, 28, 339, 342, 18, 8],⟨areaIndex (1,2,7),true,(12107/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 29, 340, 343, 18, 44],⟨areaIndex (2,3,7),true,(140257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 30, 341, 344, 286, 337],⟨areaIndex (3,5,7),false,(642431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[13, 31, 342, 345, 14, 12],⟨areaIndex (4,7,9),false,(569473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[15, 332, 8, 345, 325, 323],⟨areaIndex (1,2,8),false,(1221/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[16, 333, 9, 346, 23, 49],⟨areaIndex (1,4,8),true,(157513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 33, 12, 338, 49, 4],⟨areaIndex (2,3,8),true,(12697/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[3, 10, 335, 337, 379, 54, 49],⟨areaIndex (0,1,8),true,(70541/500000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 338],⟨areaIndex (1,4,9),true,(706077/1000000)⟩⟩, .regular ⟨.polynomial 29,[346, 15],⟨areaIndex (2,3,5),true,(698023/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[376, 12, 352],⟨areaIndex (0,2,4),true,(175669/500000)⟩⟩, .regular ⟨.polynomial 32,[377, 12, 348],⟨areaIndex (0,2,8),true,(63799/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(63799/200000)⟩, ⟨areaIndex (0,2,4),true,(175669/500000)⟩, ⟨areaIndex (2,3,5),true,(698023/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(706077/1000000)⟩, ⟨areaIndex (0,1,8),true,(70541/500000)⟩, ⟨areaIndex (2,3,8),true,(12697/100000)⟩,
   ⟨areaIndex (1,4,8),true,(157513/1000000)⟩, ⟨areaIndex (1,2,8),false,(1221/2000)⟩, ⟨areaIndex (4,7,9),false,(569473/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(642431/1000000)⟩, ⟨areaIndex (2,3,7),true,(140257/1000000)⟩, ⟨areaIndex (1,2,7),true,(12107/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 47,[11, 37, 354],⟨areaIndex (1,2,4),true,(73671/200000)⟩⟩, .regular ⟨.polynomial 34,[36, 7, 347],⟨areaIndex (1,3,4),true,(184467/500000)⟩⟩,
   .regular ⟨.polynomial 35,[366, 362, 14],⟨areaIndex (1,3,9),true,(312421/1000000)⟩⟩, .regular ⟨.polynomial 36,[8, 356, 349],⟨areaIndex (2,3,4),true,(31297/100000)⟩⟩,
   .regular ⟨.polynomial 37,[357, 20, 344],⟨areaIndex (2,4,9),true,(65933/200000)⟩⟩, .regular ⟨.polynomial 38,[351, 23, 347],⟨areaIndex (3,4,7),true,(284173/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[348, 346, 21],⟨areaIndex (4,7,9),true,(1547/5000)⟩⟩, .regular ⟨.polynomial 2,[390, 4, 61, 372, 333],⟨areaIndex (0,1,3),true,(56043/250000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 359, 28, 362, 30],⟨areaIndex (1,2,7),true,(96879/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 360, 11, 363, 31],⟨areaIndex (2,3,7),true,(140261/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 28, 0, 354, 19],⟨areaIndex (2,3,8),true,(31743/250000)⟩⟩, .regular ⟨.polynomial 8,[39, 375, 362, 9, 365, 376, 345],⟨areaIndex (4,5,7),true,(17981/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(17981/100000)⟩, ⟨areaIndex (2,3,8),true,(31743/250000)⟩, ⟨areaIndex (2,3,7),true,(140261/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(96879/1000000)⟩, ⟨areaIndex (0,1,3),true,(56043/250000)⟩, ⟨areaIndex (4,7,9),true,(1547/5000)⟩,
   ⟨areaIndex (3,4,7),true,(284173/1000000)⟩, ⟨areaIndex (2,4,9),true,(65933/200000)⟩, ⟨areaIndex (2,3,4),true,(31297/100000)⟩,
   ⟨areaIndex (1,3,9),true,(312421/1000000)⟩, ⟨areaIndex (1,3,4),true,(184467/500000)⟩, ⟨areaIndex (1,2,4),true,(73671/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 9,[363, 47, 361, 377, 39, 376, 346],⟨areaIndex (5,7,8),true,(141051/1000000)⟩⟩, .regular ⟨.polynomial 42,[45, 366, 357, 14, 386, 41, 32],⟨areaIndex (0,5,8),true,(38789/250000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 365, 8, 34, 378, 42, 310],⟨areaIndex (1,4,7),true,(44677/250000)⟩⟩, .regular ⟨.polynomial 44,[16, 359, 368, 47, 15, 362, 311],⟨areaIndex (0,4,8),true,(1037/10000)⟩⟩,
   .regular ⟨.polynomial 11,[400, 359, 19, 389, 70, 362, 351],⟨areaIndex (1,3,8),true,(29607/250000)⟩⟩, .regular ⟨.polynomial 12,[382, 386, 49, 377, 400, 29, 42],⟨areaIndex (5,7,9),true,(3517/25000)⟩⟩,
   .regular ⟨.polynomial 45,[391, 2, 364],⟨areaIndex (0,3,4),true,(2897/10000)⟩⟩, .regular ⟨.polynomial 46,[392, 5, 363],⟨areaIndex (0,3,5),true,(85289/250000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 384, 10],⟨areaIndex (1,2,3),true,(16507/50000)⟩⟩, .regular ⟨.polynomial 15,[12, 6, 375],⟨areaIndex (1,2,4),true,(368587/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 375, 368],⟨areaIndex (2,3,4),true,(78243/250000)⟩⟩, .regular ⟨.polynomial 18,[377, 374, 11],⟨areaIndex (2,4,5),true,(36581/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(36581/100000)⟩, ⟨areaIndex (2,3,4),true,(78243/250000)⟩, ⟨areaIndex (1,2,4),true,(368587/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(16507/50000)⟩, ⟨areaIndex (0,3,5),true,(85289/250000)⟩, ⟨areaIndex (0,3,4),true,(2897/10000)⟩,
   ⟨areaIndex (5,7,9),true,(3517/25000)⟩, ⟨areaIndex (1,3,8),true,(29607/250000)⟩, ⟨areaIndex (0,4,8),true,(1037/10000)⟩,
   ⟨areaIndex (1,4,7),true,(44677/250000)⟩, ⟨areaIndex (0,5,8),true,(38789/250000)⟩, ⟨areaIndex (5,7,8),true,(141051/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 21,[375, 372, 6],⟨areaIndex (2,5,9),true,(8167/25000)⟩⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (0,3,4),false,(193957/250000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (2,4,9),false,(63419/100000)⟩⟩, .regular ⟨.polynomial 23,[22],⟨areaIndex (2,4,5),false,(134067/200000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (4,5,9),false,(16833/25000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (1,2,5),true,(16507/50000)⟩⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (2,3,4),false,(63419/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[368, 379, 400, 409, 404, 20, 374],⟨areaIndex (3,7,8),true,(3927/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[6, 378, 16, 405, 91, 396, 17],⟨areaIndex (1,7,8),true,(26563/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[7, 379, 17, 406, 402, 45, 26],⟨areaIndex (7,8,9),true,(123407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[368, 24, 398, 25, 418, 35, 15],⟨areaIndex (0,4,7),true,(10339/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[369, 25, 399, 26, 39, 35, 408],⟨areaIndex (0,7,8),true,(66501/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(66501/500000)⟩, ⟨areaIndex (0,4,7),true,(10339/62500)⟩, ⟨areaIndex (7,8,9),true,(123407/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(26563/250000)⟩, ⟨areaIndex (3,7,8),true,(3927/40000)⟩, ⟨areaIndex (2,3,4),false,(63419/100000)⟩,
   ⟨areaIndex (1,2,5),true,(16507/50000)⟩, ⟨areaIndex (4,5,9),false,(16833/25000)⟩, ⟨areaIndex (2,4,5),false,(134067/200000)⟩,
   ⟨areaIndex (2,4,9),false,(63419/100000)⟩, ⟨areaIndex (0,3,4),false,(193957/250000)⟩, ⟨areaIndex (2,5,9),true,(8167/25000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[43, 385, 3, 27, 33, 392, 379],⟨areaIndex (3,7,9),true,(5057/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 25, 388, 391, 15, 7],⟨areaIndex (1,2,7),true,(96939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 26, 389, 392, 15, 40],⟨areaIndex (2,3,7),true,(70131/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 27, 390, 393, 335, 386],⟨areaIndex (3,5,7),false,(64243/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[12, 28, 391, 394, 13, 11],⟨areaIndex (4,7,9),false,(56941/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[14, 381, 57, 394, 374, 372],⟨areaIndex (1,2,8),false,(76311/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[15, 382, 58, 395, 20, 45],⟨areaIndex (1,4,8),true,(19699/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 30, 11, 387, 45, 4],⟨areaIndex (2,3,8),true,(5079/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[3, 10, 384, 386, 428, 103, 98],⟨areaIndex (0,1,8),true,(70543/500000)⟩⟩, .regular ⟨.polynomial 28,[12, 387],⟨areaIndex (1,4,9),true,(353051/500000)⟩⟩,
   .regular ⟨.polynomial 31,[424, 11, 400],⟨areaIndex (0,2,4),true,(5491/15625)⟩⟩, .regular ⟨.polynomial 32,[425, 11, 396],⟨areaIndex (0,2,8),true,(159501/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(159501/500000)⟩, ⟨areaIndex (0,2,4),true,(5491/15625)⟩, ⟨areaIndex (1,4,9),true,(353051/500000)⟩,
   ⟨areaIndex (0,1,8),true,(70543/500000)⟩, ⟨areaIndex (2,3,8),true,(5079/40000)⟩, ⟨areaIndex (1,4,8),true,(19699/125000)⟩,
   ⟨areaIndex (1,2,8),false,(76311/125000)⟩, ⟨areaIndex (4,7,9),false,(56941/100000)⟩, ⟨areaIndex (3,5,7),false,(64243/100000)⟩,
   ⟨areaIndex (2,3,7),true,(70131/500000)⟩, ⟨areaIndex (1,2,7),true,(96939/1000000)⟩, ⟨areaIndex (3,7,9),true,(5057/40000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 47,[10, 33, 402],⟨areaIndex (1,2,4),true,(368647/1000000)⟩⟩, .regular ⟨.polynomial 34,[32, 6, 395],⟨areaIndex (1,3,4),true,(18451/50000)⟩⟩,
   .regular ⟨.polynomial 35,[414, 410, 13],⟨areaIndex (1,3,9),true,(12497/40000)⟩⟩, .regular ⟨.polynomial 38,[397, 19, 393],⟨areaIndex (3,4,7),true,(11367/40000)⟩⟩,
   .regular ⟨.polynomial 48,[3, 403, 22, 406, 24],⟨areaIndex (1,2,7),true,(96947/1000000)⟩⟩, .regular ⟨.polynomial 8,[29, 417, 404, 3, 407, 418, 387],⟨areaIndex (4,5,7),true,(44957/250000)⟩⟩,
   .regular ⟨.polynomial 42,[34, 407, 398, 7, 427, 30, 23],⟨areaIndex (0,5,8),true,(77603/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 406, 3, 25, 419, 31, 351],⟨areaIndex (1,4,7),true,(178783/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 400, 409, 36, 8, 403, 352],⟨areaIndex (0,4,8),true,(103723/1000000)⟩⟩, .regular ⟨.polynomial 11,[441, 400, 11, 430, 111, 403, 392],⟨areaIndex (1,3,8),true,(118431/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[431, 1, 404],⟨areaIndex (0,3,4),true,(289723/1000000)⟩⟩, .regular ⟨.polynomial 46,[432, 4, 403],⟨areaIndex (0,3,5),true,(170603/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(170603/500000)⟩, ⟨areaIndex (0,3,4),true,(289723/1000000)⟩, ⟨areaIndex (1,3,8),true,(118431/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(103723/1000000)⟩, ⟨areaIndex (1,4,7),true,(178783/1000000)⟩, ⟨areaIndex (0,5,8),true,(77603/500000)⟩,
   ⟨areaIndex (4,5,7),true,(44957/250000)⟩, ⟨areaIndex (1,2,7),true,(96947/1000000)⟩, ⟨areaIndex (3,4,7),true,(11367/40000)⟩,
   ⟨areaIndex (1,3,9),true,(12497/40000)⟩, ⟨areaIndex (1,3,4),true,(18451/50000)⟩, ⟨areaIndex (1,2,4),true,(368647/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 14,[7, 424, 21],⟨areaIndex (1,2,3),true,(330209/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 5, 415],⟨areaIndex (1,2,4),true,(36873/100000)⟩⟩,
   .regular ⟨.polynomial 18,[416, 413, 8],⟨areaIndex (2,4,5),true,(91457/250000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,4,9),false,(158543/250000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (1,2,5),true,(330209/1000000)⟩⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,4),false,(158543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[403, 414, 435, 444, 439, 22, 409],⟨areaIndex (3,7,8),true,(1534/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[41, 413, 10, 440, 126, 431, 11],⟨areaIndex (1,7,8),true,(106261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[402, 29, 432, 15, 452, 21, 9],⟨areaIndex (0,4,7),true,(165457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[403, 30, 433, 16, 24, 21, 442],⟨areaIndex (0,7,8),true,(33251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[28, 419, 2, 17, 19, 426, 413],⟨areaIndex (3,7,9),true,(63213/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[43, 17, 422, 425, 9, 6],⟨areaIndex (1,2,7),true,(12121/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(12121/125000)⟩, ⟨areaIndex (3,7,9),true,(63213/500000)⟩, ⟨areaIndex (0,7,8),true,(33251/250000)⟩,
   ⟨areaIndex (0,4,7),true,(165457/1000000)⟩, ⟨areaIndex (1,7,8),true,(106261/1000000)⟩, ⟨areaIndex (3,7,8),true,(1534/15625)⟩,
   ⟨areaIndex (2,3,4),false,(158543/250000)⟩, ⟨areaIndex (1,2,5),true,(330209/1000000)⟩, ⟨areaIndex (2,4,9),false,(158543/250000)⟩,
   ⟨areaIndex (2,4,5),true,(91457/250000)⟩, ⟨areaIndex (1,2,4),true,(36873/100000)⟩, ⟨areaIndex (1,2,3),true,(330209/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[8, 412, 88, 425, 405, 403],⟨areaIndex (1,2,8),false,(610483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[9, 413, 89, 426, 11, 27],⟨areaIndex (1,4,8),true,(157621/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 416],⟨areaIndex (1,4,9),true,(706111/1000000)⟩⟩, .regular ⟨.polynomial 31,[453, 6, 429],⟨areaIndex (0,2,4),true,(351457/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[454, 6, 425],⟨areaIndex (0,2,8),true,(79751/250000)⟩⟩, .regular ⟨.polynomial 47,[5, 21, 431],⟨areaIndex (1,2,4),true,(368751/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 4, 424],⟨areaIndex (1,3,4),true,(92263/250000)⟩⟩, .regular ⟨.polynomial 35,[443, 439, 8],⟨areaIndex (1,3,9),true,(156213/500000)⟩⟩,
   .regular ⟨.polynomial 38,[426, 13, 422],⟨areaIndex (3,4,7),true,(17761/62500)⟩⟩, .regular ⟨.polynomial 48,[3, 432, 16, 435, 53],⟨areaIndex (1,2,7),true,(96971/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 446, 433, 3, 436, 447, 416],⟨areaIndex (4,5,7),true,(89917/500000)⟩⟩, .regular ⟨.polynomial 42,[23, 436, 427, 7, 456, 20, 17],⟨areaIndex (0,5,8),true,(6209/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(6209/40000)⟩, ⟨areaIndex (4,5,7),true,(89917/500000)⟩, ⟨areaIndex (1,2,7),true,(96971/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(17761/62500)⟩, ⟨areaIndex (1,3,9),true,(156213/500000)⟩, ⟨areaIndex (1,3,4),true,(92263/250000)⟩,
   ⟨areaIndex (1,2,4),true,(368751/1000000)⟩, ⟨areaIndex (0,2,8),true,(79751/250000)⟩, ⟨areaIndex (0,2,4),true,(351457/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(706111/1000000)⟩, ⟨areaIndex (1,4,8),true,(157621/1000000)⟩, ⟨areaIndex (1,2,8),false,(610483/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 43,[5, 435, 3, 19, 448, 21, 380],⟨areaIndex (1,4,7),true,(17881/100000)⟩⟩, .regular ⟨.polynomial 44,[9, 429, 438, 25, 8, 432, 381],⟨areaIndex (0,4,8),true,(25933/250000)⟩⟩,
   .regular ⟨.polynomial 11,[470, 429, 11, 459, 140, 432, 421],⟨areaIndex (1,3,8),true,(3701/31250)⟩⟩, .regular ⟨.polynomial 45,[460, 1, 433],⟨areaIndex (0,3,4),true,(72433/250000)⟩⟩,
   .regular ⟨.polynomial 46,[461, 4, 432],⟨areaIndex (0,3,5),true,(13649/40000)⟩⟩, .regular ⟨.polynomial 14,[7, 453, 50],⟨areaIndex (1,2,3),true,(330233/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 5, 444],⟨areaIndex (1,2,4),true,(368781/1000000)⟩⟩, .regular ⟨.polynomial 18,[445, 442, 8],⟨areaIndex (2,4,5),true,(182917/500000)⟩⟩,
   .regular ⟨.polynomial 23,[0],⟨areaIndex (2,4,9),false,(317083/500000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (1,2,5),true,(330233/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,4),false,(317083/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[69, 441, 9, 468, 154, 459, 10],⟨areaIndex (1,7,8),true,(13283/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(13283/125000)⟩, ⟨areaIndex (2,3,4),false,(317083/500000)⟩, ⟨areaIndex (1,2,5),true,(330233/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(317083/500000)⟩, ⟨areaIndex (2,4,5),true,(182917/500000)⟩, ⟨areaIndex (1,2,4),true,(368781/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(330233/1000000)⟩, ⟨areaIndex (0,3,5),true,(13649/40000)⟩, ⟨areaIndex (0,3,4),true,(72433/250000)⟩,
   ⟨areaIndex (1,3,8),true,(3701/31250)⟩, ⟨areaIndex (0,4,8),true,(25933/250000)⟩, ⟨areaIndex (1,4,7),true,(17881/100000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[70, 442, 10, 469, 150, 16, 21],⟨areaIndex (1,8,9),true,(353213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[431, 58, 461, 15, 481, 21, 9],⟨areaIndex (0,4,7),true,(165469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[25, 447, 2, 16, 18, 454, 441],⟨areaIndex (3,7,9),true,(126427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[71, 16, 450, 453, 8, 5],⟨areaIndex (1,2,7),true,(48489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[7, 440, 116, 453, 9, 25],⟨areaIndex (1,4,8),true,(2463/15625)⟩⟩, .regular ⟨.polynomial 28,[5, 443],⟨areaIndex (1,4,9),true,(353057/500000)⟩⟩,
   .regular ⟨.polynomial 31,[480, 4, 456],⟨areaIndex (0,2,4),true,(351469/1000000)⟩⟩, .regular ⟨.polynomial 47,[3, 18, 457],⟨areaIndex (1,2,4),true,(92197/250000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 3, 450],⟨areaIndex (1,3,4),true,(46133/125000)⟩⟩, .regular ⟨.polynomial 35,[469, 465, 6],⟨areaIndex (1,3,9),true,(312427/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[2, 457, 12, 460, 78],⟨areaIndex (1,2,7),true,(96979/1000000)⟩⟩, .regular ⟨.polynomial 8,[15, 471, 458, 2, 461, 472, 441],⟨areaIndex (4,5,7),true,(179837/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(179837/1000000)⟩, ⟨areaIndex (1,2,7),true,(96979/1000000)⟩, ⟨areaIndex (1,3,9),true,(312427/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(46133/125000)⟩, ⟨areaIndex (1,2,4),true,(92197/250000)⟩, ⟨areaIndex (0,2,4),true,(351469/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(353057/500000)⟩, ⟨areaIndex (1,4,8),true,(2463/15625)⟩, ⟨areaIndex (1,2,7),true,(48489/500000)⟩,
   ⟨areaIndex (3,7,9),true,(126427/1000000)⟩, ⟨areaIndex (0,4,7),true,(165469/1000000)⟩, ⟨areaIndex (1,8,9),true,(353213/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 42,[19, 461, 452, 5, 481, 16, 13],⟨areaIndex (0,5,8),true,(4851/31250)⟩⟩, .regular ⟨.polynomial 43,[4, 460, 28, 15, 473, 17, 405],⟨areaIndex (1,4,7),true,(8941/50000)⟩⟩,
   .regular ⟨.polynomial 46,[483, 1, 454],⟨areaIndex (0,3,5),true,(21327/62500)⟩⟩, .regular ⟨.polynomial 14,[4, 475, 72],⟨areaIndex (1,2,3),true,(330241/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 2, 466],⟨areaIndex (1,2,4),true,(368799/1000000)⟩⟩, .regular ⟨.polynomial 18,[467, 464, 5],⟨areaIndex (2,4,5),true,(365837/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0],⟨areaIndex (2,4,9),false,(634163/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (1,2,5),true,(330241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[88, 8, 467, 470, 3, 0],⟨areaIndex (1,2,7),true,(48491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[2, 457, 133, 470, 4, 15],⟨areaIndex (1,4,8),true,(31527/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(31527/200000)⟩, ⟨areaIndex (1,2,7),true,(48491/500000)⟩, ⟨areaIndex (1,2,5),true,(330241/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(634163/1000000)⟩, ⟨areaIndex (2,4,5),true,(365837/1000000)⟩, ⟨areaIndex (1,2,4),true,(368799/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(330241/1000000)⟩, ⟨areaIndex (0,3,5),true,(21327/62500)⟩, ⟨areaIndex (1,4,7),true,(8941/50000)⟩,
   ⟨areaIndex (0,5,8),true,(4851/31250)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(151923/500000)⟩, ⟨areaIndex (0,3,5),true,(21327/62500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(368799/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(48491/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(312427/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(31527/200000)⟩, ⟨areaIndex (1,4,9),true,(353057/500000)⟩, ⟨areaIndex (1,8,9),true,(353213/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(134067/200000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩]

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
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmpStage1
