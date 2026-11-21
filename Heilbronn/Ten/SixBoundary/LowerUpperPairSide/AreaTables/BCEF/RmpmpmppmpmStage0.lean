module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((133353/1000000),(41173/62500)), ((21461/200000),(201211/500000)), ((59513/125000),(881577/1000000)), ((303577/500000),(907/1000)), ((21461/200000),(796009/1000000)), ((303577/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((1041/3125),(388931/500000)), ((25051/200000),(265937/500000)), ((13247/50000),(907/1000)), ((208439/500000),(88237/100000)), ((813419/1000000),(1)), ((120103/1000000),(557019/1000000))]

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
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(729324050181/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(12962875727/15625000000)⟩, ⟨areaIndex (2,3,5),false,(119465291/125000000)⟩,
   ⟨areaIndex (1,5,9),false,(190493184759/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178539/200000)⟩, ⟨areaIndex (1,3,9),false,(140491803483/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198004127/200000000)⟩, ⟨areaIndex (1,2,9),false,(3369407931/7812500000)⟩, ⟨areaIndex (1,2,8),false,(533745613/781250000)⟩,
   ⟨areaIndex (1,2,4),false,(12098/15625)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(3508776477/4000000000)⟩,
   ⟨areaIndex (0,3,5),false,(866647/1000000)⟩, ⟨areaIndex (0,2,9),false,(76290611763/125000000000)⟩, ⟨areaIndex (0,1,9),false,(129569964711/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(47416376119/62500000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303577/500000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(44866443913/125000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21461/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (729324050181/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (12962875727/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119465291/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190493184759/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178539/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140491803483/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198004127/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (3369407931/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (533745613/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (12098/15625) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (3508776477/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (866647/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (76290611763/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (129569964711/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (47416376119/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303577/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (44866443913/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21461/200000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation6 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 8 2 3 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 1 3 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 8 0 1 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 0 1 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-1),[(0,1,9),(1,8,9)]), ((-1023/1000),[(0,1,9)]), ((1023/1000),[(0,1,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,2,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,3,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,4,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (4,7,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 4 0 3 5 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 1 3 4 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 3 5 0 2 4 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,3,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def terms54 : SignedPoly := [((-1),[(1,4,9),(0,1,9)]), ((20164/15625),[(1,4,9)]), ((-20164/15625),[(0,4,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation55 : Relation := .fan (4,5,9) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 5 0 4 7 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,2,4,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,2,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (4,5,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 38, 17],⟨areaIndex (1,4,8),false,(104139/200000)⟩⟩, .regular ⟨.polynomial 1,[65, 55, 63, 57, 16],⟨areaIndex (0,5,9),true,(114003/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 43, 64, 46, 5],⟨areaIndex (0,1,3),true,(205091/1000000)⟩⟩, .regular ⟨.polynomial 3,[48, 42, 46, 43, 8],⟨areaIndex (1,4,7),true,(128817/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 34, 40, 37, 5],⟨areaIndex (2,3,7),true,(6817/62500)⟩⟩, .regular ⟨.polynomial 5,[66, 28, 60, 41, 17],⟨areaIndex (2,3,8),true,(11299/100000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 23, 46, 38, 6],⟨areaIndex (1,4,8),true,(15509/125000)⟩⟩, .regular ⟨.polynomial 7,[54, 24, 45, 39, 6],⟨areaIndex (2,8,9),true,(49831/500000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 67, 36, 63, 43, 59, 10],⟨areaIndex (0,8,9),true,(58823/500000)⟩⟩, .regular ⟨.polynomial 9,[43, 52, 39, 54, 42, 53, 19],⟨areaIndex (4,5,7),true,(156137/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 52, 37, 54, 39, 53, 20],⟨areaIndex (5,7,8),true,(32803/250000)⟩⟩, .regular ⟨.polynomial 11,[54, 42, 50, 48, 52, 44, 20],⟨areaIndex (3,7,9),true,(50267/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(50267/500000)⟩, ⟨areaIndex (5,7,8),true,(32803/250000)⟩, ⟨areaIndex (4,5,7),true,(156137/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(58823/500000)⟩, ⟨areaIndex (2,8,9),true,(49831/500000)⟩, ⟨areaIndex (1,4,8),true,(15509/125000)⟩,
   ⟨areaIndex (2,3,8),true,(11299/100000)⟩, ⟨areaIndex (2,3,7),true,(6817/62500)⟩, ⟨areaIndex (1,4,7),true,(128817/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(205091/1000000)⟩, ⟨areaIndex (0,5,9),true,(114003/1000000)⟩, ⟨areaIndex (1,4,8),false,(104139/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[77, 33, 52, 67, 74, 36, 23],⟨areaIndex (1,3,8),true,(114533/1000000)⟩⟩, .regular ⟨.polynomial 13,[57, 63, 69, 52, 77, 1, 28],⟨areaIndex (5,7,9),true,(15119/125000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 5, 31],⟨areaIndex (0,4,9),true,(151823/500000)⟩⟩, .regular ⟨.polynomial 15,[63, 58, 10],⟨areaIndex (1,2,3),true,(9221/31250)⟩⟩,
   .regular ⟨.polynomial 16,[64, 12, 49],⟨areaIndex (1,2,4),true,(314817/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 10, 41],⟨areaIndex (1,3,4),true,(66321/200000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 57, 6],⟨areaIndex (1,3,9),true,(143267/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 23, 36],⟨areaIndex (1,8,9),false,(675623/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 52, 44],⟨areaIndex (2,3,4),true,(29899/100000)⟩⟩, .regular ⟨.polynomial 21,[54, 51, 11],⟨areaIndex (2,4,5),true,(342137/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 14, 39],⟨areaIndex (2,4,9),true,(142831/500000)⟩⟩, .regular ⟨.polynomial 23,[53, 50, 12],⟨areaIndex (2,5,8),true,(79303/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(79303/250000)⟩, ⟨areaIndex (2,4,9),true,(142831/500000)⟩, ⟨areaIndex (2,4,5),true,(342137/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(29899/100000)⟩, ⟨areaIndex (1,8,9),false,(675623/1000000)⟩, ⟨areaIndex (1,3,9),true,(143267/500000)⟩,
   ⟨areaIndex (1,3,4),true,(66321/200000)⟩, ⟨areaIndex (1,2,4),true,(314817/1000000)⟩, ⟨areaIndex (1,2,3),true,(9221/31250)⟩,
   ⟨areaIndex (0,4,9),true,(151823/500000)⟩, ⟨areaIndex (5,7,9),true,(15119/125000)⟩, ⟨areaIndex (1,3,8),true,(114533/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[54, 50, 10],⟨areaIndex (2,5,9),true,(38369/125000)⟩⟩, .regular ⟨.polynomial 25,[82],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 25,[23],⟨areaIndex (0,3,4),false,(794909/1000000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,9),false,(657863/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[48],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (4,5,9),false,(86631/125000)⟩⟩,
   .support 28 ⟨areaIndex (0,1,9), areaIndex (1,8,9), areaIndex (0,1,8), (1023/1000)⟩ [92, 10] ⟨areaIndex (0,1,8),true,(94739/1000000)⟩, .regular ⟨.polynomial 29,[15],⟨areaIndex (1,2,5),true,(9221/31250)⟩⟩,
   .regular ⟨.polynomial 30,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[69],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 31,[13],⟨areaIndex (2,4,5),false,(70101/100000)⟩⟩, .regular ⟨.polynomial 31,[13],⟨areaIndex (2,3,4),false,(657863/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(657863/1000000)⟩, ⟨areaIndex (2,4,5),false,(70101/100000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(9221/31250)⟩, ⟨areaIndex (0,1,8),true,(94739/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(86631/125000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(657863/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(794909/1000000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(38369/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[50, 75, 86, 99, 91, 23, 57],⟨areaIndex (3,7,8),true,(96091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[50, 63, 87, 97, 90, 15, 57],⟨areaIndex (4,5,7),true,(31861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[11, 62, 90, 93, 101, 81, 34],⟨areaIndex (1,7,8),true,(9719/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[12, 63, 91, 94, 101, 20, 79],⟨areaIndex (1,8,9),true,(164217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[13, 64, 92, 95, 98, 75, 17],⟨areaIndex (2,8,9),true,(137301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[14, 65, 93, 96, 91, 29, 59],⟨areaIndex (7,8,9),true,(57821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[52, 37, 85, 90, 11, 101, 97],⟨areaIndex (0,7,8),true,(59099/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[51, 70, 4, 91, 24, 78, 64],⟨areaIndex (3,7,9),true,(7459/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[49, 0, 83, 87, 109, 101, 29],⟨areaIndex (0,4,7),true,(15603/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[50, 1, 84, 88, 109, 101, 43],⟨areaIndex (0,5,7),true,(24081/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,1,4, true⟩,[51, 2, 85, 89, 28, 86],⟨areaIndex (1,4,7),true,(135781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[51, 64, 7, 40, 15, 12, 18],⟨areaIndex (2,5,8),false,(607793/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(607793/1000000)⟩, ⟨areaIndex (1,4,7),true,(135781/1000000)⟩, ⟨areaIndex (0,5,7),true,(24081/200000)⟩,
   ⟨areaIndex (0,4,7),true,(15603/100000)⟩, ⟨areaIndex (3,7,9),true,(7459/62500)⟩, ⟨areaIndex (0,7,8),true,(59099/500000)⟩,
   ⟨areaIndex (7,8,9),true,(57821/500000)⟩, ⟨areaIndex (2,8,9),true,(137301/1000000)⟩, ⟨areaIndex (1,8,9),true,(164217/500000)⟩,
   ⟨areaIndex (1,7,8),true,(9719/100000)⟩, ⟨areaIndex (4,5,7),true,(31861/200000)⟩, ⟨areaIndex (3,7,8),true,(96091/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 10, 78, 81, 27, 84],⟨areaIndex (2,3,7),true,(26347/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 11, 79, 82, 13, 15],⟨areaIndex (3,4,7),false,(523907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 12, 80, 83, 17, 75],⟨areaIndex (3,5,7),false,(654007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[16, 13, 81, 84, 23, 21],⟨areaIndex (4,7,9),false,(593109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[24, 69, 11, 84, 61, 59],⟨areaIndex (1,2,8),false,(616329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[25, 70, 12, 85, 36, 93],⟨areaIndex (1,4,8),true,(142613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 43, 81, 84, 89, 76, 75],⟨areaIndex (3,7,9),true,(6073/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[26, 41, 81, 85, 121, 119, 117],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 75, 19, 80, 112, 109, 10],⟨areaIndex (0,5,8),true,(65441/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 46, 20, 80, 93, 8],⟨areaIndex (2,3,8),true,(120699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 16, 75, 77, 123, 2, 120],⟨areaIndex (0,1,8),true,(27149/200000)⟩⟩, .regular ⟨.polynomial 32,[20, 78],⟨areaIndex (1,4,9),true,(8713/12500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(8713/12500)⟩, ⟨areaIndex (0,1,8),true,(27149/200000)⟩, ⟨areaIndex (2,3,8),true,(120699/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(65441/500000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (3,7,9),true,(6073/50000)⟩,
   ⟨areaIndex (1,4,8),true,(142613/1000000)⟩, ⟨areaIndex (1,2,8),false,(616329/1000000)⟩, ⟨areaIndex (4,7,9),false,(593109/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(654007/1000000)⟩, ⟨areaIndex (3,4,7),false,(523907/1000000)⟩, ⟨areaIndex (2,3,7),true,(26347/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[87, 23],⟨areaIndex (2,3,5),true,(695941/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 111, 100],⟨areaIndex (0,1,9),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[122, 17, 95],⟨areaIndex (0,2,4),true,(34203/100000)⟩⟩, .regular ⟨.polynomial 36,[123, 20, 90],⟨areaIndex (0,2,8),true,(152099/500000)⟩⟩,
   .regular ⟨.polynomial 37,[119, 7, 87],⟨areaIndex (0,3,5),true,(158441/500000)⟩⟩, .regular ⟨.polynomial 38,[113, 18, 98],⟨areaIndex (1,2,4),true,(321781/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[114, 27, 93],⟨areaIndex (1,2,8),true,(28319/100000)⟩⟩, .regular ⟨.polynomial 40,[54, 13, 91],⟨areaIndex (1,3,4),true,(175073/500000)⟩⟩,
   .regular ⟨.polynomial 41,[111, 107, 13],⟨areaIndex (1,3,9),true,(15373/50000)⟩⟩, .regular ⟨.polynomial 42,[11, 101, 93],⟨areaIndex (2,3,4),true,(306699/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[103, 100, 32],⟨areaIndex (2,4,5),true,(69061/200000)⟩⟩, .regular ⟨.polynomial 44,[103, 30, 88],⟨areaIndex (2,4,9),true,(323301/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(323301/1000000)⟩, ⟨areaIndex (2,4,5),true,(69061/200000)⟩, ⟨areaIndex (2,3,4),true,(306699/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(15373/50000)⟩, ⟨areaIndex (1,3,4),true,(175073/500000)⟩, ⟨areaIndex (1,2,8),true,(28319/100000)⟩,
   ⟨areaIndex (1,2,4),true,(321781/1000000)⟩, ⟨areaIndex (0,3,5),true,(158441/500000)⟩, ⟨areaIndex (0,2,8),true,(152099/500000)⟩,
   ⟨areaIndex (0,2,4),true,(34203/100000)⟩, ⟨areaIndex (0,1,9),true,(302991/1000000)⟩, ⟨areaIndex (2,3,5),true,(695941/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[96, 35, 91],⟨areaIndex (3,4,7),true,(282091/1000000)⟩⟩, .regular ⟨.polynomial 46,[92, 90, 31],⟨areaIndex (4,7,9),true,(150821/500000)⟩⟩,
   .regular ⟨.polynomial 2,[138, 5, 12, 118, 77],⟨areaIndex (0,1,3),true,(223163/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 105, 14, 108, 40],⟨areaIndex (2,3,7),true,(26603/200000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 39, 0, 99, 25],⟨areaIndex (2,3,8),true,(60583/500000)⟩⟩, .regular ⟨.polynomial 6,[11, 94, 17, 109, 49],⟨areaIndex (1,4,8),true,(144027/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[142, 17, 13, 46, 84],⟨areaIndex (0,2,5),true,(7991/50000)⟩⟩, .regular ⟨.polynomial 9,[8, 122, 109, 11, 112, 123, 89],⟨areaIndex (4,5,7),true,(43639/250000)⟩⟩,
   .regular ⟨.polynomial 10,[110, 67, 107, 124, 56, 123, 90],⟨areaIndex (5,7,8),true,(69609/500000)⟩⟩, .regular ⟨.polynomial 49,[16, 113, 104, 18, 136, 10, 45],⟨areaIndex (0,5,8),true,(70981/500000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 112, 9, 50, 125, 11, 49],⟨areaIndex (1,4,7),true,(4077/25000)⟩⟩, .regular ⟨.polynomial 51,[20, 106, 115, 18, 19, 108, 50],⟨areaIndex (0,4,8),true,(98753/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(98753/1000000)⟩, ⟨areaIndex (1,4,7),true,(4077/25000)⟩, ⟨areaIndex (0,5,8),true,(70981/500000)⟩,
   ⟨areaIndex (5,7,8),true,(69609/500000)⟩, ⟨areaIndex (4,5,7),true,(43639/250000)⟩, ⟨areaIndex (0,2,5),true,(7991/50000)⟩,
   ⟨areaIndex (1,4,8),true,(144027/1000000)⟩, ⟨areaIndex (2,3,8),true,(60583/500000)⟩, ⟨areaIndex (2,3,7),true,(26603/200000)⟩,
   ⟨areaIndex (0,1,3),true,(223163/1000000)⟩, ⟨areaIndex (4,7,9),true,(150821/500000)⟩, ⟨areaIndex (3,4,7),true,(282091/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[149, 105, 24, 139, 22, 108, 95],⟨areaIndex (1,3,8),true,(117399/1000000)⟩⟩, .regular ⟨.polynomial 13,[129, 135, 20, 124, 149, 30, 59],⟨areaIndex (5,7,9),true,(26971/200000)⟩⟩,
   .regular ⟨.polynomial 52,[141, 2, 110],⟨areaIndex (0,3,4),true,(284753/1000000)⟩⟩, .regular ⟨.polynomial 53,[142, 5, 110],⟨areaIndex (0,3,5),true,(163981/500000)⟩⟩,
   .regular ⟨.polynomial 15,[136, 131, 12],⟨areaIndex (1,2,3),true,(63803/200000)⟩⟩, .regular ⟨.polynomial 16,[137, 6, 122],⟨areaIndex (1,2,4),true,(8727/25000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 122, 114],⟨areaIndex (2,3,4),true,(153583/500000)⟩⟩, .regular ⟨.polynomial 21,[124, 121, 11],⟨areaIndex (2,4,5),true,(90139/250000)⟩⟩,
   .regular ⟨.polynomial 23,[122, 119, 11],⟨areaIndex (2,5,8),true,(162609/500000)⟩⟩, .regular ⟨.polynomial 24,[123, 119, 7],⟨areaIndex (2,5,9),true,(64171/200000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (0,1,3),false,(715247/1000000)⟩⟩, .regular ⟨.polynomial 25,[20],⟨areaIndex (0,3,4),false,(776837/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(776837/1000000)⟩, ⟨areaIndex (0,1,3),false,(715247/1000000)⟩, ⟨areaIndex (2,5,9),true,(64171/200000)⟩,
   ⟨areaIndex (2,5,8),true,(162609/500000)⟩, ⟨areaIndex (2,4,5),true,(90139/250000)⟩, ⟨areaIndex (2,3,4),true,(153583/500000)⟩,
   ⟨areaIndex (1,2,4),true,(8727/25000)⟩, ⟨areaIndex (1,2,3),true,(63803/200000)⟩, ⟨areaIndex (0,3,5),true,(163981/500000)⟩,
   ⟨areaIndex (0,3,4),true,(284753/1000000)⟩, ⟨areaIndex (5,7,9),true,(26971/200000)⟩, ⟨areaIndex (1,3,8),true,(117399/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,9),false,(159861/250000)⟩⟩, .regular ⟨.polynomial 26,[25],⟨areaIndex (2,4,5),false,(676699/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (4,5,9),false,(135829/200000)⟩⟩, .regular ⟨.polynomial 29,[10],⟨areaIndex (1,2,5),true,(63803/200000)⟩⟩,
   .regular ⟨.polynomial 30,[39],⟨areaIndex (3,4,5),false,(304059/1000000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,3,4),false,(159861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[115, 128, 152, 162, 157, 25, 123],⟨areaIndex (3,7,8),true,(97291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 127, 19, 158, 47, 146, 20],⟨areaIndex (1,7,8),true,(104261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 128, 20, 159, 42, 35, 44],⟨areaIndex (1,8,9),true,(350733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 129, 21, 160, 163, 140, 33],⟨areaIndex (2,8,9),true,(142837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 130, 22, 161, 156, 51, 32],⟨areaIndex (7,8,9),true,(24319/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[117, 31, 150, 155, 172, 44, 20],⟨areaIndex (0,4,7),true,(81269/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(81269/500000)⟩, ⟨areaIndex (7,8,9),true,(24319/200000)⟩, ⟨areaIndex (2,8,9),true,(142837/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(350733/1000000)⟩, ⟨areaIndex (1,7,8),true,(104261/1000000)⟩, ⟨areaIndex (3,7,8),true,(97291/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(159861/250000)⟩, ⟨areaIndex (3,4,5),false,(304059/1000000)⟩, ⟨areaIndex (1,2,5),true,(63803/200000)⟩,
   ⟨areaIndex (4,5,9),false,(135829/200000)⟩, ⟨areaIndex (2,4,5),false,(676699/1000000)⟩, ⟨areaIndex (2,4,9),false,(159861/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[118, 32, 151, 156, 172, 29, 20],⟨areaIndex (0,5,7),true,(417/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[119, 33, 152, 157, 50, 45, 164],⟨areaIndex (0,7,8),true,(64747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[57, 137, 6, 158, 41, 145, 131],⟨areaIndex (3,7,9),true,(1567/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[115, 128, 6, 33, 11, 13, 82],⟨areaIndex (2,5,8),false,(595247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[14, 32, 142, 145, 21, 51],⟨areaIndex (2,3,7),true,(68929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 33, 143, 146, 11, 12],⟨areaIndex (3,4,7),false,(7898/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[16, 34, 144, 147, 81, 139],⟨areaIndex (3,5,7),false,(322459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[17, 35, 145, 148, 18, 16],⟨areaIndex (4,7,9),false,(35973/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[19, 133, 10, 148, 125, 123],⟨areaIndex (1,2,8),false,(30589/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[20, 134, 11, 149, 27, 57],⟨areaIndex (1,4,8),true,(76073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[21, 135, 12, 150, 26, 138],⟨areaIndex (4,5,8),true,(11627/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 38, 146, 149, 19, 52],⟨areaIndex (1,2,7),true,(94087/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(94087/1000000)⟩, ⟨areaIndex (4,5,8),true,(11627/125000)⟩, ⟨areaIndex (1,4,8),true,(76073/500000)⟩,
   ⟨areaIndex (1,2,8),false,(30589/50000)⟩, ⟨areaIndex (4,7,9),false,(35973/62500)⟩, ⟨areaIndex (3,5,7),false,(322459/500000)⟩,
   ⟨areaIndex (3,4,7),false,(7898/15625)⟩, ⟨areaIndex (2,3,7),true,(68929/500000)⟩, ⟨areaIndex (2,5,8),false,(595247/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(1567/12500)⟩, ⟨areaIndex (0,7,8),true,(64747/500000)⟩, ⟨areaIndex (0,5,7),true,(417/3125)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[91, 34, 146, 150, 186, 184, 58],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 140, 18, 145, 33, 174, 12],⟨areaIndex (0,5,8),true,(14367/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 41, 19, 145, 61, 9],⟨areaIndex (2,3,8),true,(124867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[7, 16, 140, 142, 188, 2, 61],⟨areaIndex (0,1,8),true,(35247/250000)⟩⟩,
   .support 54 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [64, 138] ⟨areaIndex (0,4,9),true,(173557/500000)⟩, .regular ⟨.polynomial 32,[21, 144],⟨areaIndex (1,4,9),true,(704111/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[153, 23],⟨areaIndex (2,3,5),true,(697141/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 177, 166],⟨areaIndex (0,1,9),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 35,[188, 20, 161],⟨areaIndex (0,2,4),true,(174269/500000)⟩⟩, .regular ⟨.polynomial 36,[189, 19, 156],⟨areaIndex (0,2,8),true,(157747/500000)⟩⟩,
   .regular ⟨.polynomial 37,[185, 8, 153],⟨areaIndex (0,3,5),true,(32967/100000)⟩⟩, .regular ⟨.polynomial 38,[11, 48, 164],⟨areaIndex (1,2,4),true,(350167/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(350167/1000000)⟩, ⟨areaIndex (0,3,5),true,(32967/100000)⟩, ⟨areaIndex (0,2,8),true,(157747/500000)⟩,
   ⟨areaIndex (0,2,4),true,(174269/500000)⟩, ⟨areaIndex (0,1,9),true,(153043/500000)⟩, ⟨areaIndex (2,3,5),true,(697141/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(704111/1000000)⟩, ⟨areaIndex (0,4,9),true,(173557/500000)⟩, ⟨areaIndex (0,1,8),true,(35247/250000)⟩,
   ⟨areaIndex (2,3,8),true,(124867/1000000)⟩, ⟨areaIndex (0,5,8),true,(14367/100000)⟩, ⟨areaIndex (0,1,7),true,(60043/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 39,[12, 28, 159],⟨areaIndex (1,2,8),true,(72837/250000)⟩⟩, .regular ⟨.polynomial 40,[48, 15, 157],⟨areaIndex (1,3,4),true,(72509/200000)⟩⟩,
   .regular ⟨.polynomial 41,[177, 173, 23],⟨areaIndex (1,3,9),true,(973/3125)⟩⟩, .regular ⟨.polynomial 42,[12, 167, 159],⟨areaIndex (2,3,4),true,(310867/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[168, 30, 153],⟨areaIndex (2,4,9),true,(328837/1000000)⟩⟩, .regular ⟨.polynomial 45,[161, 34, 156],⟨areaIndex (3,4,7),true,(283291/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[19, 155, 154],⟨areaIndex (4,5,9),true,(34877/125000)⟩⟩, .regular ⟨.polynomial 46,[158, 156, 32],⟨areaIndex (4,7,9),true,(61519/200000)⟩⟩,
   .regular ⟨.polynomial 2,[204, 5, 12, 184, 143],⟨areaIndex (0,1,3),true,(225517/1000000)⟩⟩, .regular ⟨.polynomial 56,[41, 168, 8, 171, 29],⟨areaIndex (1,2,7),true,(95361/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 172, 15, 175, 44],⟨areaIndex (2,3,7),true,(34633/250000)⟩⟩, .regular ⟨.polynomial 47,[16, 40, 0, 166, 28],⟨areaIndex (2,3,8),true,(62573/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(62573/500000)⟩, ⟨areaIndex (2,3,7),true,(34633/250000)⟩, ⟨areaIndex (1,2,7),true,(95361/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(225517/1000000)⟩, ⟨areaIndex (4,7,9),true,(61519/200000)⟩, ⟨areaIndex (4,5,9),true,(34877/125000)⟩,
   ⟨areaIndex (3,4,7),true,(283291/1000000)⟩, ⟨areaIndex (2,4,9),true,(328837/1000000)⟩, ⟨areaIndex (2,3,4),true,(310867/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(973/3125)⟩, ⟨areaIndex (1,3,4),true,(72509/200000)⟩, ⟨areaIndex (1,2,8),true,(72837/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 6,[12, 161, 18, 176, 47],⟨areaIndex (1,4,8),true,(38333/250000)⟩⟩, .regular ⟨.polynomial 57,[53, 162, 177, 6, 48],⟨areaIndex (4,5,8),true,(46509/500000)⟩⟩,
   .regular ⟨.polynomial 48,[210, 19, 15, 46, 152],⟨areaIndex (0,2,5),true,(171717/1000000)⟩⟩, .regular ⟨.polynomial 9,[55, 190, 177, 13, 180, 191, 157],⟨areaIndex (4,5,7),true,(178261/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[178, 63, 175, 192, 55, 191, 158],⟨areaIndex (5,7,8),true,(5627/40000)⟩⟩, .regular ⟨.polynomial 49,[18, 181, 172, 20, 204, 57, 47],⟨areaIndex (0,5,8),true,(37769/250000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 3, 200, 58, 25, 180, 121],⟨areaIndex (0,4,7),true,(82269/500000)⟩⟩, .regular ⟨.polynomial 50,[17, 181, 13, 51, 194, 59, 118],⟨areaIndex (1,4,7),true,(21723/125000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 175, 184, 21, 22, 177, 119],⟨areaIndex (0,4,8),true,(10189/100000)⟩⟩, .regular ⟨.polynomial 12,[218, 174, 27, 208, 25, 177, 164],⟨areaIndex (1,3,8),true,(118477/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[198, 204, 23, 193, 218, 43, 59],⟨areaIndex (5,7,9),true,(13811/100000)⟩⟩, .regular ⟨.polynomial 59,[215, 4, 188],⟨areaIndex (0,2,4),true,(175269/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(175269/500000)⟩, ⟨areaIndex (5,7,9),true,(13811/100000)⟩, ⟨areaIndex (1,3,8),true,(118477/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(10189/100000)⟩, ⟨areaIndex (1,4,7),true,(21723/125000)⟩, ⟨areaIndex (0,4,7),true,(82269/500000)⟩,
   ⟨areaIndex (0,5,8),true,(37769/250000)⟩, ⟨areaIndex (5,7,8),true,(5627/40000)⟩, ⟨areaIndex (4,5,7),true,(178261/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(171717/1000000)⟩, ⟨areaIndex (4,5,8),true,(46509/500000)⟩, ⟨areaIndex (1,4,8),true,(38333/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 52,[211, 3, 180],⟨areaIndex (0,3,4),true,(28789/100000)⟩⟩, .regular ⟨.polynomial 53,[212, 7, 180],⟨areaIndex (0,3,5),true,(84269/250000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 201, 15],⟨areaIndex (1,2,3),true,(326893/1000000)⟩⟩, .regular ⟨.polynomial 16,[17, 7, 192],⟨areaIndex (1,2,4),true,(72429/200000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 56, 187],⟨areaIndex (1,2,8),true,(146311/500000)⟩⟩, .regular ⟨.polynomial 20,[17, 193, 185],⟨areaIndex (2,3,4),true,(155573/500000)⟩⟩,
   .regular ⟨.polynomial 21,[195, 192, 14],⟨areaIndex (2,4,5),true,(364261/1000000)⟩⟩, .regular ⟨.polynomial 23,[193, 190, 14],⟨areaIndex (2,5,8),true,(13067/40000)⟩⟩,
   .regular ⟨.polynomial 24,[194, 190, 9],⟨areaIndex (2,5,9),true,(32411/100000)⟩⟩, .regular ⟨.polynomial 61,[19, 182, 181],⟨areaIndex (4,5,9),true,(139509/500000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (0,1,3),false,(71211/100000)⟩⟩, .regular ⟨.polynomial 25,[26],⟨areaIndex (0,3,4),false,(774483/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(774483/1000000)⟩, ⟨areaIndex (0,1,3),false,(71211/100000)⟩, ⟨areaIndex (4,5,9),true,(139509/500000)⟩,
   ⟨areaIndex (2,5,9),true,(32411/100000)⟩, ⟨areaIndex (2,5,8),true,(13067/40000)⟩, ⟨areaIndex (2,4,5),true,(364261/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(155573/500000)⟩, ⟨areaIndex (1,2,8),true,(146311/500000)⟩, ⟨areaIndex (1,2,4),true,(72429/200000)⟩,
   ⟨areaIndex (1,2,3),true,(326893/1000000)⟩, ⟨areaIndex (0,3,5),true,(84269/250000)⟩, ⟨areaIndex (0,3,4),true,(28789/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,9),false,(635739/1000000)⟩⟩, .regular ⟨.polynomial 26,[32],⟨areaIndex (2,4,5),false,(671163/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,5,9),false,(360491/500000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (4,5,9),false,(67589/100000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (1,2,5),true,(326893/1000000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(635739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[187, 200, 224, 234, 229, 30, 195],⟨areaIndex (3,7,8),true,(48949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 199, 22, 230, 54, 218, 23],⟨areaIndex (1,7,8),true,(105953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 200, 23, 231, 48, 41, 50],⟨areaIndex (1,8,9),true,(177287/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 201, 24, 232, 235, 212, 40],⟨areaIndex (2,8,9),true,(71827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 202, 25, 233, 228, 67, 38],⟨areaIndex (7,8,9),true,(4921/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[189, 36, 222, 37, 244, 23, 22],⟨areaIndex (0,4,7),true,(164713/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(164713/1000000)⟩, ⟨areaIndex (7,8,9),true,(4921/40000)⟩, ⟨areaIndex (2,8,9),true,(71827/500000)⟩,
   ⟨areaIndex (1,8,9),true,(177287/500000)⟩, ⟨areaIndex (1,7,8),true,(105953/1000000)⟩, ⟨areaIndex (3,7,8),true,(48949/500000)⟩,
   ⟨areaIndex (2,3,4),false,(635739/1000000)⟩, ⟨areaIndex (1,2,5),true,(326893/1000000)⟩, ⟨areaIndex (4,5,9),false,(67589/100000)⟩,
   ⟨areaIndex (2,5,9),false,(360491/500000)⟩, ⟨areaIndex (2,4,5),false,(671163/1000000)⟩, ⟨areaIndex (2,4,9),false,(635739/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[190, 37, 223, 38, 56, 50, 235],⟨areaIndex (0,7,8),true,(66197/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[64, 208, 5, 39, 46, 216, 202],⟨areaIndex (3,7,9),true,(63097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[186, 199, 5, 37, 9, 12, 11],⟨areaIndex (2,5,8),false,(148007/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 35, 213, 216, 21, 56],⟨areaIndex (2,3,7),true,(139713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 36, 214, 217, 151, 209],⟨areaIndex (3,5,7),false,(160689/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[15, 37, 215, 218, 16, 13],⟨areaIndex (4,7,9),false,(571571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[17, 203, 8, 218, 195, 193],⟨areaIndex (1,2,8),false,(610833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[18, 204, 9, 219, 27, 61],⟨areaIndex (1,4,8),true,(77989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[19, 205, 10, 220, 25, 22],⟨areaIndex (4,5,8),true,(47051/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 40, 216, 219, 16, 28],⟨areaIndex (1,2,7),true,(97317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[19, 35, 216, 220, 256, 254, 62],⟨areaIndex (0,1,7),true,(60243/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 42, 16, 214, 64, 7],⟨areaIndex (2,3,8),true,(31599/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(31599/250000)⟩, ⟨areaIndex (0,1,7),true,(60243/500000)⟩, ⟨areaIndex (1,2,7),true,(97317/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(47051/500000)⟩, ⟨areaIndex (1,4,8),true,(77989/500000)⟩, ⟨areaIndex (1,2,8),false,(610833/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(571571/1000000)⟩, ⟨areaIndex (3,5,7),false,(160689/250000)⟩, ⟨areaIndex (2,3,7),true,(139713/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(148007/250000)⟩, ⟨areaIndex (3,7,9),true,(63097/500000)⟩, ⟨areaIndex (0,7,8),true,(66197/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 13, 209, 211, 257, 1, 64],⟨areaIndex (0,1,8),true,(141793/1000000)⟩⟩, .support 54 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [67, 207] ⟨areaIndex (0,4,9),true,(70127/200000)⟩,
   .regular ⟨.polynomial 32,[18, 213],⟨areaIndex (1,4,9),true,(705803/1000000)⟩⟩, .regular ⟨.polynomial 33,[222, 20],⟨areaIndex (2,3,5),true,(174437/250000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 246, 235],⟨areaIndex (0,1,9),true,(153243/500000)⟩⟩, .regular ⟨.polynomial 35,[257, 17, 230],⟨areaIndex (0,2,4),true,(350713/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[258, 17, 225],⟨areaIndex (0,2,8),true,(159197/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 47, 232],⟨areaIndex (1,2,4),true,(364101/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 24, 227],⟨areaIndex (1,2,8),true,(29627/100000)⟩⟩, .regular ⟨.polynomial 40,[47, 13, 225],⟨areaIndex (1,3,4),true,(73491/200000)⟩⟩,
   .regular ⟨.polynomial 41,[245, 241, 20],⟨areaIndex (1,3,9),true,(156097/500000)⟩⟩, .regular ⟨.polynomial 42,[11, 235, 227],⟨areaIndex (2,3,4),true,(78099/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(78099/250000)⟩, ⟨areaIndex (1,3,9),true,(156097/500000)⟩, ⟨areaIndex (1,3,4),true,(73491/200000)⟩,
   ⟨areaIndex (1,2,8),true,(29627/100000)⟩, ⟨areaIndex (1,2,4),true,(364101/1000000)⟩, ⟨areaIndex (0,2,8),true,(159197/500000)⟩,
   ⟨areaIndex (0,2,4),true,(350713/1000000)⟩, ⟨areaIndex (0,1,9),true,(153243/500000)⟩, ⟨areaIndex (2,3,5),true,(174437/250000)⟩,
   ⟨areaIndex (1,4,9),true,(705803/1000000)⟩, ⟨areaIndex (0,4,9),true,(70127/200000)⟩, ⟨areaIndex (0,1,8),true,(141793/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 44,[236, 26, 221],⟨areaIndex (2,4,9),true,(164827/500000)⟩⟩, .regular ⟨.polynomial 45,[229, 30, 224],⟨areaIndex (3,4,7),true,(141949/500000)⟩⟩,
   .regular ⟨.polynomial 55,[17, 223, 222],⟨areaIndex (4,5,9),true,(140051/500000)⟩⟩, .regular ⟨.polynomial 46,[226, 224, 28],⟨areaIndex (4,7,9),true,(12361/40000)⟩⟩,
   .regular ⟨.polynomial 2,[272, 5, 11, 252, 211],⟨areaIndex (0,1,3),true,(112927/500000)⟩⟩, .regular ⟨.polynomial 56,[36, 236, 8, 239, 26],⟨areaIndex (1,2,7),true,(9789/100000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 240, 14, 243, 40],⟨areaIndex (2,3,7),true,(139971/1000000)⟩⟩, .regular ⟨.polynomial 47,[15, 36, 0, 234, 26],⟨areaIndex (2,3,8),true,(63263/500000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 229, 17, 244, 43],⟨areaIndex (1,4,8),true,(4891/31250)⟩⟩, .regular ⟨.polynomial 57,[50, 230, 245, 6, 44],⟨areaIndex (4,5,8),true,(94261/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[278, 18, 56, 41, 220],⟨areaIndex (0,2,5),true,(176843/1000000)⟩⟩, .regular ⟨.polynomial 9,[52, 258, 245, 13, 248, 259, 225],⟨areaIndex (4,5,7),true,(22427/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(22427/125000)⟩, ⟨areaIndex (0,2,5),true,(176843/1000000)⟩, ⟨areaIndex (4,5,8),true,(94261/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(4891/31250)⟩, ⟨areaIndex (2,3,8),true,(63263/500000)⟩, ⟨areaIndex (2,3,7),true,(139971/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(9789/100000)⟩, ⟨areaIndex (0,1,3),true,(112927/500000)⟩, ⟨areaIndex (4,7,9),true,(12361/40000)⟩,
   ⟨areaIndex (4,5,9),true,(140051/500000)⟩, ⟨areaIndex (3,4,7),true,(141949/500000)⟩, ⟨areaIndex (2,4,9),true,(164827/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 10,[246, 62, 243, 260, 52, 259, 226],⟨areaIndex (5,7,8),true,(28203/200000)⟩⟩, .regular ⟨.polynomial 49,[59, 249, 240, 19, 272, 54, 43],⟨areaIndex (0,5,8),true,(1539/10000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 3, 268, 55, 24, 248, 47],⟨areaIndex (0,4,7),true,(42003/250000)⟩⟩, .regular ⟨.polynomial 50,[17, 249, 13, 46, 262, 56, 186],⟨areaIndex (1,4,7),true,(177347/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[22, 243, 252, 62, 21, 245, 187],⟨areaIndex (0,4,8),true,(103169/1000000)⟩⟩, .regular ⟨.polynomial 12,[286, 242, 26, 276, 24, 245, 232],⟨areaIndex (1,3,8),true,(118699/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[266, 272, 64, 261, 286, 40, 55],⟨areaIndex (5,7,9),true,(27959/200000)⟩⟩, .regular ⟨.polynomial 59,[283, 4, 256],⟨areaIndex (0,2,4),true,(88503/250000)⟩⟩,
   .regular ⟨.polynomial 52,[279, 3, 248],⟨areaIndex (0,3,4),true,(289169/1000000)⟩⟩, .regular ⟨.polynomial 53,[280, 7, 248],⟨areaIndex (0,3,5),true,(3399/10000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 269, 15],⟨areaIndex (1,2,3),true,(330861/1000000)⟩⟩, .regular ⟨.polynomial 16,[17, 7, 260],⟨areaIndex (1,2,4),true,(368237/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(368237/1000000)⟩, ⟨areaIndex (1,2,3),true,(330861/1000000)⟩, ⟨areaIndex (0,3,5),true,(3399/10000)⟩,
   ⟨areaIndex (0,3,4),true,(289169/1000000)⟩, ⟨areaIndex (0,2,4),true,(88503/250000)⟩, ⟨areaIndex (5,7,9),true,(27959/200000)⟩,
   ⟨areaIndex (1,3,8),true,(118699/1000000)⟩, ⟨areaIndex (0,4,8),true,(103169/1000000)⟩, ⟨areaIndex (1,4,7),true,(177347/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(42003/250000)⟩, ⟨areaIndex (0,5,8),true,(1539/10000)⟩, ⟨areaIndex (5,7,8),true,(28203/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 60,[18, 52, 255],⟨areaIndex (1,2,8),true,(296843/1000000)⟩⟩, .regular ⟨.polynomial 20,[17, 261, 253],⟨areaIndex (2,3,4),true,(156263/500000)⟩⟩,
   .regular ⟨.polynomial 21,[263, 260, 14],⟨areaIndex (2,4,5),true,(45677/125000)⟩⟩, .regular ⟨.polynomial 23,[261, 258, 14],⟨areaIndex (2,5,8),true,(65403/200000)⟩⟩,
   .regular ⟨.polynomial 24,[262, 258, 9],⟨areaIndex (2,5,9),true,(65159/200000)⟩⟩, .regular ⟨.polynomial 61,[19, 250, 249],⟨areaIndex (4,5,9),true,(280261/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (0,1,3),false,(710831/1000000)⟩⟩, .regular ⟨.polynomial 25,[26],⟨areaIndex (0,3,4),false,(387073/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,9),false,(79323/125000)⟩⟩, .regular ⟨.polynomial 26,[32],⟨areaIndex (2,4,5),false,(335173/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,5,9),false,(719739/1000000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (4,5,9),false,(134841/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(134841/200000)⟩, ⟨areaIndex (2,5,9),false,(719739/1000000)⟩, ⟨areaIndex (2,4,5),false,(335173/500000)⟩,
   ⟨areaIndex (2,4,9),false,(79323/125000)⟩, ⟨areaIndex (0,3,4),false,(387073/500000)⟩, ⟨areaIndex (0,1,3),false,(710831/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(280261/1000000)⟩, ⟨areaIndex (2,5,9),true,(65159/200000)⟩, ⟨areaIndex (2,5,8),true,(65403/200000)⟩,
   ⟨areaIndex (2,4,5),true,(45677/125000)⟩, ⟨areaIndex (2,3,4),true,(156263/500000)⟩, ⟨areaIndex (1,2,8),true,(296843/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[13],⟨areaIndex (1,2,5),true,(330861/1000000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(79323/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[255, 268, 292, 302, 297, 30, 263],⟨areaIndex (3,7,8),true,(24527/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 267, 22, 298, 52, 286, 23],⟨areaIndex (1,7,8),true,(53217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 268, 23, 299, 47, 41, 49],⟨areaIndex (1,8,9),true,(355217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 269, 24, 300, 303, 280, 40],⟨areaIndex (2,8,9),true,(71887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 270, 25, 301, 296, 64, 38],⟨areaIndex (7,8,9),true,(987/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[257, 36, 290, 37, 54, 48, 302],⟨areaIndex (0,7,8),true,(26609/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[61, 275, 4, 38, 45, 283, 269],⟨areaIndex (3,7,9),true,(31593/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[253, 266, 4, 36, 8, 11, 10],⟨areaIndex (2,5,8),false,(118127/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 34, 280, 283, 20, 54],⟨areaIndex (2,3,7),true,(140159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 35, 281, 284, 218, 276],⟨areaIndex (3,5,7),false,(321217/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(321217/500000)⟩, ⟨areaIndex (2,3,7),true,(140159/1000000)⟩, ⟨areaIndex (2,5,8),false,(118127/200000)⟩,
   ⟨areaIndex (3,7,9),true,(31593/250000)⟩, ⟨areaIndex (0,7,8),true,(26609/200000)⟩, ⟨areaIndex (7,8,9),true,(987/8000)⟩,
   ⟨areaIndex (2,8,9),true,(71887/500000)⟩, ⟨areaIndex (1,8,9),true,(355217/1000000)⟩, ⟨areaIndex (1,7,8),true,(53217/500000)⟩,
   ⟨areaIndex (3,7,8),true,(24527/250000)⟩, ⟨areaIndex (2,3,4),false,(79323/125000)⟩, ⟨areaIndex (1,2,5),true,(330861/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[14, 36, 282, 285, 15, 12],⟨areaIndex (4,7,9),false,(285033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[16, 270, 7, 285, 262, 260],⟨areaIndex (1,2,8),false,(122107/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[17, 271, 8, 286, 26, 59],⟨areaIndex (1,4,8),true,(157403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[18, 272, 9, 287, 24, 21],⟨areaIndex (4,5,8),true,(757/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 39, 283, 286, 15, 27],⟨areaIndex (1,2,7),true,(24709/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 34, 283, 287, 323, 321, 60],⟨areaIndex (0,1,7),true,(24117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 41, 15, 281, 62, 7],⟨areaIndex (2,3,8),true,(31711/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 12, 276, 278, 324, 1, 62],⟨areaIndex (0,1,8),true,(28393/200000)⟩⟩,
   .support 54 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [65, 274] ⟨areaIndex (0,4,9),true,(175739/500000)⟩, .regular ⟨.polynomial 32,[17, 280],⟨areaIndex (1,4,9),true,(176571/250000)⟩⟩,
   .regular ⟨.polynomial 33,[289, 19],⟨areaIndex (2,3,5),true,(348979/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 313, 302],⟨areaIndex (0,1,9),true,(61317/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(61317/200000)⟩, ⟨areaIndex (2,3,5),true,(348979/500000)⟩, ⟨areaIndex (1,4,9),true,(176571/250000)⟩,
   ⟨areaIndex (0,4,9),true,(175739/500000)⟩, ⟨areaIndex (0,1,8),true,(28393/200000)⟩, ⟨areaIndex (2,3,8),true,(31711/250000)⟩,
   ⟨areaIndex (0,1,7),true,(24117/200000)⟩, ⟨areaIndex (1,2,7),true,(24709/250000)⟩, ⟨areaIndex (4,5,8),true,(757/8000)⟩,
   ⟨areaIndex (1,4,8),true,(157403/1000000)⟩, ⟨areaIndex (1,2,8),false,(122107/200000)⟩, ⟨areaIndex (4,7,9),false,(285033/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[324, 16, 291],⟨areaIndex (0,2,8),true,(63809/200000)⟩⟩, .regular ⟨.polynomial 38,[8, 45, 298],⟨areaIndex (1,2,4),true,(369183/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 22, 293],⟨areaIndex (1,2,8),true,(29827/100000)⟩⟩, .regular ⟨.polynomial 40,[45, 12, 291],⟨areaIndex (1,3,4),true,(184551/500000)⟩⟩,
   .regular ⟨.polynomial 41,[311, 307, 19],⟨areaIndex (1,3,9),true,(78093/250000)⟩⟩, .regular ⟨.polynomial 42,[10, 301, 293],⟨areaIndex (2,3,4),true,(78211/250000)⟩⟩,
   .regular ⟨.polynomial 44,[302, 24, 287],⟨areaIndex (2,4,9),true,(164887/500000)⟩⟩, .regular ⟨.polynomial 45,[295, 28, 290],⟨areaIndex (3,4,7),true,(71027/250000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 289, 288],⟨areaIndex (4,5,9),true,(449/1600)⟩⟩, .regular ⟨.polynomial 46,[292, 290, 26],⟨areaIndex (4,7,9),true,(99/320)⟩⟩,
   .regular ⟨.polynomial 2,[338, 5, 10, 318, 277],⟨areaIndex (0,1,3),true,(112967/500000)⟩⟩, .regular ⟨.polynomial 56,[34, 302, 8, 305, 25],⟨areaIndex (1,2,7),true,(99061/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(99061/1000000)⟩, ⟨areaIndex (0,1,3),true,(112967/500000)⟩, ⟨areaIndex (4,7,9),true,(99/320)⟩,
   ⟨areaIndex (4,5,9),true,(449/1600)⟩, ⟨areaIndex (3,4,7),true,(71027/250000)⟩, ⟨areaIndex (2,4,9),true,(164887/500000)⟩,
   ⟨areaIndex (2,3,4),true,(78211/250000)⟩, ⟨areaIndex (1,3,9),true,(78093/250000)⟩, ⟨areaIndex (1,3,4),true,(184551/500000)⟩,
   ⟨areaIndex (1,2,8),true,(29827/100000)⟩, ⟨areaIndex (1,2,4),true,(369183/1000000)⟩, ⟨areaIndex (0,2,8),true,(63809/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 4,[6, 306, 13, 309, 38],⟨areaIndex (2,3,7),true,(17529/125000)⟩⟩, .regular ⟨.polynomial 47,[14, 34, 0, 300, 25],⟨areaIndex (2,3,8),true,(126887/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 295, 16, 310, 41],⟨areaIndex (1,4,8),true,(39403/250000)⟩⟩, .regular ⟨.polynomial 57,[48, 296, 311, 6, 42],⟨areaIndex (4,5,8),true,(94679/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[344, 17, 54, 39, 286],⟨areaIndex (0,2,5),true,(179157/1000000)⟩⟩, .regular ⟨.polynomial 9,[50, 324, 311, 13, 314, 325, 291],⟨areaIndex (4,5,7),true,(179791/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[312, 60, 309, 326, 50, 325, 292],⟨areaIndex (5,7,8),true,(14109/100000)⟩⟩, .regular ⟨.polynomial 49,[57, 315, 306, 59, 338, 52, 41],⟨areaIndex (0,5,8),true,(155247/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 3, 334, 53, 23, 314, 45],⟨areaIndex (0,4,7),true,(169641/1000000)⟩⟩, .regular ⟨.polynomial 50,[17, 315, 13, 44, 328, 54, 252],⟨areaIndex (1,4,7),true,(178953/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[62, 309, 318, 60, 21, 311, 253],⟨areaIndex (0,4,8),true,(12983/125000)⟩⟩, .regular ⟨.polynomial 12,[352, 308, 25, 342, 23, 311, 298],⟨areaIndex (1,3,8),true,(2969/25000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(2969/25000)⟩, ⟨areaIndex (0,4,8),true,(12983/125000)⟩, ⟨areaIndex (1,4,7),true,(178953/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(169641/1000000)⟩, ⟨areaIndex (0,5,8),true,(155247/1000000)⟩, ⟨areaIndex (5,7,8),true,(14109/100000)⟩,
   ⟨areaIndex (4,5,7),true,(179791/1000000)⟩, ⟨areaIndex (0,2,5),true,(179157/1000000)⟩, ⟨areaIndex (4,5,8),true,(94679/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(39403/250000)⟩, ⟨areaIndex (2,3,8),true,(126887/1000000)⟩, ⟨areaIndex (2,3,7),true,(17529/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 13,[332, 338, 62, 327, 352, 39, 53],⟨areaIndex (5,7,9),true,(140439/1000000)⟩⟩, .regular ⟨.polynomial 59,[349, 4, 322],⟨areaIndex (0,2,4),true,(355641/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[345, 3, 314],⟨areaIndex (0,3,4),true,(36233/125000)⟩⟩, .regular ⟨.polynomial 53,[346, 7, 314],⟨areaIndex (0,3,5),true,(341247/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 335, 15],⟨areaIndex (1,2,3),true,(332293/1000000)⟩⟩, .regular ⟨.polynomial 16,[17, 7, 326],⟨areaIndex (1,2,4),true,(185507/500000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 50, 321],⟨areaIndex (1,2,8),true,(59699/200000)⟩⟩, .regular ⟨.polynomial 20,[17, 327, 319],⟨areaIndex (2,3,4),true,(312887/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[329, 326, 14],⟨areaIndex (2,4,5),true,(365791/1000000)⟩⟩, .regular ⟨.polynomial 23,[327, 324, 14],⟨areaIndex (2,5,8),true,(32709/100000)⟩⟩,
   .regular ⟨.polynomial 24,[328, 324, 9],⟨areaIndex (2,5,9),true,(326439/1000000)⟩⟩, .regular ⟨.polynomial 61,[19, 316, 315],⟨areaIndex (4,5,9),true,(280679/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(280679/1000000)⟩, ⟨areaIndex (2,5,9),true,(326439/1000000)⟩, ⟨areaIndex (2,5,8),true,(32709/100000)⟩,
   ⟨areaIndex (2,4,5),true,(365791/1000000)⟩, ⟨areaIndex (2,3,4),true,(312887/1000000)⟩, ⟨areaIndex (1,2,8),true,(59699/200000)⟩,
   ⟨areaIndex (1,2,4),true,(185507/500000)⟩, ⟨areaIndex (1,2,3),true,(332293/1000000)⟩, ⟨areaIndex (0,3,5),true,(341247/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(36233/125000)⟩, ⟨areaIndex (0,2,4),true,(355641/1000000)⟩, ⟨areaIndex (5,7,9),true,(140439/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 25,[9],⟨areaIndex (0,1,3),false,(88767/125000)⟩⟩, .regular ⟨.polynomial 25,[26],⟨areaIndex (0,3,4),false,(387033/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,9),false,(634209/1000000)⟩⟩, .regular ⟨.polynomial 26,[32],⟨areaIndex (2,4,5),false,(335113/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,5,9),false,(719321/1000000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (4,5,9),false,(673561/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (1,2,5),true,(332293/1000000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(634209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[321, 334, 358, 368, 363, 30, 329],⟨areaIndex (3,7,8),true,(98163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 333, 22, 364, 51, 352, 23],⟨areaIndex (1,7,8),true,(1333/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 334, 23, 365, 46, 41, 48],⟨areaIndex (1,8,9),true,(355383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 335, 24, 366, 369, 346, 40],⟨areaIndex (2,8,9),true,(71897/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(71897/500000)⟩, ⟨areaIndex (1,8,9),true,(355383/1000000)⟩, ⟨areaIndex (1,7,8),true,(1333/12500)⟩,
   ⟨areaIndex (3,7,8),true,(98163/1000000)⟩, ⟨areaIndex (2,3,4),false,(634209/1000000)⟩, ⟨areaIndex (1,2,5),true,(332293/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(673561/1000000)⟩, ⟨areaIndex (2,5,9),false,(719321/1000000)⟩, ⟨areaIndex (2,4,5),false,(335113/500000)⟩,
   ⟨areaIndex (2,4,9),false,(634209/1000000)⟩, ⟨areaIndex (0,3,4),false,(387033/500000)⟩, ⟨areaIndex (0,1,3),false,(88767/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 336, 25, 367, 362, 63, 38],⟨areaIndex (7,8,9),true,(61737/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[323, 36, 356, 37, 53, 48, 368],⟨areaIndex (0,7,8),true,(26637/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[60, 341, 4, 38, 45, 349, 335],⟨areaIndex (3,7,9),true,(25283/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[319, 332, 4, 36, 8, 11, 10],⟨areaIndex (2,5,8),false,(590221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 34, 346, 349, 20, 53],⟨areaIndex (2,3,7),true,(17533/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 35, 347, 350, 284, 342],⟨areaIndex (3,5,7),false,(642387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[14, 36, 348, 351, 15, 12],⟨areaIndex (4,7,9),false,(284771/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[16, 336, 7, 351, 328, 326],⟨areaIndex (1,2,8),false,(305219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[17, 337, 8, 352, 26, 58],⟨areaIndex (1,4,8),true,(78987/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[18, 338, 9, 353, 24, 21],⟨areaIndex (4,5,8),true,(94797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 39, 349, 352, 15, 27],⟨areaIndex (1,2,7),true,(1553/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 34, 349, 353, 389, 387, 59],⟨areaIndex (0,1,7),true,(60307/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(60307/500000)⟩, ⟨areaIndex (1,2,7),true,(1553/15625)⟩, ⟨areaIndex (4,5,8),true,(94797/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(78987/500000)⟩, ⟨areaIndex (1,2,8),false,(305219/500000)⟩, ⟨areaIndex (4,7,9),false,(284771/500000)⟩,
   ⟨areaIndex (3,5,7),false,(642387/1000000)⟩, ⟨areaIndex (2,3,7),true,(17533/125000)⟩, ⟨areaIndex (2,5,8),false,(590221/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(25283/200000)⟩, ⟨areaIndex (0,7,8),true,(26637/200000)⟩, ⟨areaIndex (7,8,9),true,(61737/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 41, 15, 347, 61, 7],⟨areaIndex (2,3,8),true,(126961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 12, 342, 344, 390, 1, 61],⟨areaIndex (0,1,8),true,(71009/500000)⟩⟩,
   .support 54 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [64, 340] ⟨areaIndex (0,4,9),true,(175859/500000)⟩, .regular ⟨.polynomial 32,[17, 346],⟨areaIndex (1,4,9),true,(70649/100000)⟩⟩,
   .regular ⟨.polynomial 33,[355, 19],⟨areaIndex (2,3,5),true,(698013/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 379, 368],⟨areaIndex (0,1,9),true,(153307/500000)⟩⟩,
   .regular ⟨.polynomial 36,[390, 16, 357],⟨areaIndex (0,2,8),true,(63837/200000)⟩⟩, .regular ⟨.polynomial 38,[8, 45, 364],⟨areaIndex (1,2,4),true,(74269/200000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 22, 359],⟨areaIndex (1,2,8),true,(37379/125000)⟩⟩, .regular ⟨.polynomial 40,[45, 12, 357],⟨areaIndex (1,3,4),true,(184867/500000)⟩⟩,
   .regular ⟨.polynomial 41,[377, 373, 19],⟨areaIndex (1,3,9),true,(62483/200000)⟩⟩, .regular ⟨.polynomial 42,[10, 367, 359],⟨areaIndex (2,3,4),true,(312961/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(312961/1000000)⟩, ⟨areaIndex (1,3,9),true,(62483/200000)⟩, ⟨areaIndex (1,3,4),true,(184867/500000)⟩,
   ⟨areaIndex (1,2,8),true,(37379/125000)⟩, ⟨areaIndex (1,2,4),true,(74269/200000)⟩, ⟨areaIndex (0,2,8),true,(63837/200000)⟩,
   ⟨areaIndex (0,1,9),true,(153307/500000)⟩, ⟨areaIndex (2,3,5),true,(698013/1000000)⟩, ⟨areaIndex (1,4,9),true,(70649/100000)⟩,
   ⟨areaIndex (0,4,9),true,(175859/500000)⟩, ⟨areaIndex (0,1,8),true,(71009/500000)⟩, ⟨areaIndex (2,3,8),true,(126961/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 44,[368, 24, 353],⟨areaIndex (2,4,9),true,(164897/500000)⟩⟩, .regular ⟨.polynomial 45,[361, 28, 356],⟨areaIndex (3,4,7),true,(284163/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 355, 354],⟨areaIndex (4,5,9),true,(280797/1000000)⟩⟩, .regular ⟨.polynomial 46,[358, 356, 26],⟨areaIndex (4,7,9),true,(154737/500000)⟩⟩,
   .regular ⟨.polynomial 2,[404, 5, 10, 384, 343],⟨areaIndex (0,1,3),true,(225957/1000000)⟩⟩, .regular ⟨.polynomial 56,[34, 368, 8, 371, 25],⟨areaIndex (1,2,7),true,(24869/250000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 372, 13, 375, 38],⟨areaIndex (2,3,7),true,(140281/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 34, 0, 366, 25],⟨areaIndex (2,3,8),true,(31743/250000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 361, 16, 376, 41],⟨areaIndex (1,4,8),true,(158053/1000000)⟩⟩, .regular ⟨.polynomial 57,[48, 362, 377, 6, 42],⟨areaIndex (4,5,8),true,(18963/200000)⟩⟩,
   .regular ⟨.polynomial 48,[410, 17, 54, 39, 352],⟨areaIndex (0,2,5),true,(90053/500000)⟩⟩, .regular ⟨.polynomial 9,[50, 390, 377, 13, 380, 391, 357],⟨areaIndex (4,5,7),true,(89963/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(89963/500000)⟩, ⟨areaIndex (0,2,5),true,(90053/500000)⟩, ⟨areaIndex (4,5,8),true,(18963/200000)⟩,
   ⟨areaIndex (1,4,8),true,(158053/1000000)⟩, ⟨areaIndex (2,3,8),true,(31743/250000)⟩, ⟨areaIndex (2,3,7),true,(140281/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(24869/250000)⟩, ⟨areaIndex (0,1,3),true,(225957/1000000)⟩, ⟨areaIndex (4,7,9),true,(154737/500000)⟩,
   ⟨areaIndex (4,5,9),true,(280797/1000000)⟩, ⟨areaIndex (3,4,7),true,(284163/1000000)⟩, ⟨areaIndex (2,4,9),true,(164897/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 10,[378, 60, 375, 392, 50, 391, 358],⟨areaIndex (5,7,8),true,(35277/250000)⟩⟩, .regular ⟨.polynomial 49,[57, 381, 372, 59, 404, 52, 41],⟨areaIndex (0,5,8),true,(15583/100000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 3, 400, 53, 23, 380, 45],⟨areaIndex (0,4,7),true,(42563/250000)⟩⟩, .regular ⟨.polynomial 50,[17, 381, 13, 44, 394, 54, 318],⟨areaIndex (1,4,7),true,(7181/40000)⟩⟩,
   .regular ⟨.polynomial 51,[62, 375, 384, 60, 21, 377, 319],⟨areaIndex (0,4,8),true,(104183/1000000)⟩⟩, .regular ⟨.polynomial 12,[418, 374, 25, 408, 23, 377, 364],⟨areaIndex (1,3,8),true,(23757/200000)⟩⟩,
   .regular ⟨.polynomial 13,[398, 404, 62, 393, 418, 39, 53],⟨areaIndex (5,7,9),true,(70379/500000)⟩⟩, .regular ⟨.polynomial 59,[415, 4, 388],⟨areaIndex (0,2,4),true,(89063/250000)⟩⟩,
   .regular ⟨.polynomial 52,[411, 3, 380],⟨areaIndex (0,3,4),true,(290183/1000000)⟩⟩, .regular ⟨.polynomial 53,[412, 7, 380],⟨areaIndex (0,3,5),true,(34183/100000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 401, 15],⟨areaIndex (1,2,3),true,(332757/1000000)⟩⟩, .regular ⟨.polynomial 16,[17, 7, 392],⟨areaIndex (1,2,4),true,(372001/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(372001/1000000)⟩, ⟨areaIndex (1,2,3),true,(332757/1000000)⟩, ⟨areaIndex (0,3,5),true,(34183/100000)⟩,
   ⟨areaIndex (0,3,4),true,(290183/1000000)⟩, ⟨areaIndex (0,2,4),true,(89063/250000)⟩, ⟨areaIndex (5,7,9),true,(70379/500000)⟩,
   ⟨areaIndex (1,3,8),true,(23757/200000)⟩, ⟨areaIndex (0,4,8),true,(104183/1000000)⟩, ⟨areaIndex (1,4,7),true,(7181/40000)⟩,
   ⟨areaIndex (0,4,7),true,(42563/250000)⟩, ⟨areaIndex (0,5,8),true,(15583/100000)⟩, ⟨areaIndex (5,7,8),true,(35277/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 60,[18, 50, 387],⟨areaIndex (1,2,8),true,(74779/250000)⟩⟩, .regular ⟨.polynomial 20,[17, 393, 385],⟨areaIndex (2,3,4),true,(78243/250000)⟩⟩,
   .regular ⟨.polynomial 21,[395, 392, 14],⟨areaIndex (2,4,5),true,(182963/500000)⟩⟩, .regular ⟨.polynomial 23,[393, 390, 14],⟨areaIndex (2,5,8),true,(81777/250000)⟩⟩,
   .regular ⟨.polynomial 24,[394, 390, 9],⟨areaIndex (2,5,9),true,(163379/500000)⟩⟩, .regular ⟨.polynomial 61,[19, 382, 381],⟨areaIndex (4,5,9),true,(56163/200000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (0,1,3),false,(709817/1000000)⟩⟩, .regular ⟨.polynomial 25,[26],⟨areaIndex (0,3,4),false,(774043/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,9),false,(317037/500000)⟩⟩, .regular ⟨.polynomial 26,[32],⟨areaIndex (2,4,5),false,(335103/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,5,9),false,(143837/200000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (4,5,9),false,(336621/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(336621/500000)⟩, ⟨areaIndex (2,5,9),false,(143837/200000)⟩, ⟨areaIndex (2,4,5),false,(335103/500000)⟩,
   ⟨areaIndex (2,4,9),false,(317037/500000)⟩, ⟨areaIndex (0,3,4),false,(774043/1000000)⟩, ⟨areaIndex (0,1,3),false,(709817/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(56163/200000)⟩, ⟨areaIndex (2,5,9),true,(163379/500000)⟩, ⟨areaIndex (2,5,8),true,(81777/250000)⟩,
   ⟨areaIndex (2,4,5),true,(182963/500000)⟩, ⟨areaIndex (2,3,4),true,(78243/250000)⟩, ⟨areaIndex (1,2,8),true,(74779/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 29,[13],⟨areaIndex (1,2,5),true,(332757/1000000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(317037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[387, 400, 424, 434, 429, 30, 395],⟨areaIndex (3,7,8),true,(1534/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 399, 22, 430, 51, 418, 23],⟨areaIndex (1,7,8),true,(106713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 400, 23, 431, 46, 41, 48],⟨areaIndex (1,8,9),true,(355439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 401, 24, 432, 435, 412, 40],⟨areaIndex (2,8,9),true,(71899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 402, 25, 433, 428, 63, 38],⟨areaIndex (7,8,9),true,(61753/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[389, 36, 422, 37, 53, 48, 434],⟨areaIndex (0,7,8),true,(66609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[60, 407, 4, 38, 45, 415, 401],⟨areaIndex (3,7,9),true,(126427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[385, 398, 4, 36, 8, 11, 10],⟨areaIndex (2,5,8),false,(295047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 34, 412, 415, 20, 53],⟨areaIndex (2,3,7),true,(140287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 35, 413, 416, 350, 408],⟨areaIndex (3,5,7),false,(642379/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(642379/1000000)⟩, ⟨areaIndex (2,3,7),true,(140287/1000000)⟩, ⟨areaIndex (2,5,8),false,(295047/500000)⟩,
   ⟨areaIndex (3,7,9),true,(126427/1000000)⟩, ⟨areaIndex (0,7,8),true,(66609/500000)⟩, ⟨areaIndex (7,8,9),true,(61753/500000)⟩,
   ⟨areaIndex (2,8,9),true,(71899/500000)⟩, ⟨areaIndex (1,8,9),true,(355439/1000000)⟩, ⟨areaIndex (1,7,8),true,(106713/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1534/15625)⟩, ⟨areaIndex (2,3,4),false,(317037/500000)⟩, ⟨areaIndex (1,2,5),true,(332757/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[14, 36, 414, 417, 15, 12],⟨areaIndex (4,7,9),false,(284653/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[16, 402, 7, 417, 394, 392],⟨areaIndex (1,2,8),false,(610403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[17, 403, 8, 418, 26, 58],⟨areaIndex (1,4,8),true,(79091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[18, 404, 9, 419, 24, 21],⟨areaIndex (4,5,8),true,(94857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 39, 415, 418, 15, 27],⟨areaIndex (1,2,7),true,(1556/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 34, 415, 419, 455, 453, 59],⟨areaIndex (0,1,7),true,(120623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 41, 15, 413, 61, 7],⟨areaIndex (2,3,8),true,(31747/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 12, 408, 410, 456, 1, 61],⟨areaIndex (0,1,8),true,(142039/1000000)⟩⟩,
   .support 54 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [64, 406] ⟨areaIndex (0,4,9),true,(17591/50000)⟩, .regular ⟨.polynomial 32,[17, 412],⟨areaIndex (1,4,9),true,(706563/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[421, 19],⟨areaIndex (2,3,5),true,(349013/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 445, 434],⟨areaIndex (0,1,9),true,(306623/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(306623/1000000)⟩, ⟨areaIndex (2,3,5),true,(349013/500000)⟩, ⟨areaIndex (1,4,9),true,(706563/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(17591/50000)⟩, ⟨areaIndex (0,1,8),true,(142039/1000000)⟩, ⟨areaIndex (2,3,8),true,(31747/250000)⟩,
   ⟨areaIndex (0,1,7),true,(120623/1000000)⟩, ⟨areaIndex (1,2,7),true,(1556/15625)⟩, ⟨areaIndex (4,5,8),true,(94857/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(79091/500000)⟩, ⟨areaIndex (1,2,8),false,(610403/1000000)⟩, ⟨areaIndex (4,7,9),false,(284653/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 36,[456, 16, 423],⟨areaIndex (0,2,8),true,(159609/500000)⟩⟩, .regular ⟨.polynomial 38,[8, 45, 430],⟨areaIndex (1,2,4),true,(372109/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 22, 425],⟨areaIndex (1,2,8),true,(299297/1000000)⟩⟩, .regular ⟨.polynomial 40,[45, 12, 423],⟨areaIndex (1,3,4),true,(369967/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[443, 439, 19],⟨areaIndex (1,3,9),true,(312427/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 433, 425],⟨areaIndex (2,3,4),true,(78247/250000)⟩⟩,
   .regular ⟨.polynomial 44,[434, 24, 419],⟨areaIndex (2,4,9),true,(164899/500000)⟩⟩, .regular ⟨.polynomial 45,[427, 28, 422],⟨areaIndex (3,4,7),true,(17761/62500)⟩⟩,
   .regular ⟨.polynomial 55,[16, 421, 420],⟨areaIndex (4,5,9),true,(280857/1000000)⟩⟩, .regular ⟨.polynomial 46,[424, 422, 26],⟨areaIndex (4,7,9),true,(154753/500000)⟩⟩,
   .regular ⟨.polynomial 2,[470, 5, 10, 450, 409],⟨areaIndex (0,1,3),true,(56491/250000)⟩⟩, .regular ⟨.polynomial 56,[34, 434, 8, 437, 25],⟨areaIndex (1,2,7),true,(24903/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24903/250000)⟩, ⟨areaIndex (0,1,3),true,(56491/250000)⟩, ⟨areaIndex (4,7,9),true,(154753/500000)⟩,
   ⟨areaIndex (4,5,9),true,(280857/1000000)⟩, ⟨areaIndex (3,4,7),true,(17761/62500)⟩, ⟨areaIndex (2,4,9),true,(164899/500000)⟩,
   ⟨areaIndex (2,3,4),true,(78247/250000)⟩, ⟨areaIndex (1,3,9),true,(312427/1000000)⟩, ⟨areaIndex (1,3,4),true,(369967/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(299297/1000000)⟩, ⟨areaIndex (1,2,4),true,(372109/1000000)⟩, ⟨areaIndex (0,2,8),true,(159609/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 4,[6, 438, 13, 441, 38],⟨areaIndex (2,3,7),true,(140291/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 34, 0, 432, 25],⟨areaIndex (2,3,8),true,(126991/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 427, 16, 442, 41],⟨areaIndex (1,4,8),true,(158209/1000000)⟩⟩, .regular ⟨.polynomial 57,[48, 428, 443, 6, 42],⟨areaIndex (4,5,8),true,(5929/62500)⟩⟩,
   .regular ⟨.polynomial 48,[476, 17, 54, 39, 418],⟨areaIndex (0,2,5),true,(180463/1000000)⟩⟩, .regular ⟨.polynomial 9,[50, 456, 443, 13, 446, 457, 423],⟨areaIndex (4,5,7),true,(22497/125000)⟩⟩,
   .regular ⟨.polynomial 10,[444, 60, 441, 458, 50, 457, 424],⟨areaIndex (5,7,8),true,(70557/500000)⟩⟩, .regular ⟨.polynomial 49,[57, 447, 438, 59, 470, 52, 41],⟨areaIndex (0,5,8),true,(78029/500000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 3, 466, 53, 23, 446, 45],⟨areaIndex (0,4,7),true,(170477/1000000)⟩⟩, .regular ⟨.polynomial 50,[17, 447, 13, 44, 460, 54, 384],⟨areaIndex (1,4,7),true,(2808/15625)⟩⟩,
   .regular ⟨.polynomial 51,[62, 441, 450, 60, 21, 443, 385],⟨areaIndex (0,4,8),true,(104309/1000000)⟩⟩, .regular ⟨.polynomial 12,[484, 440, 25, 474, 23, 443, 430],⟨areaIndex (1,3,8),true,(59397/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(59397/500000)⟩, ⟨areaIndex (0,4,8),true,(104309/1000000)⟩, ⟨areaIndex (1,4,7),true,(2808/15625)⟩,
   ⟨areaIndex (0,4,7),true,(170477/1000000)⟩, ⟨areaIndex (0,5,8),true,(78029/500000)⟩, ⟨areaIndex (5,7,8),true,(70557/500000)⟩,
   ⟨areaIndex (4,5,7),true,(22497/125000)⟩, ⟨areaIndex (0,2,5),true,(180463/1000000)⟩, ⟨areaIndex (4,5,8),true,(5929/62500)⟩,
   ⟨areaIndex (1,4,8),true,(158209/1000000)⟩, ⟨areaIndex (2,3,8),true,(126991/1000000)⟩, ⟨areaIndex (2,3,7),true,(140291/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 13,[464, 470, 62, 459, 484, 39, 53],⟨areaIndex (5,7,9),true,(1409/10000)⟩⟩, .regular ⟨.polynomial 59,[481, 4, 454],⟨areaIndex (0,2,4),true,(356477/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[477, 3, 446],⟨areaIndex (0,3,4),true,(290309/1000000)⟩⟩, .regular ⟨.polynomial 53,[478, 7, 446],⟨areaIndex (0,3,5),true,(171029/500000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 467, 15],⟨areaIndex (1,2,3),true,(332903/1000000)⟩⟩, .regular ⟨.polynomial 16,[17, 7, 458],⟨areaIndex (1,2,4),true,(93081/250000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 50, 453],⟨areaIndex (1,2,8),true,(11973/40000)⟩⟩, .regular ⟨.polynomial 20,[17, 459, 451],⟨areaIndex (2,3,4),true,(312991/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[461, 458, 14],⟨areaIndex (2,4,5),true,(45747/125000)⟩⟩, .regular ⟨.polynomial 23,[459, 456, 14],⟨areaIndex (2,5,8),true,(163557/500000)⟩⟩,
   .regular ⟨.polynomial 24,[460, 456, 9],⟨areaIndex (2,5,9),true,(3269/10000)⟩⟩, .regular ⟨.polynomial 61,[19, 448, 447],⟨areaIndex (4,5,9),true,(8777/31250)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(8777/31250)⟩, ⟨areaIndex (2,5,9),true,(3269/10000)⟩, ⟨areaIndex (2,5,8),true,(163557/500000)⟩,
   ⟨areaIndex (2,4,5),true,(45747/125000)⟩, ⟨areaIndex (2,3,4),true,(312991/1000000)⟩, ⟨areaIndex (1,2,8),true,(11973/40000)⟩,
   ⟨areaIndex (1,2,4),true,(93081/250000)⟩, ⟨areaIndex (1,2,3),true,(332903/1000000)⟩, ⟨areaIndex (0,3,5),true,(171029/500000)⟩,
   ⟨areaIndex (0,3,4),true,(290309/1000000)⟩, ⟨areaIndex (0,2,4),true,(356477/1000000)⟩, ⟨areaIndex (5,7,9),true,(1409/10000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 25,[9],⟨areaIndex (0,1,3),false,(709691/1000000)⟩⟩, .regular ⟨.polynomial 25,[26],⟨areaIndex (0,3,4),false,(193509/250000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,9),false,(79253/125000)⟩⟩, .regular ⟨.polynomial 26,[32],⟨areaIndex (2,4,5),false,(335101/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,5,9),false,(22473/31250)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (4,5,9),false,(6731/10000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (1,2,5),true,(332903/1000000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(79253/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[453, 466, 490, 500, 495, 30, 461],⟨areaIndex (3,7,8),true,(98179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 465, 22, 496, 51, 484, 23],⟨areaIndex (1,7,8),true,(106737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 466, 23, 497, 46, 41, 48],⟨areaIndex (1,8,9),true,(355457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 467, 24, 498, 493, 62, 37],⟨areaIndex (7,8,9),true,(123517/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(123517/1000000)⟩, ⟨areaIndex (1,8,9),true,(355457/1000000)⟩, ⟨areaIndex (1,7,8),true,(106737/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(98179/1000000)⟩, ⟨areaIndex (2,3,4),false,(79253/125000)⟩, ⟨areaIndex (1,2,5),true,(332903/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(6731/10000)⟩, ⟨areaIndex (2,5,9),false,(22473/31250)⟩, ⟨areaIndex (2,4,5),false,(335101/500000)⟩,
   ⟨areaIndex (2,4,9),false,(79253/125000)⟩, ⟨areaIndex (0,3,4),false,(193509/250000)⟩, ⟨areaIndex (0,1,3),false,(709691/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[454, 35, 487, 36, 52, 47, 499],⟨areaIndex (0,7,8),true,(133227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[59, 472, 3, 37, 44, 480, 466],⟨areaIndex (3,7,9),true,(126431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[450, 463, 3, 35, 7, 10, 9],⟨areaIndex (2,5,8),false,(590051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 33, 477, 480, 19, 52],⟨areaIndex (2,3,7),true,(35073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 34, 478, 481, 415, 473],⟨areaIndex (3,5,7),false,(642377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[13, 35, 479, 482, 14, 11],⟨areaIndex (4,7,9),false,(113841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[15, 467, 72, 482, 459, 457],⟨areaIndex (1,2,8),false,(61039/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[16, 468, 73, 483, 25, 57],⟨areaIndex (1,4,8),true,(158253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[17, 469, 74, 484, 23, 20],⟨areaIndex (4,5,8),true,(94879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 38, 480, 483, 14, 26],⟨areaIndex (1,2,7),true,(99647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[17, 33, 480, 484, 520, 518, 58],⟨areaIndex (0,1,7),true,(60313/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 40, 14, 478, 60, 7],⟨areaIndex (2,3,8),true,(63497/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(63497/500000)⟩, ⟨areaIndex (0,1,7),true,(60313/500000)⟩, ⟨areaIndex (1,2,7),true,(99647/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(94879/1000000)⟩, ⟨areaIndex (1,4,8),true,(158253/1000000)⟩, ⟨areaIndex (1,2,8),false,(61039/100000)⟩,
   ⟨areaIndex (4,7,9),false,(113841/200000)⟩, ⟨areaIndex (3,5,7),false,(642377/1000000)⟩, ⟨areaIndex (2,3,7),true,(35073/250000)⟩,
   ⟨areaIndex (2,5,8),false,(590051/1000000)⟩, ⟨areaIndex (3,7,9),true,(126431/1000000)⟩, ⟨areaIndex (0,7,8),true,(133227/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 12, 473, 475, 521, 1, 60],⟨areaIndex (0,1,8),true,(142047/1000000)⟩⟩, .support 54 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [63, 471] ⟨areaIndex (0,4,9),true,(21991/62500)⟩,
   .regular ⟨.polynomial 32,[16, 477],⟨areaIndex (1,4,9),true,(706587/1000000)⟩⟩, .regular ⟨.polynomial 33,[486, 18],⟨areaIndex (2,3,5),true,(698029/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 510, 499],⟨areaIndex (0,1,9),true,(153313/500000)⟩⟩, .regular ⟨.polynomial 36,[521, 16, 488],⟨areaIndex (0,2,8),true,(319227/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 44, 495],⟨areaIndex (1,2,4),true,(372359/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 21, 490],⟨areaIndex (1,2,8),true,(37423/125000)⟩⟩,
   .regular ⟨.polynomial 40,[44, 12, 488],⟨areaIndex (1,3,4),true,(370047/1000000)⟩⟩, .regular ⟨.polynomial 41,[508, 504, 19],⟨areaIndex (1,3,9),true,(312431/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 498, 490],⟨areaIndex (2,3,4),true,(156497/500000)⟩⟩, .regular ⟨.polynomial 45,[491, 26, 486],⟨areaIndex (3,4,7),true,(284179/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(284179/1000000)⟩, ⟨areaIndex (2,3,4),true,(156497/500000)⟩, ⟨areaIndex (1,3,9),true,(312431/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(370047/1000000)⟩, ⟨areaIndex (1,2,8),true,(37423/125000)⟩, ⟨areaIndex (1,2,4),true,(372359/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(319227/1000000)⟩, ⟨areaIndex (0,1,9),true,(153313/500000)⟩, ⟨areaIndex (2,3,5),true,(698029/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(706587/1000000)⟩, ⟨areaIndex (0,4,9),true,(21991/62500)⟩, ⟨areaIndex (0,1,8),true,(142047/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 55,[15, 485, 484],⟨areaIndex (4,5,9),true,(280879/1000000)⟩⟩, .regular ⟨.polynomial 46,[488, 486, 25],⟨areaIndex (4,7,9),true,(309517/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[534, 4, 9, 514, 473],⟨areaIndex (0,1,3),true,(112983/500000)⟩⟩, .regular ⟨.polynomial 56,[32, 498, 7, 501, 24],⟨areaIndex (1,2,7),true,(12457/125000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 502, 12, 505, 36],⟨areaIndex (2,3,7),true,(140293/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 32, 0, 496, 24],⟨areaIndex (2,3,8),true,(25399/200000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 491, 15, 506, 39],⟨areaIndex (1,4,8),true,(79131/500000)⟩⟩, .regular ⟨.polynomial 57,[46, 492, 507, 6, 40],⟨areaIndex (4,5,8),true,(47441/500000)⟩⟩,
   .regular ⟨.polynomial 48,[540, 16, 52, 37, 482],⟨areaIndex (0,2,5),true,(180591/1000000)⟩⟩, .regular ⟨.polynomial 9,[48, 520, 507, 12, 510, 521, 487],⟨areaIndex (4,5,7),true,(179993/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[508, 58, 505, 522, 48, 521, 488],⟨areaIndex (5,7,8),true,(35279/250000)⟩⟩, .regular ⟨.polynomial 49,[55, 511, 502, 57, 534, 50, 39],⟨areaIndex (0,5,8),true,(9759/62500)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(9759/62500)⟩, ⟨areaIndex (5,7,8),true,(35279/250000)⟩, ⟨areaIndex (4,5,7),true,(179993/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(180591/1000000)⟩, ⟨areaIndex (4,5,8),true,(47441/500000)⟩, ⟨areaIndex (1,4,8),true,(79131/500000)⟩,
   ⟨areaIndex (2,3,8),true,(25399/200000)⟩, ⟨areaIndex (2,3,7),true,(140293/1000000)⟩, ⟨areaIndex (1,2,7),true,(12457/125000)⟩,
   ⟨areaIndex (0,1,3),true,(112983/500000)⟩, ⟨areaIndex (4,7,9),true,(309517/1000000)⟩, ⟨areaIndex (4,5,9),true,(280879/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 58,[10, 3, 530, 51, 22, 510, 43],⟨areaIndex (0,4,7),true,(170557/1000000)⟩⟩, .regular ⟨.polynomial 50,[16, 511, 13, 42, 524, 52, 448],⟨areaIndex (1,4,7),true,(179773/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[60, 505, 514, 58, 20, 507, 449],⟨areaIndex (0,4,8),true,(104357/1000000)⟩⟩, .regular ⟨.polynomial 12,[548, 504, 24, 538, 22, 507, 494],⟨areaIndex (1,3,8),true,(118797/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[528, 534, 60, 523, 548, 38, 51],⟨areaIndex (5,7,9),true,(28191/200000)⟩⟩, .regular ⟨.polynomial 59,[545, 4, 518],⟨areaIndex (0,2,4),true,(356557/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[541, 6, 509],⟨areaIndex (0,3,5),true,(5346/15625)⟩⟩, .regular ⟨.polynomial 15,[15, 530, 14],⟨areaIndex (1,2,3),true,(332949/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 6, 521],⟨areaIndex (1,2,4),true,(372429/1000000)⟩⟩, .regular ⟨.polynomial 60,[17, 47, 516],⟨areaIndex (1,2,8),true,(299393/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[523, 520, 12],⟨areaIndex (2,4,5),true,(365993/1000000)⟩⟩, .regular ⟨.polynomial 23,[521, 518, 12],⟨areaIndex (2,5,8),true,(81779/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(81779/250000)⟩, ⟨areaIndex (2,4,5),true,(365993/1000000)⟩, ⟨areaIndex (1,2,8),true,(299393/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(372429/1000000)⟩, ⟨areaIndex (1,2,3),true,(332949/1000000)⟩, ⟨areaIndex (0,3,5),true,(5346/15625)⟩,
   ⟨areaIndex (0,2,4),true,(356557/1000000)⟩, ⟨areaIndex (5,7,9),true,(28191/200000)⟩, ⟨areaIndex (1,3,8),true,(118797/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(104357/1000000)⟩, ⟨areaIndex (1,4,7),true,(179773/1000000)⟩, ⟨areaIndex (0,4,7),true,(170557/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 24,[522, 518, 7],⟨areaIndex (2,5,9),true,(65391/200000)⟩⟩, .regular ⟨.polynomial 61,[17, 510, 509],⟨areaIndex (4,5,9),true,(140441/500000)⟩⟩,
   .regular ⟨.polynomial 25,[23],⟨areaIndex (0,3,4),false,(387017/500000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,9),false,(634007/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,5,9),false,(359559/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (4,5,9),false,(134609/200000)⟩⟩,
   .regular ⟨.polynomial 29,[10],⟨areaIndex (1,2,5),true,(332949/1000000)⟩⟩, .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(634007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[513, 526, 550, 560, 555, 26, 521],⟨areaIndex (3,7,8),true,(4909/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[6, 525, 18, 556, 46, 544, 19],⟨areaIndex (1,7,8),true,(21349/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[7, 526, 19, 557, 41, 36, 43],⟨areaIndex (1,8,9),true,(355463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[8, 527, 20, 558, 561, 538, 100],⟨areaIndex (2,8,9),true,(143799/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(143799/1000000)⟩, ⟨areaIndex (1,8,9),true,(355463/1000000)⟩, ⟨areaIndex (1,7,8),true,(21349/200000)⟩,
   ⟨areaIndex (3,7,8),true,(4909/50000)⟩, ⟨areaIndex (2,3,4),false,(634007/1000000)⟩, ⟨areaIndex (1,2,5),true,(332949/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(134609/200000)⟩, ⟨areaIndex (2,5,9),false,(359559/500000)⟩, ⟨areaIndex (2,4,9),false,(634007/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(387017/500000)⟩, ⟨areaIndex (4,5,9),true,(140441/500000)⟩, ⟨areaIndex (2,5,9),true,(65391/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 528, 21, 559, 554, 58, 34],⟨areaIndex (7,8,9),true,(123521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[515, 32, 548, 33, 48, 43, 560],⟨areaIndex (0,7,8),true,(13323/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[55, 533, 4, 34, 40, 541, 527],⟨areaIndex (3,7,9),true,(3951/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[511, 524, 4, 32, 8, 71, 10],⟨areaIndex (2,5,8),false,(590037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[72, 30, 538, 541, 12, 10],⟨areaIndex (4,7,9),false,(569167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[13, 526, 5, 541, 518, 516],⟨areaIndex (1,2,8),false,(305193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[14, 527, 6, 542, 21, 51],⟨areaIndex (1,4,8),true,(39569/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[15, 528, 7, 543, 20, 17],⟨areaIndex (4,5,8),true,(94887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 33, 539, 542, 13, 22],⟨areaIndex (1,2,7),true,(99667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[16, 28, 539, 543, 579, 577, 52],⟨areaIndex (0,1,7),true,(120627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[65, 35, 13, 537, 54, 41],⟨areaIndex (2,3,8),true,(31749/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 10, 532, 534, 580, 1, 54],⟨areaIndex (0,1,8),true,(2841/20000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(2841/20000)⟩, ⟨areaIndex (2,3,8),true,(31749/250000)⟩, ⟨areaIndex (0,1,7),true,(120627/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(99667/1000000)⟩, ⟨areaIndex (4,5,8),true,(94887/1000000)⟩, ⟨areaIndex (1,4,8),true,(39569/250000)⟩,
   ⟨areaIndex (1,2,8),false,(305193/500000)⟩, ⟨areaIndex (4,7,9),false,(569167/1000000)⟩, ⟨areaIndex (2,5,8),false,(590037/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(3951/31250)⟩, ⟨areaIndex (0,7,8),true,(13323/100000)⟩, ⟨areaIndex (7,8,9),true,(123521/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.support 54 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [57, 530] ⟨areaIndex (0,4,9),true,(87967/250000)⟩, .regular ⟨.polynomial 32,[15, 536],⟨areaIndex (1,4,9),true,(141319/200000)⟩⟩,
   .regular ⟨.polynomial 33,[545, 17],⟨areaIndex (2,3,5),true,(69803/100000)⟩⟩, .regular ⟨.polynomial 34,[5, 569, 558],⟨areaIndex (0,1,9),true,(306627/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[580, 14, 547],⟨areaIndex (0,2,8),true,(31923/100000)⟩⟩, .regular ⟨.polynomial 38,[8, 39, 554],⟨areaIndex (1,2,4),true,(9311/25000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 20, 549],⟨areaIndex (1,2,8),true,(74853/250000)⟩⟩, .regular ⟨.polynomial 40,[39, 12, 547],⟨areaIndex (1,3,4),true,(370073/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[567, 563, 17],⟨areaIndex (1,3,9),true,(19527/62500)⟩⟩, .regular ⟨.polynomial 42,[10, 557, 549],⟨areaIndex (2,3,4),true,(78249/250000)⟩⟩,
   .regular ⟨.polynomial 44,[558, 22, 543],⟨areaIndex (2,4,9),true,(329799/1000000)⟩⟩, .regular ⟨.polynomial 45,[551, 26, 546],⟨areaIndex (3,4,7),true,(14209/50000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(14209/50000)⟩, ⟨areaIndex (2,4,9),true,(329799/1000000)⟩, ⟨areaIndex (2,3,4),true,(78249/250000)⟩,
   ⟨areaIndex (1,3,9),true,(19527/62500)⟩, ⟨areaIndex (1,3,4),true,(370073/1000000)⟩, ⟨areaIndex (1,2,8),true,(74853/250000)⟩,
   ⟨areaIndex (1,2,4),true,(9311/25000)⟩, ⟨areaIndex (0,2,8),true,(31923/100000)⟩, ⟨areaIndex (0,1,9),true,(306627/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(69803/100000)⟩, ⟨areaIndex (1,4,9),true,(141319/200000)⟩, ⟨areaIndex (0,4,9),true,(87967/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 55,[16, 545, 544],⟨areaIndex (4,5,9),true,(280887/1000000)⟩⟩, .regular ⟨.polynomial 46,[548, 546, 24],⟨areaIndex (4,7,9),true,(309521/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[594, 5, 10, 574, 533],⟨areaIndex (0,1,3),true,(225967/1000000)⟩⟩, .regular ⟨.polynomial 56,[32, 558, 8, 561, 23],⟨areaIndex (1,2,7),true,(9967/100000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 562, 13, 565, 96],⟨areaIndex (2,3,7),true,(70147/500000)⟩⟩, .regular ⟨.polynomial 6,[11, 550, 15, 565, 37],⟨areaIndex (1,4,8),true,(158279/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[43, 551, 566, 5, 38],⟨areaIndex (4,5,8),true,(11861/125000)⟩⟩, .regular ⟨.polynomial 48,[599, 16, 48, 36, 541],⟨areaIndex (0,2,5),true,(36127/200000)⟩⟩,
   .regular ⟨.polynomial 9,[45, 579, 566, 12, 569, 580, 546],⟨areaIndex (4,5,7),true,(179999/1000000)⟩⟩, .regular ⟨.polynomial 10,[567, 53, 564, 581, 45, 580, 547],⟨areaIndex (5,7,8),true,(141117/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[51, 570, 561, 52, 593, 47, 38],⟨areaIndex (0,5,8),true,(6247/40000)⟩⟩, .regular ⟨.polynomial 58,[9, 3, 589, 48, 22, 569, 42],⟨areaIndex (0,4,7),true,(34117/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(34117/200000)⟩, ⟨areaIndex (0,5,8),true,(6247/40000)⟩, ⟨areaIndex (5,7,8),true,(141117/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(179999/1000000)⟩, ⟨areaIndex (0,2,5),true,(36127/200000)⟩, ⟨areaIndex (4,5,8),true,(11861/125000)⟩,
   ⟨areaIndex (1,4,8),true,(158279/1000000)⟩, ⟨areaIndex (2,3,7),true,(70147/500000)⟩, ⟨areaIndex (1,2,7),true,(9967/100000)⟩,
   ⟨areaIndex (0,1,3),true,(225967/1000000)⟩, ⟨areaIndex (4,7,9),true,(309521/1000000)⟩, ⟨areaIndex (4,5,9),true,(280887/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 50,[16, 570, 12, 41, 583, 49, 507],⟨areaIndex (1,4,7),true,(11237/62500)⟩⟩, .regular ⟨.polynomial 51,[55, 564, 573, 54, 20, 566, 508],⟨areaIndex (0,4,8),true,(52187/500000)⟩⟩,
   .regular ⟨.polynomial 12,[607, 563, 24, 597, 22, 566, 553],⟨areaIndex (1,3,8),true,(59399/500000)⟩⟩, .regular ⟨.polynomial 59,[603, 3, 576],⟨areaIndex (0,2,4),true,(71317/200000)⟩⟩,
   .regular ⟨.polynomial 53,[599, 5, 567],⟨areaIndex (0,3,5),true,(13687/40000)⟩⟩, .regular ⟨.polynomial 15,[13, 588, 12],⟨areaIndex (1,2,3),true,(83241/250000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 5, 579],⟨areaIndex (1,2,4),true,(186231/500000)⟩⟩, .regular ⟨.polynomial 60,[15, 45, 574],⟨areaIndex (1,2,8),true,(59883/200000)⟩⟩,
   .regular ⟨.polynomial 21,[581, 578, 11],⟨areaIndex (2,4,5),true,(365999/1000000)⟩⟩, .regular ⟨.polynomial 61,[14, 566, 565],⟨areaIndex (4,5,9),true,(35111/125000)⟩⟩,
   .regular ⟨.polynomial 25,[19],⟨areaIndex (0,3,4),false,(774033/1000000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,4,9),false,(634001/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(634001/1000000)⟩, ⟨areaIndex (0,3,4),false,(774033/1000000)⟩, ⟨areaIndex (4,5,9),true,(35111/125000)⟩,
   ⟨areaIndex (2,4,5),true,(365999/1000000)⟩, ⟨areaIndex (1,2,8),true,(59883/200000)⟩, ⟨areaIndex (1,2,4),true,(186231/500000)⟩,
   ⟨areaIndex (1,2,3),true,(83241/250000)⟩, ⟨areaIndex (0,3,5),true,(13687/40000)⟩, ⟨areaIndex (0,2,4),true,(71317/200000)⟩,
   ⟨areaIndex (1,3,8),true,(59399/500000)⟩, ⟨areaIndex (0,4,8),true,(52187/500000)⟩, ⟨areaIndex (1,4,7),true,(11237/62500)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 26,[25],⟨areaIndex (2,4,5),false,(670201/1000000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,5,9),false,(89889/125000)⟩⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (1,2,5),true,(83241/250000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (2,3,4),false,(634001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[5, 580, 14, 611, 42, 599, 15],⟨areaIndex (1,7,8),true,(106747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[6, 581, 15, 612, 37, 32, 39],⟨areaIndex (1,8,9),true,(71093/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[568, 25, 601, 26, 42, 37, 613],⟨areaIndex (0,7,8),true,(133231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[49, 586, 2, 27, 34, 594, 580],⟨areaIndex (3,7,9),true,(126433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[564, 577, 2, 26, 5, 7, 6],⟨areaIndex (2,5,8),false,(36877/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[9, 578, 57, 593, 14, 43],⟨areaIndex (1,4,8),true,(39571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[10, 579, 58, 594, 13, 12],⟨areaIndex (4,5,8),true,(9489/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[2, 25, 590, 593, 8, 15],⟨areaIndex (1,2,7),true,(49837/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(49837/500000)⟩, ⟨areaIndex (4,5,8),true,(9489/100000)⟩, ⟨areaIndex (1,4,8),true,(39571/250000)⟩,
   ⟨areaIndex (2,5,8),false,(36877/62500)⟩, ⟨areaIndex (3,7,9),true,(126433/1000000)⟩, ⟨areaIndex (0,7,8),true,(133231/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(71093/200000)⟩, ⟨areaIndex (1,7,8),true,(106747/1000000)⟩, ⟨areaIndex (2,3,4),false,(634001/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(83241/250000)⟩, ⟨areaIndex (2,5,9),false,(89889/125000)⟩, ⟨areaIndex (2,4,5),false,(670201/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 32,[7, 583],⟨areaIndex (1,4,9),true,(706597/1000000)⟩⟩, .regular ⟨.polynomial 36,[625, 6, 592],⟨areaIndex (0,2,8),true,(319231/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 25, 599],⟨areaIndex (1,2,4),true,(186233/500000)⟩⟩, .regular ⟨.polynomial 39,[3, 10, 594],⟨areaIndex (1,2,8),true,(299421/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 6, 592],⟨areaIndex (1,3,4),true,(185041/500000)⟩⟩, .regular ⟨.polynomial 41,[612, 608, 9],⟨areaIndex (1,3,9),true,(312433/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 587, 586],⟨areaIndex (4,5,9),true,(28089/100000)⟩⟩, .regular ⟨.polynomial 56,[16, 598, 3, 601, 10],⟨areaIndex (1,2,7),true,(3987/40000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 589, 7, 604, 20],⟨areaIndex (1,4,8),true,(31657/200000)⟩⟩, .regular ⟨.polynomial 9,[24, 616, 603, 4, 606, 617, 583],⟨areaIndex (4,5,7),true,(180001/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[29, 606, 597, 30, 629, 25, 18],⟨areaIndex (0,5,8),true,(78093/500000)⟩⟩, .regular ⟨.polynomial 50,[6, 605, 47, 20, 618, 26, 542],⟨areaIndex (1,4,7),true,(89899/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(89899/500000)⟩, ⟨areaIndex (0,5,8),true,(78093/500000)⟩, ⟨areaIndex (4,5,7),true,(180001/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(31657/200000)⟩, ⟨areaIndex (1,2,7),true,(3987/40000)⟩, ⟨areaIndex (4,5,9),true,(28089/100000)⟩,
   ⟨areaIndex (1,3,9),true,(312433/1000000)⟩, ⟨areaIndex (1,3,4),true,(185041/500000)⟩, ⟨areaIndex (1,2,8),true,(299421/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(186233/500000)⟩, ⟨areaIndex (0,2,8),true,(319231/1000000)⟩, ⟨areaIndex (1,4,9),true,(706597/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 51,[32, 599, 608, 31, 10, 601, 543],⟨areaIndex (0,4,8),true,(5219/50000)⟩⟩, .regular ⟨.polynomial 53,[632, 2, 600],⟨areaIndex (0,3,5),true,(171093/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 621, 45],⟨areaIndex (1,2,3),true,(332969/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 3, 612],⟨areaIndex (1,2,4),true,(372473/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 23, 607],⟨areaIndex (1,2,8),true,(149711/500000)⟩⟩, .regular ⟨.polynomial 21,[614, 611, 7],⟨areaIndex (2,4,5),true,(366001/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[0],⟨areaIndex (2,4,9),false,(633999/1000000)⟩⟩, .regular ⟨.polynomial 27,[12],⟨areaIndex (2,5,9),false,(71911/100000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(332969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[34, 609, 8, 640, 65, 15, 20],⟨areaIndex (1,8,9),true,(177733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[590, 603, 0, 13, 1, 33, 2],⟨areaIndex (2,5,8),false,(590031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[4, 604, 83, 619, 7, 22],⟨areaIndex (1,4,8),true,(79143/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(79143/500000)⟩, ⟨areaIndex (2,5,8),false,(590031/1000000)⟩, ⟨areaIndex (1,8,9),true,(177733/500000)⟩,
   ⟨areaIndex (1,2,5),true,(332969/1000000)⟩, ⟨areaIndex (2,5,9),false,(71911/100000)⟩, ⟨areaIndex (2,4,9),false,(633999/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(366001/1000000)⟩, ⟨areaIndex (1,2,8),true,(149711/500000)⟩, ⟨areaIndex (1,2,4),true,(372473/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(332969/1000000)⟩, ⟨areaIndex (0,3,5),true,(171093/500000)⟩, ⟨areaIndex (0,4,8),true,(5219/50000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 50, 615, 618, 3, 7],⟨areaIndex (1,2,7),true,(24919/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24919/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(306627/1000000)⟩, ⟨areaIndex (0,3,5),true,(171093/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(372473/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(24919/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(312433/1000000)⟩, ⟨areaIndex (1,4,8),true,(79143/500000)⟩, ⟨areaIndex (1,4,9),true,(706597/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(177733/500000)⟩, ⟨areaIndex (2,4,5),false,(670201/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmpmStage0
