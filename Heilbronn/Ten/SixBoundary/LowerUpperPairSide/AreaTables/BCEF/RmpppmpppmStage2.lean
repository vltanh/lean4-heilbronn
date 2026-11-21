module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmpppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpppmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(132951/200000)), ((21139/200000),(543303/1000000)), ((443969/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((532681/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((276497/1000000),(748541/1000000)), ((30027/250000),(564397/1000000)), ((266841/1000000),(907/1000)), ((71967/200000),(110273/125000)), ((159939/200000),(1)), ((119863/1000000),(63813/100000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(83934093797/100000000000)⟩, ⟨areaIndex (2,4,9),false,(38594689381/50000000000)⟩, ⟨areaIndex (2,3,5),false,(958710883/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(19235043007/20000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(5223474603/8000000000)⟩, ⟨areaIndex (0,2,8),false,(794613190533/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(1059105393/1600000000)⟩, ⟨areaIndex (0,1,3),false,(159273487047/200000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (83934093797/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (38594689381/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (958710883/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (19235043007/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (5223474603/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (794613190533/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (1059105393/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (159273487047/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 7 2 3 5 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 2 3 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 9 2 4 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 9 1 3 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 1 2 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,1,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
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

def terms28 : SignedPoly := [((-1),[(1,4,9),(0,1,9)]), ((20164/15625),[(1,4,9)]), ((-20164/15625),[(0,4,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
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
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,9) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,5,8) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (4,7,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 4 1 3 5 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 5 0 4 7 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 5 0 2 4 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 3 5 1 4 7 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 9 0 1 4 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,2,4,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,3,4,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,2,4,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (3,5,8,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def terms59 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms60 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation61 : Relation := .fan (3,5,9) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 0 7 2 4 5 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,1,7,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (3,4,7,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation69 : Relation := .fan (2,3,4) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (2,5,9) 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (1,2,7,8)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (0,1,3) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (1,8,9) 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 7 2 3 5 8

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 8 9 0 1 3 5

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (1,3,4,5)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 0 7 1 4 5 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (0,2,7,9)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (1,3,5,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (1,5,7,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,7,8,9)

def clause85 : Clause := [(relation85.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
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
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   clause59_holds S hs,
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[68, 58, 66, 60, 13],⟨areaIndex (0,5,9),true,(21721/200000)⟩⟩, .regular ⟨.polynomial 1,[51, 42, 47, 46, 5],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[67, 24, 62, 38, 4],⟨areaIndex (0,3,9),true,(108257/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 26, 45, 40, 9],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[73, 22, 61, 44, 13],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩, .regular ⟨.polynomial 5,[55, 20, 45, 38, 6],⟨areaIndex (1,4,8),true,(117229/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 29, 50, 36, 8],⟨areaIndex (1,5,8),true,(105493/500000)⟩⟩, .regular ⟨.polynomial 7,[44, 58, 29, 71, 43, 61, 7],⟨areaIndex (0,3,7),true,(59057/500000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 71, 37, 67, 44, 61, 10],⟨areaIndex (0,8,9),true,(117279/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 60, 40, 64, 43, 8, 19],⟨areaIndex (4,5,7),true,(94947/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 56, 4, 46, 52, 42, 17],⟨areaIndex (2,8,9),true,(54451/500000)⟩⟩, .regular ⟨.polynomial 11,[61, 34, 44, 55, 58, 37, 13],⟨areaIndex (1,4,8),true,(2429/20000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(2429/20000)⟩, ⟨areaIndex (2,8,9),true,(54451/500000)⟩, ⟨areaIndex (4,5,7),true,(94947/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(117279/1000000)⟩, ⟨areaIndex (0,3,7),true,(59057/500000)⟩, ⟨areaIndex (1,5,8),true,(105493/500000)⟩,
   ⟨areaIndex (1,4,8),true,(117229/1000000)⟩, ⟨areaIndex (1,4,5),true,(26709/250000)⟩, ⟨areaIndex (2,3,8),true,(205051/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(108257/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,5,9),true,(21721/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 63, 72, 50, 80, 33, 25],⟨areaIndex (5,7,9),true,(124487/1000000)⟩⟩, .regular ⟨.polynomial 13,[80, 5, 56],⟨areaIndex (0,1,3),true,(152057/500000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 5, 29],⟨areaIndex (0,4,9),true,(303279/1000000)⟩⟩, .regular ⟨.polynomial 15,[22, 3, 40],⟨areaIndex (1,3,8),false,(135971/200000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 20, 31],⟨areaIndex (1,8,9),false,(135971/200000)⟩⟩, .regular ⟨.polynomial 17,[13, 50, 42],⟨areaIndex (2,3,4),true,(391051/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[52, 49, 8],⟨areaIndex (2,4,5),true,(280947/1000000)⟩⟩, .regular ⟨.polynomial 19,[52, 8, 34],⟨areaIndex (2,4,9),true,(147451/500000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 47, 7],⟨areaIndex (2,5,9),true,(310487/1000000)⟩⟩, .regular ⟨.polynomial 21,[82],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 21,[8],⟨areaIndex (0,3,4),false,(347943/500000)⟩⟩, .regular ⟨.polynomial 22,[68],⟨areaIndex (0,1,4),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(347943/500000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩,
   ⟨areaIndex (2,5,9),true,(310487/1000000)⟩, ⟨areaIndex (2,4,9),true,(147451/500000)⟩, ⟨areaIndex (2,4,5),true,(280947/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(391051/1000000)⟩, ⟨areaIndex (1,8,9),false,(135971/200000)⟩, ⟨areaIndex (1,3,8),false,(135971/200000)⟩,
   ⟨areaIndex (0,4,9),true,(303279/1000000)⟩, ⟨areaIndex (0,1,3),true,(152057/500000)⟩, ⟨areaIndex (5,7,9),true,(124487/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[42],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(689513/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[52],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 25,[25],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 26,[66],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 27,[12],⟨areaIndex (2,4,5),false,(608949/1000000)⟩⟩, .regular ⟨.polynomial 27,[12],⟨areaIndex (2,3,4),false,(719053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[10, 75, 24, 99, 94, 78, 68],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[45, 71, 84, 100, 92, 75, 53],⟨areaIndex (3,7,8),true,(29783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[45, 62, 86, 98, 31, 70, 54],⟨areaIndex (3,7,9),true,(18957/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[45, 2, 86, 99, 92, 16, 53],⟨areaIndex (4,5,7),true,(73131/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(73131/500000)⟩, ⟨areaIndex (3,7,9),true,(18957/200000)⟩, ⟨areaIndex (3,7,8),true,(29783/250000)⟩,
   ⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (2,3,4),false,(719053/1000000)⟩, ⟨areaIndex (2,4,5),false,(608949/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(689513/1000000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[46, 3, 87, 100, 89, 66, 50],⟨areaIndex (5,7,8),true,(29873/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[14, 62, 93, 96, 88, 2, 53],⟨areaIndex (7,8,9),true,(7381/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[45, 63, 26, 80, 106, 98, 95],⟨areaIndex (0,5,8),true,(118259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[46, 64, 27, 81, 85, 75, 19],⟨areaIndex (2,8,9),true,(38997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[46, 63, 33, 82, 12, 11],⟨areaIndex (2,5,8),false,(69593/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[25, 7, 80, 84, 109, 101, 2],⟨areaIndex (0,5,7),true,(60949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[26, 8, 81, 85, 87, 30],⟨areaIndex (1,4,7),true,(27887/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[26, 5, 81, 82, 112, 99, 28],⟨areaIndex (0,4,7),true,(12397/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[15, 67, 74, 40, 42, 50],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 9, 76, 79, 13, 15],⟨areaIndex (3,4,7),false,(136539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 10, 77, 80, 17, 72],⟨areaIndex (3,5,7),false,(615759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 10, 75, 78, 83, 69, 67],⟨areaIndex (3,7,9),true,(124069/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(124069/1000000)⟩, ⟨areaIndex (3,5,7),false,(615759/1000000)⟩, ⟨areaIndex (3,4,7),false,(136539/250000)⟩,
   ⟨areaIndex (1,3,8),false,(143421/250000)⟩, ⟨areaIndex (0,4,7),true,(12397/100000)⟩, ⟨areaIndex (1,4,7),true,(27887/250000)⟩,
   ⟨areaIndex (0,5,7),true,(60949/500000)⟩, ⟨areaIndex (2,5,8),false,(69593/125000)⟩, ⟨areaIndex (2,8,9),true,(38997/250000)⟩,
   ⟨areaIndex (0,5,8),true,(118259/1000000)⟩, ⟨areaIndex (7,8,9),true,(7381/62500)⟩, ⟨areaIndex (5,7,8),true,(29873/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[23, 35, 15, 79, 118, 116, 114],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 66, 15, 74, 109, 106, 7],⟨areaIndex (0,5,8),true,(129593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 67, 16, 75, 95, 7],⟨areaIndex (1,4,8),true,(137169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 65, 66, 70, 7, 9, 102],⟨areaIndex (0,7,8),true,(50537/500000)⟩⟩,
   .support 28 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [92, 64] ⟨areaIndex (0,4,9),true,(169011/500000)⟩, .regular ⟨.polynomial 29,[92, 16],⟨areaIndex (1,3,5),true,(359671/500000)⟩⟩,
   .regular ⟨.polynomial 30,[82, 20],⟨areaIndex (2,3,5),true,(359491/500000)⟩⟩, .regular ⟨.polynomial 31,[6, 106, 93],⟨areaIndex (0,1,9),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[120, 12, 90],⟨areaIndex (0,2,4),true,(30997/100000)⟩⟩, .regular ⟨.polynomial 33,[121, 5, 85],⟨areaIndex (0,2,8),true,(143537/500000)⟩⟩,
   .regular ⟨.polynomial 34,[122, 109, 25],⟨areaIndex (0,2,9),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 35,[118, 9, 82],⟨areaIndex (0,3,5),true,(315593/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(315593/1000000)⟩, ⟨areaIndex (0,2,9),true,(302991/1000000)⟩, ⟨areaIndex (0,2,8),true,(143537/500000)⟩,
   ⟨areaIndex (0,2,4),true,(30997/100000)⟩, ⟨areaIndex (0,1,9),true,(302991/1000000)⟩, ⟨areaIndex (2,3,5),true,(359491/500000)⟩,
   ⟨areaIndex (1,3,5),true,(359671/500000)⟩, ⟨areaIndex (0,4,9),true,(169011/500000)⟩, ⟨areaIndex (0,7,8),true,(50537/500000)⟩,
   ⟨areaIndex (1,4,8),true,(137169/1000000)⟩, ⟨areaIndex (0,5,8),true,(129593/1000000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[108, 17, 94],⟨areaIndex (1,2,4),true,(74387/250000)⟩⟩, .regular ⟨.polynomial 37,[104, 100, 27],⟨areaIndex (1,3,8),true,(76283/250000)⟩⟩,
   .regular ⟨.polynomial 38,[96, 93, 26],⟨areaIndex (2,4,5),true,(166131/500000)⟩⟩, .regular ⟨.polynomial 39,[96, 23, 78],⟨areaIndex (2,4,9),true,(85497/250000)⟩⟩,
   .regular ⟨.polynomial 40,[95, 92, 27],⟨areaIndex (2,5,8),true,(76373/250000)⟩⟩, .regular ⟨.polynomial 41,[82, 80, 27],⟨areaIndex (4,7,9),true,(9503/31250)⟩⟩,
   .regular ⟨.polynomial 42,[136, 123, 134, 9, 42],⟨areaIndex (0,2,5),true,(122471/1000000)⟩⟩, .regular ⟨.polynomial 43,[137, 62, 135, 6, 43],⟨areaIndex (1,2,5),true,(122901/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[113, 107, 111, 17, 23],⟨areaIndex (1,4,7),true,(6737/50000)⟩⟩, .regular ⟨.polynomial 45,[1, 105, 115, 14, 44],⟨areaIndex (1,2,3),true,(6787/62500)⟩⟩,
   .regular ⟨.polynomial 3,[0, 93, 8, 15, 76],⟨areaIndex (2,3,8),true,(231761/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 93, 17, 107, 42],⟨areaIndex (1,3,9),true,(53581/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(53581/500000)⟩, ⟨areaIndex (2,3,8),true,(231761/1000000)⟩, ⟨areaIndex (1,2,3),true,(6787/62500)⟩,
   ⟨areaIndex (1,4,7),true,(6737/50000)⟩, ⟨areaIndex (1,2,5),true,(122901/1000000)⟩, ⟨areaIndex (0,2,5),true,(122471/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(9503/31250)⟩, ⟨areaIndex (2,5,8),true,(76373/250000)⟩, ⟨areaIndex (2,4,9),true,(85497/250000)⟩,
   ⟨areaIndex (2,4,5),true,(166131/500000)⟩, ⟨areaIndex (1,3,8),true,(76283/250000)⟩, ⟨areaIndex (1,2,4),true,(74387/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[117, 95, 10, 98, 78],⟨areaIndex (3,4,8),true,(93841/1000000)⟩⟩, .regular ⟨.polynomial 48,[11, 95, 1, 96, 79],⟨areaIndex (3,8,9),true,(96041/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[143, 100, 131, 119, 51],⟨areaIndex (1,4,5),true,(106873/1000000)⟩⟩, .regular ⟨.polynomial 7,[20, 126, 97, 139, 111, 33, 50],⟨areaIndex (0,3,7),true,(2889/20000)⟩⟩,
   .regular ⟨.polynomial 50,[22, 109, 99, 15, 14, 13, 44],⟨areaIndex (1,5,8),true,(272517/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 10, 128, 14, 24, 108, 52],⟨areaIndex (0,4,7),true,(2158/15625)⟩⟩,
   .regular ⟨.polynomial 52,[21, 101, 111, 18, 20, 104, 49],⟨areaIndex (0,4,8),true,(93577/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 102, 96, 25, 118, 105, 32],⟨areaIndex (1,4,8),true,(447/3125)⟩⟩,
   .regular ⟨.polynomial 54,[5, 131, 137, 118, 148, 14, 56],⟨areaIndex (5,7,9),true,(153167/1000000)⟩⟩, .regular ⟨.polynomial 13,[32, 5, 124],⟨areaIndex (0,1,3),true,(354441/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[146, 4, 116],⟨areaIndex (0,2,4),true,(20257/62500)⟩⟩, .regular ⟨.polynomial 56,[142, 4, 10],⟨areaIndex (0,3,4),true,(140209/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(140209/500000)⟩, ⟨areaIndex (0,2,4),true,(20257/62500)⟩, ⟨areaIndex (0,1,3),true,(354441/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(153167/1000000)⟩, ⟨areaIndex (1,4,8),true,(447/3125)⟩, ⟨areaIndex (0,4,8),true,(93577/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(2158/15625)⟩, ⟨areaIndex (1,5,8),true,(272517/1000000)⟩, ⟨areaIndex (0,3,7),true,(2889/20000)⟩,
   ⟨areaIndex (1,4,5),true,(106873/1000000)⟩, ⟨areaIndex (3,8,9),true,(96041/1000000)⟩, ⟨areaIndex (3,4,8),true,(93841/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[132, 15, 118],⟨areaIndex (1,2,4),true,(16037/50000)⟩⟩, .regular ⟨.polynomial 17,[14, 118, 12],⟨areaIndex (2,3,4),true,(209301/500000)⟩⟩,
   .regular ⟨.polynomial 20,[117, 53, 5],⟨areaIndex (2,5,9),true,(181579/500000)⟩⟩, .regular ⟨.polynomial 58,[110, 13, 101],⟨areaIndex (3,5,9),true,(282041/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (0,1,3),false,(359791/500000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (0,3,4),false,(645559/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (4,5,9),false,(318421/500000)⟩⟩, .support 59 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [6, 60] ⟨areaIndex (1,2,5),true,(16227/125000)⟩,
   .support 60 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [139, 47] ⟨areaIndex (1,2,3),true,(6127/50000)⟩, .regular ⟨.polynomial 26,[38],⟨areaIndex (3,4,5),false,(140509/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (2,4,5),false,(290699/500000)⟩⟩, .regular ⟨.polynomial 27,[32],⟨areaIndex (2,3,4),false,(333869/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(333869/500000)⟩, ⟨areaIndex (2,4,5),false,(290699/500000)⟩, ⟨areaIndex (3,4,5),false,(140509/500000)⟩,
   ⟨areaIndex (1,2,3),true,(6127/50000)⟩, ⟨areaIndex (1,2,5),true,(16227/125000)⟩, ⟨areaIndex (4,5,9),false,(318421/500000)⟩,
   ⟨areaIndex (0,3,4),false,(645559/1000000)⟩, ⟨areaIndex (0,1,3),false,(359791/500000)⟩, ⟨areaIndex (3,5,9),true,(282041/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(181579/500000)⟩, ⟨areaIndex (2,3,4),true,(209301/500000)⟩, ⟨areaIndex (1,2,4),true,(16037/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 139, 20, 47, 37, 142, 132],⟨areaIndex (2,7,9),true,(120139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[109, 135, 148, 48, 156, 35, 23],⟨areaIndex (3,7,8),true,(123341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[108, 1, 149, 162, 155, 35, 116],⟨areaIndex (4,5,7),true,(153571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[109, 2, 150, 163, 49, 34, 113],⟨areaIndex (5,7,8),true,(129999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 27, 21, 159, 151, 52, 34],⟨areaIndex (7,8,9),true,(63957/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[108, 28, 21, 39, 147, 137, 37],⟨areaIndex (2,8,9),true,(177953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[108, 125, 25, 40, 9, 47],⟨areaIndex (2,3,8),true,(233071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[109, 126, 26, 41, 11, 74],⟨areaIndex (2,5,8),false,(530117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[110, 127, 27, 42, 32, 16],⟨areaIndex (3,8,9),true,(96979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[60, 7, 144, 148, 173, 45, 55],⟨areaIndex (0,5,7),true,(16877/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[61, 8, 145, 149, 151, 26],⟨areaIndex (1,4,7),true,(33923/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[78, 130, 42, 4, 14, 113],⟨areaIndex (1,3,8),false,(542573/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(542573/1000000)⟩, ⟨areaIndex (1,4,7),true,(33923/250000)⟩, ⟨areaIndex (0,5,7),true,(16877/125000)⟩,
   ⟨areaIndex (3,8,9),true,(96979/1000000)⟩, ⟨areaIndex (2,5,8),false,(530117/1000000)⟩, ⟨areaIndex (2,3,8),true,(233071/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(177953/1000000)⟩, ⟨areaIndex (7,8,9),true,(63957/500000)⟩, ⟨areaIndex (5,7,8),true,(129999/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(153571/1000000)⟩, ⟨areaIndex (3,7,8),true,(123341/1000000)⟩, ⟨areaIndex (2,7,9),true,(120139/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 139, 142, 12, 14],⟨areaIndex (3,4,7),false,(124767/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 10, 140, 143, 84, 127],⟨areaIndex (5,7,9),false,(445711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 10, 138, 141, 146, 22, 5],⟨areaIndex (3,7,9),true,(63431/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[86, 30, 14, 142, 181, 179, 55],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 129, 14, 39, 52, 169, 6],⟨areaIndex (0,5,8),true,(142379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 130, 15, 40, 158, 6],⟨areaIndex (1,4,8),true,(154839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 128, 129, 133, 36, 8, 165],⟨areaIndex (0,7,8),true,(105723/1000000)⟩⟩, .regular ⟨.polynomial 29,[154, 15],⟨areaIndex (1,3,5),true,(729849/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[144, 18],⟨areaIndex (2,3,5),true,(723191/1000000)⟩⟩, .regular ⟨.polynomial 33,[181, 2, 145],⟨areaIndex (0,2,8),true,(291723/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[182, 169, 21],⟨areaIndex (0,2,9),true,(306139/1000000)⟩⟩, .regular ⟨.polynomial 35,[178, 6, 142],⟨areaIndex (0,3,5),true,(328379/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(328379/1000000)⟩, ⟨areaIndex (0,2,9),true,(306139/1000000)⟩, ⟨areaIndex (0,2,8),true,(291723/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(723191/1000000)⟩, ⟨areaIndex (1,3,5),true,(729849/1000000)⟩, ⟨areaIndex (0,7,8),true,(105723/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(154839/1000000)⟩, ⟨areaIndex (0,5,8),true,(142379/1000000)⟩, ⟨areaIndex (0,1,7),true,(60043/500000)⟩,
   ⟨areaIndex (3,7,9),true,(63431/500000)⟩, ⟨areaIndex (5,7,9),false,(445711/1000000)⟩, ⟨areaIndex (3,4,7),false,(124767/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[168, 13, 154],⟨areaIndex (1,2,4),true,(80423/250000)⟩⟩, .regular ⟨.polynomial 37,[164, 160, 23],⟨areaIndex (1,3,8),true,(309341/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[156, 153, 23],⟨areaIndex (2,4,5),true,(339571/1000000)⟩⟩, .regular ⟨.polynomial 39,[156, 21, 138],⟨areaIndex (2,4,9),true,(363953/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[155, 152, 24],⟨areaIndex (2,5,8),true,(315999/1000000)⟩⟩, .regular ⟨.polynomial 61,[148, 20, 139],⟨areaIndex (3,5,9),true,(282979/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[143, 141, 25],⟨areaIndex (4,7,9),true,(156957/500000)⟩⟩, .regular ⟨.polynomial 44,[172, 166, 170, 13, 19],⟨areaIndex (1,4,7),true,(29099/200000)⟩⟩,
   .regular ⟨.polynomial 62,[35, 152, 173, 164, 32],⟨areaIndex (1,3,9),true,(28431/250000)⟩⟩, .regular ⟨.polynomial 3,[36, 152, 7, 12, 135],⟨areaIndex (2,3,8),true,(118721/500000)⟩⟩,
   .regular ⟨.polynomial 47,[175, 153, 8, 156, 136],⟨areaIndex (3,4,8),true,(94237/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 5, 2, 154, 137],⟨areaIndex (3,8,9),true,(99087/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(99087/1000000)⟩, ⟨areaIndex (3,4,8),true,(94237/1000000)⟩, ⟨areaIndex (2,3,8),true,(118721/500000)⟩,
   ⟨areaIndex (1,3,9),true,(28431/250000)⟩, ⟨areaIndex (1,4,7),true,(29099/200000)⟩, ⟨areaIndex (4,7,9),true,(156957/500000)⟩,
   ⟨areaIndex (3,5,9),true,(282979/1000000)⟩, ⟨areaIndex (2,5,8),true,(315999/1000000)⟩, ⟨areaIndex (2,4,9),true,(363953/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(339571/1000000)⟩, ⟨areaIndex (1,3,8),true,(309341/1000000)⟩, ⟨areaIndex (1,2,4),true,(80423/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[201, 158, 189, 177, 42],⟨areaIndex (1,4,5),true,(23041/200000)⟩⟩, .regular ⟨.polynomial 63,[178, 150, 5, 2, 24],⟨areaIndex (1,4,8),true,(78399/500000)⟩⟩,
   .regular ⟨.polynomial 64,[177, 7, 6, 23, 25],⟨areaIndex (1,7,9),true,(95481/1000000)⟩⟩, .regular ⟨.polynomial 7,[18, 186, 9, 199, 171, 29, 110],⟨areaIndex (0,3,7),true,(73599/500000)⟩⟩,
   .regular ⟨.polynomial 65,[13, 187, 154, 200, 12, 30, 111],⟨areaIndex (0,4,7),true,(73971/500000)⟩⟩, .regular ⟨.polynomial 50,[21, 170, 160, 16, 15, 14, 41],⟨areaIndex (1,5,8),true,(151883/500000)⟩⟩,
   .regular ⟨.polynomial 52,[55, 161, 171, 18, 20, 164, 109],⟨areaIndex (0,4,8),true,(19363/200000)⟩⟩, .regular ⟨.polynomial 54,[6, 190, 196, 4, 207, 12, 29],⟨areaIndex (0,1,4),true,(5473/50000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 191, 197, 5, 208, 13, 116],⟨areaIndex (5,7,9),true,(159437/1000000)⟩⟩, .regular ⟨.polynomial 13,[29, 5, 184],⟨areaIndex (0,1,3),true,(90071/250000)⟩⟩,
   .regular ⟨.polynomial 66,[30, 193, 7],⟨areaIndex (0,1,9),true,(308567/1000000)⟩⟩, .regular ⟨.polynomial 55,[207, 6, 177],⟨areaIndex (0,2,4),true,(166971/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(166971/500000)⟩, ⟨areaIndex (0,1,9),true,(308567/1000000)⟩, ⟨areaIndex (0,1,3),true,(90071/250000)⟩,
   ⟨areaIndex (5,7,9),true,(159437/1000000)⟩, ⟨areaIndex (0,1,4),true,(5473/50000)⟩, ⟨areaIndex (0,4,8),true,(19363/200000)⟩,
   ⟨areaIndex (1,5,8),true,(151883/500000)⟩, ⟨areaIndex (0,4,7),true,(73971/500000)⟩, ⟨areaIndex (0,3,7),true,(73599/500000)⟩,
   ⟨areaIndex (1,7,9),true,(95481/1000000)⟩, ⟨areaIndex (1,4,8),true,(78399/500000)⟩, ⟨areaIndex (1,4,5),true,(23041/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 56,[203, 5, 13],⟨areaIndex (0,3,4),true,(71013/250000)⟩⟩, .regular ⟨.polynomial 57,[193, 17, 179],⟨areaIndex (1,2,4),true,(66299/200000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 179, 15],⟨areaIndex (2,3,4),true,(424679/1000000)⟩⟩, .regular ⟨.polynomial 20,[178, 50, 6],⟨areaIndex (2,5,9),true,(11643/31250)⟩⟩,
   .regular ⟨.polynomial 67,[17, 50, 165],⟨areaIndex (3,4,7),true,(155289/500000)⟩⟩, .regular ⟨.polynomial 58,[172, 17, 163],⟨areaIndex (3,5,9),true,(285087/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (0,1,3),false,(178987/250000)⟩⟩, .regular ⟨.polynomial 21,[9],⟨areaIndex (0,3,4),false,(159929/250000)⟩⟩,
   .regular ⟨.polynomial 22,[12],⟨areaIndex (1,3,4),false,(44527/50000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (4,5,9),false,(19607/31250)⟩⟩,
   .support 59 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 59] ⟨areaIndex (1,2,5),true,(143097/1000000)⟩, .support 60 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [202, 47] ⟨areaIndex (1,2,3),true,(5241/40000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(5241/40000)⟩, ⟨areaIndex (1,2,5),true,(143097/1000000)⟩, ⟨areaIndex (4,5,9),false,(19607/31250)⟩,
   ⟨areaIndex (1,3,4),false,(44527/50000)⟩, ⟨areaIndex (0,3,4),false,(159929/250000)⟩, ⟨areaIndex (0,1,3),false,(178987/250000)⟩,
   ⟨areaIndex (3,5,9),true,(285087/1000000)⟩, ⟨areaIndex (3,4,7),true,(155289/500000)⟩, ⟨areaIndex (2,5,9),true,(11643/31250)⟩,
   ⟨areaIndex (2,3,4),true,(424679/1000000)⟩, ⟨areaIndex (1,2,4),true,(66299/200000)⟩, ⟨areaIndex (0,3,4),true,(71013/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[39],⟨areaIndex (3,4,5),false,(276809/1000000)⟩⟩, .regular ⟨.polynomial 27,[10],⟨areaIndex (2,4,5),false,(575321/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[35],⟨areaIndex (2,3,4),false,(660429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 202, 23, 47, 40, 205, 195],⟨areaIndex (2,7,9),true,(60343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[172, 25, 211, 48, 219, 38, 28],⟨areaIndex (3,7,8),true,(124499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[171, 1, 212, 225, 218, 38, 179],⟨areaIndex (4,5,7),true,(38653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[172, 2, 213, 226, 49, 37, 176],⟨areaIndex (5,7,8),true,(133889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 32, 24, 222, 214, 52, 36],⟨areaIndex (7,8,9),true,(407/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 15, 36, 207, 210, 200, 40],⟨areaIndex (2,7,9),true,(24259/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[12, 34, 31, 43, 211, 201, 41],⟨areaIndex (2,8,9),true,(187119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[172, 189, 28, 44, 10, 49],⟨areaIndex (2,3,8),true,(238239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[173, 190, 29, 45, 12, 138],⟨areaIndex (2,5,8),false,(262507/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(262507/500000)⟩, ⟨areaIndex (2,3,8),true,(238239/1000000)⟩, ⟨areaIndex (2,8,9),true,(187119/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(24259/200000)⟩, ⟨areaIndex (7,8,9),true,(407/3125)⟩, ⟨areaIndex (5,7,8),true,(133889/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(38653/250000)⟩, ⟨areaIndex (3,7,8),true,(124499/1000000)⟩, ⟨areaIndex (2,7,9),true,(60343/500000)⟩,
   ⟨areaIndex (2,3,4),false,(660429/1000000)⟩, ⟨areaIndex (2,4,5),false,(575321/1000000)⟩, ⟨areaIndex (3,4,5),false,(276809/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[174, 191, 30, 46, 39, 18],⟨areaIndex (3,8,9),true,(19949/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[61, 8, 208, 212, 237, 49, 56],⟨areaIndex (0,5,7),true,(141809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[62, 9, 209, 213, 215, 36],⟨areaIndex (1,4,7),true,(145831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[142, 194, 46, 4, 15, 177],⟨areaIndex (1,3,8),false,(530233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 203, 206, 13, 15],⟨areaIndex (3,4,7),false,(24583/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[15, 11, 204, 207, 148, 191],⟨areaIndex (5,7,9),false,(442803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 11, 202, 205, 210, 24, 5],⟨areaIndex (3,7,9),true,(6411/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[150, 34, 10, 206, 245, 243, 32],⟨areaIndex (0,1,7),true,(24161/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 193, 15, 45, 56, 233, 6],⟨areaIndex (0,5,8),true,(73439/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 194, 16, 46, 222, 6],⟨areaIndex (1,4,8),true,(6369/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 192, 193, 197, 41, 8, 229],⟨areaIndex (0,7,8),true,(54189/500000)⟩⟩, .regular ⟨.polynomial 29,[218, 16],⟨areaIndex (1,3,5),true,(733739/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(733739/1000000)⟩, ⟨areaIndex (0,7,8),true,(54189/500000)⟩, ⟨areaIndex (1,4,8),true,(6369/40000)⟩,
   ⟨areaIndex (0,5,8),true,(73439/500000)⟩, ⟨areaIndex (0,1,7),true,(24161/200000)⟩, ⟨areaIndex (3,7,9),true,(6411/50000)⟩,
   ⟨areaIndex (5,7,9),false,(442803/1000000)⟩, ⟨areaIndex (3,4,7),false,(24583/50000)⟩, ⟨areaIndex (1,3,8),false,(530233/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(145831/1000000)⟩, ⟨areaIndex (0,5,7),true,(141809/1000000)⟩, ⟨areaIndex (3,8,9),true,(19949/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[208, 19],⟨areaIndex (2,3,5),true,(724349/1000000)⟩⟩, .regular ⟨.polynomial 33,[245, 2, 209],⟨areaIndex (0,2,8),true,(147189/500000)⟩⟩,
   .regular ⟨.polynomial 35,[241, 5, 205],⟨areaIndex (0,3,5),true,(166439/500000)⟩⟩, .regular ⟨.polynomial 36,[231, 12, 217],⟨areaIndex (1,2,4),true,(331831/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[227, 223, 23],⟨areaIndex (1,3,8),true,(310499/1000000)⟩⟩, .regular ⟨.polynomial 38,[219, 216, 23],⟨areaIndex (2,4,5),true,(85153/250000)⟩⟩,
   .regular ⟨.polynomial 39,[219, 20, 201],⟨areaIndex (2,4,9),true,(373119/1000000)⟩⟩, .regular ⟨.polynomial 40,[218, 215, 24],⟨areaIndex (2,5,8),true,(319889/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[211, 19, 202],⟨areaIndex (3,5,9),true,(57149/200000)⟩⟩, .regular ⟨.polynomial 41,[206, 204, 25],⟨areaIndex (4,7,9),true,(3953/12500)⟩⟩,
   .regular ⟨.polynomial 44,[235, 229, 233, 12, 18],⟨areaIndex (1,4,7),true,(149651/1000000)⟩⟩, .regular ⟨.polynomial 3,[35, 214, 6, 10, 197],⟨areaIndex (2,3,8),true,(29931/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(29931/125000)⟩, ⟨areaIndex (1,4,7),true,(149651/1000000)⟩, ⟨areaIndex (4,7,9),true,(3953/12500)⟩,
   ⟨areaIndex (3,5,9),true,(57149/200000)⟩, ⟨areaIndex (2,5,8),true,(319889/1000000)⟩, ⟨areaIndex (2,4,9),true,(373119/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(85153/250000)⟩, ⟨areaIndex (1,3,8),true,(310499/1000000)⟩, ⟨areaIndex (1,2,4),true,(331831/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(166439/500000)⟩, ⟨areaIndex (0,2,8),true,(147189/500000)⟩, ⟨areaIndex (2,3,5),true,(724349/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 46,[36, 3, 12, 228, 163],⟨areaIndex (1,3,9),true,(116513/1000000)⟩⟩, .regular ⟨.polynomial 47,[238, 216, 8, 219, 199],⟨areaIndex (3,4,8),true,(18869/200000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 5, 1, 217, 200],⟨areaIndex (3,8,9),true,(100547/1000000)⟩⟩, .regular ⟨.polynomial 49,[55, 221, 252, 240, 43],⟨areaIndex (1,4,5),true,(29201/250000)⟩⟩,
   .regular ⟨.polynomial 63,[241, 213, 5, 2, 23],⟨areaIndex (1,4,8),true,(15999/100000)⟩⟩, .regular ⟨.polynomial 64,[240, 7, 6, 22, 24],⟨areaIndex (1,7,9),true,(19769/200000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 249, 9, 262, 234, 28, 173],⟨areaIndex (0,3,7),true,(148581/1000000)⟩⟩, .regular ⟨.polynomial 65,[13, 250, 217, 263, 12, 29, 174],⟨areaIndex (0,4,7),true,(38327/250000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 233, 223, 16, 15, 14, 41],⟨areaIndex (1,5,8),true,(77547/250000)⟩⟩, .regular ⟨.polynomial 52,[57, 224, 234, 18, 19, 227, 172],⟨areaIndex (0,4,8),true,(98557/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 253, 259, 4, 270, 12, 28],⟨areaIndex (0,1,4),true,(11171/100000)⟩⟩, .regular ⟨.polynomial 54,[7, 254, 260, 5, 271, 13, 179],⟨areaIndex (5,7,9),true,(40413/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(40413/250000)⟩, ⟨areaIndex (0,1,4),true,(11171/100000)⟩, ⟨areaIndex (0,4,8),true,(98557/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(77547/250000)⟩, ⟨areaIndex (0,4,7),true,(38327/250000)⟩, ⟨areaIndex (0,3,7),true,(148581/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(19769/200000)⟩, ⟨areaIndex (1,4,8),true,(15999/100000)⟩, ⟨areaIndex (1,4,5),true,(29201/250000)⟩,
   ⟨areaIndex (3,8,9),true,(100547/1000000)⟩, ⟨areaIndex (3,4,8),true,(18869/200000)⟩, ⟨areaIndex (1,3,9),true,(116513/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 13,[28, 5, 247],⟨areaIndex (0,1,3),true,(181193/500000)⟩⟩, .regular ⟨.polynomial 66,[29, 256, 7],⟨areaIndex (0,1,9),true,(6253/20000)⟩⟩,
   .regular ⟨.polynomial 55,[270, 6, 240],⟨areaIndex (0,2,4),true,(84827/250000)⟩⟩, .regular ⟨.polynomial 57,[255, 16, 241],⟨areaIndex (1,2,4),true,(335651/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 241, 14],⟨areaIndex (2,3,4),true,(426793/1000000)⟩⟩, .regular ⟨.polynomial 20,[240, 44, 5],⟨areaIndex (2,5,9),true,(375947/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[16, 49, 227],⟨areaIndex (3,4,7),true,(77961/250000)⟩⟩, .regular ⟨.polynomial 58,[234, 16, 225],⟨areaIndex (3,5,9),true,(286547/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (0,3,4),false,(318807/500000)⟩⟩, .regular ⟨.polynomial 22,[10],⟨areaIndex (1,3,4),false,(88829/100000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(624053/1000000)⟩⟩, .support 59 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 57] ⟨areaIndex (1,2,5),true,(29377/200000)⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(29377/200000)⟩, ⟨areaIndex (4,5,9),false,(624053/1000000)⟩, ⟨areaIndex (1,3,4),false,(88829/100000)⟩,
   ⟨areaIndex (0,3,4),false,(318807/500000)⟩, ⟨areaIndex (3,5,9),true,(286547/1000000)⟩, ⟨areaIndex (3,4,7),true,(77961/250000)⟩,
   ⟨areaIndex (2,5,9),true,(375947/1000000)⟩, ⟨areaIndex (2,3,4),true,(426793/1000000)⟩, ⟨areaIndex (1,2,4),true,(335651/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(84827/250000)⟩, ⟨areaIndex (0,1,9),true,(6253/20000)⟩, ⟨areaIndex (0,1,3),true,(181193/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.support 60 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [263, 44] ⟨areaIndex (1,2,3),true,(134391/1000000)⟩, .regular ⟨.polynomial 26,[36],⟨areaIndex (3,4,5),false,(275651/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9],⟨areaIndex (2,4,5),false,(573207/1000000)⟩⟩, .regular ⟨.polynomial 27,[33],⟨areaIndex (2,3,4),false,(164847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[232, 22, 271, 44, 279, 35, 25],⟨areaIndex (3,7,8),true,(24987/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[231, 56, 272, 285, 278, 35, 239],⟨areaIndex (4,5,7),true,(154761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[232, 57, 273, 286, 45, 34, 236],⟨areaIndex (5,7,8),true,(5413/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 29, 21, 282, 274, 48, 33],⟨areaIndex (7,8,9),true,(32751/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 13, 33, 267, 270, 260, 37],⟨areaIndex (2,7,9),true,(122327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[11, 31, 28, 40, 271, 261, 38],⟨areaIndex (2,8,9),true,(95457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[232, 249, 25, 41, 9, 45],⟨areaIndex (2,3,8),true,(59941/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[233, 250, 26, 42, 11, 198],⟨areaIndex (2,5,8),false,(261799/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(261799/500000)⟩, ⟨areaIndex (2,3,8),true,(59941/250000)⟩, ⟨areaIndex (2,8,9),true,(95457/500000)⟩,
   ⟨areaIndex (2,7,9),true,(122327/1000000)⟩, ⟨areaIndex (7,8,9),true,(32751/250000)⟩, ⟨areaIndex (5,7,8),true,(5413/40000)⟩,
   ⟨areaIndex (4,5,7),true,(154761/1000000)⟩, ⟨areaIndex (3,7,8),true,(24987/200000)⟩, ⟨areaIndex (2,3,4),false,(164847/250000)⟩,
   ⟨areaIndex (2,4,5),false,(573207/1000000)⟩, ⟨areaIndex (3,4,5),false,(275651/1000000)⟩, ⟨areaIndex (1,2,3),true,(134391/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[234, 251, 27, 43, 35, 16],⟨areaIndex (3,8,9),true,(100799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[57, 8, 268, 272, 297, 46, 52],⟨areaIndex (0,5,7),true,(144523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[58, 9, 269, 273, 275, 33],⟨areaIndex (1,4,7),true,(29957/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[202, 254, 43, 4, 14, 237],⟨areaIndex (1,3,8),false,(525641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 10, 263, 266, 12, 14],⟨areaIndex (3,4,7),false,(490147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 11, 264, 267, 208, 251],⟨areaIndex (5,7,9),false,(441777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 11, 262, 265, 270, 22, 5],⟨areaIndex (3,7,9),true,(64381/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[210, 31, 10, 266, 305, 303, 29],⟨areaIndex (0,1,7),true,(30333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 253, 15, 42, 53, 293, 6],⟨areaIndex (0,5,8),true,(148431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 254, 16, 43, 282, 6],⟨areaIndex (1,4,8),true,(160509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 252, 253, 257, 38, 8, 289],⟨areaIndex (0,7,8),true,(21933/200000)⟩⟩, .regular ⟨.polynomial 29,[278, 16],⟨areaIndex (1,3,5),true,(29407/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(29407/40000)⟩, ⟨areaIndex (0,7,8),true,(21933/200000)⟩, ⟨areaIndex (1,4,8),true,(160509/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(148431/1000000)⟩, ⟨areaIndex (0,1,7),true,(30333/250000)⟩, ⟨areaIndex (3,7,9),true,(64381/500000)⟩,
   ⟨areaIndex (5,7,9),false,(441777/1000000)⟩, ⟨areaIndex (3,4,7),false,(490147/1000000)⟩, ⟨areaIndex (1,3,8),false,(525641/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(29957/200000)⟩, ⟨areaIndex (0,5,7),true,(144523/1000000)⟩, ⟨areaIndex (3,8,9),true,(100799/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 30,[268, 19],⟨areaIndex (2,3,5),true,(144957/200000)⟩⟩, .regular ⟨.polynomial 33,[305, 2, 269],⟨areaIndex (0,2,8),true,(59133/200000)⟩⟩,
   .regular ⟨.polynomial 35,[301, 5, 265],⟨areaIndex (0,3,5),true,(334431/1000000)⟩⟩, .regular ⟨.polynomial 36,[291, 12, 277],⟨areaIndex (1,2,4),true,(67157/200000)⟩⟩,
   .regular ⟨.polynomial 37,[287, 283, 23],⟨areaIndex (1,3,8),true,(62187/200000)⟩⟩, .regular ⟨.polynomial 38,[279, 276, 23],⟨areaIndex (2,4,5),true,(340761/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[279, 20, 261],⟨areaIndex (2,4,9),true,(188457/500000)⟩⟩, .regular ⟨.polynomial 40,[278, 275, 24],⟨areaIndex (2,5,8),true,(12853/40000)⟩⟩,
   .regular ⟨.polynomial 61,[271, 19, 262],⟨areaIndex (3,5,9),true,(286799/1000000)⟩⟩, .regular ⟨.polynomial 41,[266, 264, 25],⟨areaIndex (4,7,9),true,(79251/250000)⟩⟩,
   .regular ⟨.polynomial 44,[295, 289, 293, 12, 18],⟨areaIndex (1,4,7),true,(30237/200000)⟩⟩, .regular ⟨.polynomial 3,[34, 274, 6, 10, 257],⟨areaIndex (2,3,8),true,(12011/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(12011/50000)⟩, ⟨areaIndex (1,4,7),true,(30237/200000)⟩, ⟨areaIndex (4,7,9),true,(79251/250000)⟩,
   ⟨areaIndex (3,5,9),true,(286799/1000000)⟩, ⟨areaIndex (2,5,8),true,(12853/40000)⟩, ⟨areaIndex (2,4,9),true,(188457/500000)⟩,
   ⟨areaIndex (2,4,5),true,(340761/1000000)⟩, ⟨areaIndex (1,3,8),true,(62187/200000)⟩, ⟨areaIndex (1,2,4),true,(67157/200000)⟩,
   ⟨areaIndex (0,3,5),true,(334431/1000000)⟩, ⟨areaIndex (0,2,8),true,(59133/200000)⟩, ⟨areaIndex (2,3,5),true,(144957/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 46,[35, 3, 12, 288, 223],⟨areaIndex (1,3,9),true,(117877/1000000)⟩⟩, .regular ⟨.polynomial 47,[298, 276, 8, 279, 259],⟨areaIndex (3,4,8),true,(47193/500000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 5, 1, 277, 260],⟨areaIndex (3,8,9),true,(25283/250000)⟩⟩, .regular ⟨.polynomial 49,[52, 281, 312, 300, 42],⟨areaIndex (1,4,5),true,(117517/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[301, 273, 5, 2, 23],⟨areaIndex (1,4,8),true,(20099/125000)⟩⟩, .regular ⟨.polynomial 64,[300, 7, 6, 22, 24],⟨areaIndex (1,7,9),true,(12483/125000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 309, 9, 322, 294, 28, 233],⟨areaIndex (0,3,7),true,(149123/1000000)⟩⟩, .regular ⟨.polynomial 65,[13, 310, 277, 323, 12, 29, 234],⟨areaIndex (0,4,7),true,(155493/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 293, 283, 16, 15, 14, 40],⟨areaIndex (1,5,8),true,(155867/500000)⟩⟩, .regular ⟨.polynomial 52,[54, 284, 294, 18, 19, 287, 232],⟨areaIndex (0,4,8),true,(49699/500000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 313, 319, 4, 330, 12, 28],⟨areaIndex (0,1,4),true,(22499/200000)⟩⟩, .regular ⟨.polynomial 54,[7, 314, 320, 5, 331, 13, 239],⟨areaIndex (5,7,9),true,(162411/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(162411/1000000)⟩, ⟨areaIndex (0,1,4),true,(22499/200000)⟩, ⟨areaIndex (0,4,8),true,(49699/500000)⟩,
   ⟨areaIndex (1,5,8),true,(155867/500000)⟩, ⟨areaIndex (0,4,7),true,(155493/1000000)⟩, ⟨areaIndex (0,3,7),true,(149123/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(12483/125000)⟩, ⟨areaIndex (1,4,8),true,(20099/125000)⟩, ⟨areaIndex (1,4,5),true,(117517/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(25283/250000)⟩, ⟨areaIndex (3,4,8),true,(47193/500000)⟩, ⟨areaIndex (1,3,9),true,(117877/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 13,[28, 5, 307],⟨areaIndex (0,1,3),true,(72691/200000)⟩⟩, .regular ⟨.polynomial 66,[29, 316, 7],⟨areaIndex (0,1,9),true,(78549/250000)⟩⟩,
   .regular ⟨.polynomial 55,[330, 6, 300],⟨areaIndex (0,2,4),true,(341493/1000000)⟩⟩, .regular ⟨.polynomial 57,[315, 16, 301],⟨areaIndex (1,2,4),true,(67437/200000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 301, 14],⟨areaIndex (2,3,4),true,(213803/500000)⟩⟩, .regular ⟨.polynomial 20,[300, 44, 5],⟨areaIndex (2,5,9),true,(188869/500000)⟩⟩,
   .regular ⟨.polynomial 67,[16, 49, 287],⟨areaIndex (3,4,7),true,(312321/1000000)⟩⟩, .regular ⟨.polynomial 58,[294, 16, 285],⟨areaIndex (3,5,9),true,(71783/250000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (0,3,4),false,(127309/200000)⟩⟩, .regular ⟨.polynomial 22,[10],⟨areaIndex (1,3,4),false,(177501/200000)⟩⟩,
   .regular ⟨.polynomial 68,[28],⟨areaIndex (2,4,9),false,(659239/1000000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (4,5,9),false,(311131/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(311131/500000)⟩, ⟨areaIndex (2,4,9),false,(659239/1000000)⟩, ⟨areaIndex (1,3,4),false,(177501/200000)⟩,
   ⟨areaIndex (0,3,4),false,(127309/200000)⟩, ⟨areaIndex (3,5,9),true,(71783/250000)⟩, ⟨areaIndex (3,4,7),true,(312321/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(188869/500000)⟩, ⟨areaIndex (2,3,4),true,(213803/500000)⟩, ⟨areaIndex (1,2,4),true,(67437/200000)⟩,
   ⟨areaIndex (0,2,4),true,(341493/1000000)⟩, ⟨areaIndex (0,1,9),true,(78549/250000)⟩, ⟨areaIndex (0,1,3),true,(72691/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 59 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 57] ⟨areaIndex (1,2,5),true,(148253/1000000)⟩, .support 60 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [324, 45] ⟨areaIndex (1,2,3),true,(135643/1000000)⟩,
   .regular ⟨.polynomial 26,[37],⟨areaIndex (3,4,5),false,(55043/200000)⟩⟩, .regular ⟨.polynomial 27,[10],⟨areaIndex (2,4,5),false,(286197/500000)⟩⟩,
   .regular ⟨.polynomial 27,[34],⟨areaIndex (2,3,4),false,(659239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[293, 23, 332, 45, 340, 36, 26],⟨areaIndex (3,7,8),true,(125109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[292, 57, 333, 346, 339, 36, 300],⟨areaIndex (4,5,7),true,(77391/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[293, 58, 334, 347, 46, 35, 297],⟨areaIndex (5,7,8),true,(67953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 30, 22, 343, 335, 49, 34],⟨areaIndex (7,8,9),true,(131311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 14, 34, 328, 331, 321, 38],⟨areaIndex (2,7,9),true,(491/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[12, 32, 29, 41, 332, 322, 39],⟨areaIndex (2,8,9),true,(48117/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[293, 310, 26, 42, 9, 46],⟨areaIndex (2,3,8),true,(120169/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(120169/500000)⟩, ⟨areaIndex (2,8,9),true,(48117/250000)⟩, ⟨areaIndex (2,7,9),true,(491/4000)⟩,
   ⟨areaIndex (7,8,9),true,(131311/1000000)⟩, ⟨areaIndex (5,7,8),true,(67953/500000)⟩, ⟨areaIndex (4,5,7),true,(77391/500000)⟩,
   ⟨areaIndex (3,7,8),true,(125109/1000000)⟩, ⟨areaIndex (2,3,4),false,(659239/1000000)⟩, ⟨areaIndex (2,4,5),false,(286197/500000)⟩,
   ⟨areaIndex (3,4,5),false,(55043/200000)⟩, ⟨areaIndex (1,2,3),true,(135643/1000000)⟩, ⟨areaIndex (1,2,5),true,(148253/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[294, 311, 27, 43, 11, 259],⟨areaIndex (2,5,8),false,(52307/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[295, 312, 28, 44, 36, 17],⟨areaIndex (3,8,9),true,(101237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[58, 8, 329, 333, 358, 47, 53],⟨areaIndex (0,5,7),true,(72761/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[59, 9, 330, 334, 336, 34],⟨areaIndex (1,4,7),true,(30247/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[263, 315, 44, 4, 14, 298],⟨areaIndex (1,3,8),false,(104789/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 10, 324, 327, 12, 14],⟨areaIndex (3,4,7),false,(97947/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 11, 325, 328, 269, 312],⟨areaIndex (5,7,9),false,(22069/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[20, 310, 8, 328, 14, 331],⟨areaIndex (2,3,8),false,(11503/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[7, 12, 324, 327, 0, 319],⟨areaIndex (3,7,8),false,(27997/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 13, 325, 328, 333, 25, 7],⟨areaIndex (3,7,9),true,(6449/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[273, 34, 12, 329, 368, 366, 32],⟨areaIndex (0,1,7),true,(121531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 316, 17, 45, 56, 356, 8],⟨areaIndex (0,5,8),true,(148969/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(148969/1000000)⟩, ⟨areaIndex (0,1,7),true,(121531/1000000)⟩, ⟨areaIndex (3,7,9),true,(6449/50000)⟩,
   ⟨areaIndex (3,7,8),false,(27997/100000)⟩, ⟨areaIndex (2,3,8),false,(11503/25000)⟩, ⟨areaIndex (5,7,9),false,(22069/50000)⟩,
   ⟨areaIndex (3,4,7),false,(97947/200000)⟩, ⟨areaIndex (1,3,8),false,(104789/200000)⟩, ⟨areaIndex (1,4,7),true,(30247/200000)⟩,
   ⟨areaIndex (0,5,7),true,(72761/500000)⟩, ⟨areaIndex (3,8,9),true,(101237/1000000)⟩, ⟨areaIndex (2,5,8),false,(52307/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[6, 317, 18, 46, 345, 8],⟨areaIndex (1,4,8),true,(20117/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 315, 316, 320, 41, 10, 352],⟨areaIndex (0,7,8),true,(110189/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[341, 18],⟨areaIndex (1,3,5),true,(183939/250000)⟩⟩, .regular ⟨.polynomial 30,[331, 21],⟨areaIndex (2,3,5),true,(724959/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[368, 2, 332],⟨areaIndex (0,2,8),true,(296189/1000000)⟩⟩, .regular ⟨.polynomial 35,[364, 5, 328],⟨areaIndex (0,3,5),true,(334969/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[354, 14, 340],⟨areaIndex (1,2,4),true,(67447/200000)⟩⟩, .regular ⟨.polynomial 37,[350, 346, 25],⟨areaIndex (1,3,8),true,(311109/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[20, 341, 54],⟨areaIndex (2,3,4),true,(106931/250000)⟩⟩, .regular ⟨.polynomial 38,[343, 340, 26],⟨areaIndex (2,4,5),true,(170391/500000)⟩⟩,
   .regular ⟨.polynomial 39,[343, 23, 325],⟨areaIndex (2,4,9),true,(94617/250000)⟩⟩, .regular ⟨.polynomial 40,[342, 339, 27],⟨areaIndex (2,5,8),true,(160953/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(160953/500000)⟩, ⟨areaIndex (2,4,9),true,(94617/250000)⟩, ⟨areaIndex (2,4,5),true,(170391/500000)⟩,
   ⟨areaIndex (2,3,4),true,(106931/250000)⟩, ⟨areaIndex (1,3,8),true,(311109/1000000)⟩, ⟨areaIndex (1,2,4),true,(67447/200000)⟩,
   ⟨areaIndex (0,3,5),true,(334969/1000000)⟩, ⟨areaIndex (0,2,8),true,(296189/1000000)⟩, ⟨areaIndex (2,3,5),true,(724959/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(183939/250000)⟩, ⟨areaIndex (0,7,8),true,(110189/1000000)⟩, ⟨areaIndex (1,4,8),true,(20117/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 70,[343, 26, 48],⟨areaIndex (2,5,9),true,(378161/1000000)⟩⟩, .regular ⟨.polynomial 61,[336, 23, 327],⟨areaIndex (3,5,9),true,(287237/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[331, 329, 29],⟨areaIndex (4,7,9),true,(317311/1000000)⟩⟩, .regular ⟨.polynomial 44,[360, 354, 358, 14, 22],⟨areaIndex (1,4,7),true,(607/4000)⟩⟩,
   .regular ⟨.polynomial 71,[7, 347, 12, 350, 36],⟨areaIndex (2,3,7),true,(93641/500000)⟩⟩, .regular ⟨.polynomial 72,[351, 4, 6, 348, 37],⟨areaIndex (2,7,9),true,(122933/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[40, 341, 10, 14, 324],⟨areaIndex (2,3,8),true,(6013/25000)⟩⟩, .regular ⟨.polynomial 46,[41, 5, 16, 355, 290],⟨areaIndex (1,3,9),true,(59199/500000)⟩⟩,
   .regular ⟨.polynomial 47,[365, 343, 12, 346, 326],⟨areaIndex (3,4,8),true,(94403/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 7, 1, 344, 327],⟨areaIndex (3,8,9),true,(101369/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[59, 348, 379, 367, 49],⟨areaIndex (1,4,5),true,(117829/1000000)⟩⟩, .regular ⟨.polynomial 63,[368, 340, 7, 2, 29],⟨areaIndex (1,4,8),true,(161041/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(161041/1000000)⟩, ⟨areaIndex (1,4,5),true,(117829/1000000)⟩, ⟨areaIndex (3,8,9),true,(101369/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(94403/1000000)⟩, ⟨areaIndex (1,3,9),true,(59199/500000)⟩, ⟨areaIndex (2,3,8),true,(6013/25000)⟩,
   ⟨areaIndex (2,7,9),true,(122933/1000000)⟩, ⟨areaIndex (2,3,7),true,(93641/500000)⟩, ⟨areaIndex (1,4,7),true,(607/4000)⟩,
   ⟨areaIndex (4,7,9),true,(317311/1000000)⟩, ⟨areaIndex (3,5,9),true,(287237/1000000)⟩, ⟨areaIndex (2,5,9),true,(378161/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 73,[367, 352, 363, 7, 27],⟨areaIndex (1,2,7),true,(93103/1000000)⟩⟩, .regular ⟨.polynomial 64,[368, 10, 9, 27, 31],⟨areaIndex (1,7,9),true,(50111/500000)⟩⟩,
   .regular ⟨.polynomial 7,[22, 377, 12, 390, 362, 35, 301],⟨areaIndex (0,3,7),true,(149331/1000000)⟩⟩, .regular ⟨.polynomial 65,[17, 378, 345, 391, 16, 36, 302],⟨areaIndex (0,4,7),true,(156331/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[25, 361, 351, 21, 20, 18, 47],⟨areaIndex (1,5,8),true,(312191/1000000)⟩⟩, .regular ⟨.polynomial 52,[62, 352, 362, 23, 24, 355, 300],⟨areaIndex (0,4,8),true,(99731/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 381, 387, 4, 398, 15, 35],⟨areaIndex (0,1,4),true,(56401/500000)⟩⟩, .regular ⟨.polynomial 54,[8, 382, 388, 5, 399, 16, 307],⟨areaIndex (5,7,9),true,(40677/250000)⟩⟩,
   .regular ⟨.polynomial 13,[33, 5, 375],⟨areaIndex (0,1,3),true,(181931/500000)⟩⟩, .regular ⟨.polynomial 66,[34, 384, 7],⟨areaIndex (0,1,9),true,(314753/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[398, 6, 368],⟨areaIndex (0,2,4),true,(342331/1000000)⟩⟩, .regular ⟨.polynomial 57,[10, 19, 369],⟨areaIndex (1,2,4),true,(337853/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(337853/1000000)⟩, ⟨areaIndex (0,2,4),true,(342331/1000000)⟩, ⟨areaIndex (0,1,9),true,(314753/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(181931/500000)⟩, ⟨areaIndex (5,7,9),true,(40677/250000)⟩, ⟨areaIndex (0,1,4),true,(56401/500000)⟩,
   ⟨areaIndex (0,4,8),true,(99731/1000000)⟩, ⟨areaIndex (1,5,8),true,(312191/1000000)⟩, ⟨areaIndex (0,4,7),true,(156331/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(149331/1000000)⟩, ⟨areaIndex (1,7,9),true,(50111/500000)⟩, ⟨areaIndex (1,2,7),true,(93103/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 74,[11, 375, 364],⟨areaIndex (1,2,8),true,(279103/1000000)⟩⟩, .regular ⟨.polynomial 17,[18, 370, 16],⟨areaIndex (2,3,4),true,(427923/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[369, 20, 6],⟨areaIndex (2,5,9),true,(378641/1000000)⟩⟩, .regular ⟨.polynomial 58,[362, 17, 353],⟨areaIndex (3,5,9),true,(287369/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (0,3,4),false,(318069/500000)⟩⟩, .regular ⟨.polynomial 22,[10],⟨areaIndex (1,3,4),false,(443599/500000)⟩⟩,
   .regular ⟨.polynomial 68,[32],⟨areaIndex (2,4,9),false,(329609/500000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(621359/1000000)⟩⟩,
   .support 59 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 64] ⟨areaIndex (1,2,5),true,(29763/200000)⟩, .support 60 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 52] ⟨areaIndex (1,2,3),true,(34039/250000)⟩,
   .regular ⟨.polynomial 26,[42],⟨areaIndex (3,4,5),false,(275041/1000000)⟩⟩, .regular ⟨.polynomial 27,[9],⟨areaIndex (2,4,5),false,(572077/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(572077/1000000)⟩, ⟨areaIndex (3,4,5),false,(275041/1000000)⟩, ⟨areaIndex (1,2,3),true,(34039/250000)⟩,
   ⟨areaIndex (1,2,5),true,(29763/200000)⟩, ⟨areaIndex (4,5,9),false,(621359/1000000)⟩, ⟨areaIndex (2,4,9),false,(329609/500000)⟩,
   ⟨areaIndex (1,3,4),false,(443599/500000)⟩, ⟨areaIndex (0,3,4),false,(318069/500000)⟩, ⟨areaIndex (3,5,9),true,(287369/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(378641/1000000)⟩, ⟨areaIndex (2,3,4),true,(427923/1000000)⟩, ⟨areaIndex (1,2,8),true,(279103/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 27,[38],⟨areaIndex (2,3,4),false,(329609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[361, 23, 400, 50, 408, 41, 27],⟨areaIndex (3,7,8),true,(125179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[360, 32, 401, 414, 407, 40, 368],⟨areaIndex (4,5,7),true,(30957/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[361, 33, 402, 415, 51, 39, 365],⟨areaIndex (5,7,8),true,(136141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 31, 22, 411, 403, 54, 37],⟨areaIndex (7,8,9),true,(131433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[11, 32, 29, 45, 399, 389, 42],⟨areaIndex (2,8,9),true,(193103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[360, 377, 25, 46, 8, 50],⟨areaIndex (2,3,8),true,(30071/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[361, 378, 26, 47, 10, 326],⟨areaIndex (2,5,8),false,(261429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[362, 379, 27, 48, 36, 16],⟨areaIndex (3,8,9),true,(10141/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[64, 7, 396, 400, 425, 51, 57],⟨areaIndex (0,5,7),true,(145883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[65, 8, 397, 401, 403, 34],⟨areaIndex (1,4,7),true,(151769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[330, 382, 47, 4, 13, 365],⟨areaIndex (1,3,8),false,(261629/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(261629/500000)⟩, ⟨areaIndex (1,4,7),true,(151769/1000000)⟩, ⟨areaIndex (0,5,7),true,(145883/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(10141/100000)⟩, ⟨areaIndex (2,5,8),false,(261429/500000)⟩, ⟨areaIndex (2,3,8),true,(30071/125000)⟩,
   ⟨areaIndex (2,8,9),true,(193103/1000000)⟩, ⟨areaIndex (7,8,9),true,(131433/1000000)⟩, ⟨areaIndex (5,7,8),true,(136141/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(30957/200000)⟩, ⟨areaIndex (3,7,8),true,(125179/1000000)⟩, ⟨areaIndex (2,3,4),false,(329609/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[12, 9, 391, 394, 49, 21],⟨areaIndex (2,7,9),true,(123079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 10, 392, 395, 12, 14],⟨areaIndex (3,4,7),false,(244799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 11, 393, 396, 337, 380],⟨areaIndex (5,7,9),false,(17649/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[20, 378, 9, 396, 14, 399],⟨areaIndex (2,3,8),false,(230049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[8, 12, 392, 395, 0, 387],⟨areaIndex (3,7,8),false,(279883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 13, 393, 396, 401, 25, 8],⟨areaIndex (3,7,9),true,(32267/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[341, 34, 5, 397, 436, 434, 32],⟨areaIndex (0,1,7),true,(121603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 384, 17, 46, 61, 424, 9],⟨areaIndex (0,5,8),true,(149159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[6, 385, 18, 47, 413, 9],⟨areaIndex (1,4,8),true,(16109/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 383, 384, 388, 41, 11, 420],⟨areaIndex (0,7,8),true,(110393/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[409, 18],⟨areaIndex (1,3,5),true,(735991/1000000)⟩⟩, .regular ⟨.polynomial 30,[399, 21],⟨areaIndex (2,3,5),true,(725029/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(725029/1000000)⟩, ⟨areaIndex (1,3,5),true,(735991/1000000)⟩, ⟨areaIndex (0,7,8),true,(110393/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(16109/100000)⟩, ⟨areaIndex (0,5,8),true,(149159/1000000)⟩, ⟨areaIndex (0,1,7),true,(121603/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(32267/250000)⟩, ⟨areaIndex (3,7,8),false,(279883/1000000)⟩, ⟨areaIndex (2,3,8),false,(230049/500000)⟩,
   ⟨areaIndex (5,7,9),false,(17649/40000)⟩, ⟨areaIndex (3,4,7),false,(244799/500000)⟩, ⟨areaIndex (2,7,9),true,(123079/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 33,[436, 2, 400],⟨areaIndex (0,2,8),true,(296393/1000000)⟩⟩, .regular ⟨.polynomial 35,[432, 5, 396],⟨areaIndex (0,3,5),true,(335159/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[49, 15, 408],⟨areaIndex (1,2,4),true,(21117/62500)⟩⟩, .regular ⟨.polynomial 37,[418, 414, 25],⟨areaIndex (1,3,8),true,(311179/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[21, 409, 55],⟨areaIndex (2,3,4),true,(427971/1000000)⟩⟩, .regular ⟨.polynomial 38,[411, 408, 26],⟨areaIndex (2,4,5),true,(68157/200000)⟩⟩,
   .regular ⟨.polynomial 39,[411, 24, 393],⟨areaIndex (2,4,9),true,(379103/1000000)⟩⟩, .regular ⟨.polynomial 40,[410, 407, 27],⟨areaIndex (2,5,8),true,(322141/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[411, 19, 48],⟨areaIndex (2,5,9),true,(378787/1000000)⟩⟩, .regular ⟨.polynomial 61,[404, 24, 395],⟨areaIndex (3,5,9),true,(28741/100000)⟩⟩,
   .regular ⟨.polynomial 41,[399, 397, 29],⟨areaIndex (4,7,9),true,(317433/1000000)⟩⟩, .regular ⟨.polynomial 44,[428, 422, 426, 14, 23],⟨areaIndex (1,4,7),true,(151977/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(151977/1000000)⟩, ⟨areaIndex (4,7,9),true,(317433/1000000)⟩, ⟨areaIndex (3,5,9),true,(28741/100000)⟩,
   ⟨areaIndex (2,5,9),true,(378787/1000000)⟩, ⟨areaIndex (2,5,8),true,(322141/1000000)⟩, ⟨areaIndex (2,4,9),true,(379103/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(68157/200000)⟩, ⟨areaIndex (2,3,4),true,(427971/1000000)⟩, ⟨areaIndex (1,3,8),true,(311179/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(21117/62500)⟩, ⟨areaIndex (0,3,5),true,(335159/1000000)⟩, ⟨areaIndex (0,2,8),true,(296393/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 71,[7, 415, 12, 418, 36],⟨areaIndex (2,3,7),true,(93719/500000)⟩⟩, .regular ⟨.polynomial 72,[419, 4, 6, 416, 37],⟨areaIndex (2,7,9),true,(61603/500000)⟩⟩,
   .regular ⟨.polynomial 3,[40, 409, 10, 14, 392],⟨areaIndex (2,3,8),true,(240641/1000000)⟩⟩, .regular ⟨.polynomial 46,[41, 5, 16, 423, 358],⟨areaIndex (1,3,9),true,(11861/100000)⟩⟩,
   .regular ⟨.polynomial 47,[433, 411, 12, 414, 394],⟨areaIndex (3,4,8),true,(94409/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 7, 1, 412, 395],⟨areaIndex (3,8,9),true,(12683/125000)⟩⟩,
   .regular ⟨.polynomial 49,[59, 416, 447, 435, 49],⟨areaIndex (1,4,5),true,(2359/20000)⟩⟩, .regular ⟨.polynomial 63,[436, 408, 7, 2, 29],⟨areaIndex (1,4,8),true,(40283/250000)⟩⟩,
   .regular ⟨.polynomial 73,[435, 420, 431, 7, 27],⟨areaIndex (1,2,7),true,(1456/15625)⟩⟩, .regular ⟨.polynomial 64,[436, 10, 9, 27, 31],⟨areaIndex (1,7,9),true,(100361/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[22, 445, 12, 458, 430, 36, 369],⟨areaIndex (0,3,7),true,(149409/1000000)⟩⟩, .regular ⟨.polynomial 65,[17, 446, 413, 459, 16, 37, 370],⟨areaIndex (0,4,7),true,(3133/20000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(3133/20000)⟩, ⟨areaIndex (0,3,7),true,(149409/1000000)⟩, ⟨areaIndex (1,7,9),true,(100361/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(1456/15625)⟩, ⟨areaIndex (1,4,8),true,(40283/250000)⟩, ⟨areaIndex (1,4,5),true,(2359/20000)⟩,
   ⟨areaIndex (3,8,9),true,(12683/125000)⟩, ⟨areaIndex (3,4,8),true,(94409/1000000)⟩, ⟨areaIndex (1,3,9),true,(11861/100000)⟩,
   ⟨areaIndex (2,3,8),true,(240641/1000000)⟩, ⟨areaIndex (2,7,9),true,(61603/500000)⟩, ⟨areaIndex (2,3,7),true,(93719/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 50,[25, 429, 419, 21, 20, 18, 47],⟨areaIndex (1,5,8),true,(312361/1000000)⟩⟩, .regular ⟨.polynomial 52,[62, 420, 430, 23, 24, 423, 368],⟨areaIndex (0,4,8),true,(99857/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 449, 455, 4, 466, 15, 35],⟨areaIndex (0,1,4),true,(56461/500000)⟩⟩, .regular ⟨.polynomial 54,[8, 450, 456, 5, 467, 16, 375],⟨areaIndex (5,7,9),true,(20353/125000)⟩⟩,
   .regular ⟨.polynomial 13,[33, 5, 443],⟨areaIndex (0,1,3),true,(91003/250000)⟩⟩, .regular ⟨.polynomial 66,[34, 452, 7],⟨areaIndex (0,1,9),true,(78741/250000)⟩⟩,
   .regular ⟨.polynomial 55,[466, 6, 436],⟨areaIndex (0,2,4),true,(6853/20000)⟩⟩, .regular ⟨.polynomial 57,[10, 19, 437],⟨areaIndex (1,2,4),true,(338161/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[11, 443, 432],⟨areaIndex (1,2,8),true,(17449/62500)⟩⟩, .regular ⟨.polynomial 17,[18, 438, 16],⟨areaIndex (2,3,4),true,(8561/20000)⟩⟩,
   .regular ⟨.polynomial 20,[437, 20, 6],⟨areaIndex (2,5,9),true,(37903/100000)⟩⟩, .regular ⟨.polynomial 58,[430, 17, 421],⟨areaIndex (3,5,9),true,(35933/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(35933/125000)⟩, ⟨areaIndex (2,5,9),true,(37903/100000)⟩, ⟨areaIndex (2,3,4),true,(8561/20000)⟩,
   ⟨areaIndex (1,2,8),true,(17449/62500)⟩, ⟨areaIndex (1,2,4),true,(338161/1000000)⟩, ⟨areaIndex (0,2,4),true,(6853/20000)⟩,
   ⟨areaIndex (0,1,9),true,(78741/250000)⟩, ⟨areaIndex (0,1,3),true,(91003/250000)⟩, ⟨areaIndex (5,7,9),true,(20353/125000)⟩,
   ⟨areaIndex (0,1,4),true,(56461/500000)⟩, ⟨areaIndex (0,4,8),true,(99857/1000000)⟩, ⟨areaIndex (1,5,8),true,(312361/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 21,[7],⟨areaIndex (0,3,4),false,(158997/250000)⟩⟩, .regular ⟨.polynomial 22,[10],⟨areaIndex (1,3,4),false,(443539/500000)⟩⟩,
   .regular ⟨.polynomial 68,[32],⟨areaIndex (2,4,9),false,(131843/200000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(62097/100000)⟩⟩,
   .support 59 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 64] ⟨areaIndex (1,2,5),true,(2329/15625)⟩, .support 60 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 53] ⟨areaIndex (1,2,3),true,(136383/1000000)⟩,
   .regular ⟨.polynomial 26,[42],⟨areaIndex (3,4,5),false,(274971/1000000)⟩⟩, .regular ⟨.polynomial 27,[9],⟨areaIndex (2,4,5),false,(11439/20000)⟩⟩,
   .regular ⟨.polynomial 27,[38],⟨areaIndex (2,3,4),false,(131843/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[429, 23, 468, 50, 476, 41, 27],⟨areaIndex (3,7,8),true,(15651/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[428, 32, 469, 482, 50, 38, 432],⟨areaIndex (5,7,8),true,(68117/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 30, 21, 478, 470, 53, 36],⟨areaIndex (7,8,9),true,(131481/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(131481/1000000)⟩, ⟨areaIndex (5,7,8),true,(68117/500000)⟩, ⟨areaIndex (3,7,8),true,(15651/125000)⟩,
   ⟨areaIndex (2,3,4),false,(131843/200000)⟩, ⟨areaIndex (2,4,5),false,(11439/20000)⟩, ⟨areaIndex (3,4,5),false,(274971/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(136383/1000000)⟩, ⟨areaIndex (1,2,5),true,(2329/15625)⟩, ⟨areaIndex (4,5,9),false,(62097/100000)⟩,
   ⟨areaIndex (2,4,9),false,(131843/200000)⟩, ⟨areaIndex (1,3,4),false,(443539/500000)⟩, ⟨areaIndex (0,3,4),false,(158997/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[10, 31, 28, 44, 466, 456, 41],⟨areaIndex (2,8,9),true,(96681/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[427, 444, 24, 45, 7, 49],⟨areaIndex (2,3,8),true,(240663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[428, 445, 25, 46, 9, 393],⟨areaIndex (2,5,8),false,(522771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[429, 446, 26, 47, 35, 15],⟨areaIndex (3,8,9),true,(101481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[64, 6, 463, 467, 492, 50, 56],⟨areaIndex (0,5,7),true,(7301/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[65, 7, 464, 468, 470, 33],⟨areaIndex (1,4,7),true,(9499/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[397, 449, 46, 4, 12, 432],⟨areaIndex (1,3,8),false,(261489/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[11, 76, 458, 461, 48, 20],⟨areaIndex (2,7,9),true,(123273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 77, 459, 462, 11, 13],⟨areaIndex (3,4,7),false,(489547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[13, 78, 460, 463, 404, 447],⟨areaIndex (5,7,9),false,(441163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[19, 445, 9, 463, 476, 434],⟨areaIndex (1,8,9),false,(314427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[20, 446, 10, 464, 14, 467],⟨areaIndex (2,3,8),false,(92019/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(92019/200000)⟩, ⟨areaIndex (1,8,9),false,(314427/500000)⟩, ⟨areaIndex (5,7,9),false,(441163/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(489547/1000000)⟩, ⟨areaIndex (2,7,9),true,(123273/1000000)⟩, ⟨areaIndex (1,3,8),false,(261489/500000)⟩,
   ⟨areaIndex (1,4,7),true,(9499/62500)⟩, ⟨areaIndex (0,5,7),true,(7301/50000)⟩, ⟨areaIndex (3,8,9),true,(101481/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(522771/1000000)⟩, ⟨areaIndex (2,3,8),true,(240663/1000000)⟩, ⟨areaIndex (2,8,9),true,(96681/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[9, 13, 460, 463, 0, 455],⟨areaIndex (3,7,8),false,(279851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 14, 461, 464, 469, 25, 9],⟨areaIndex (3,7,9),true,(129103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[409, 34, 6, 465, 504, 502, 32],⟨areaIndex (0,1,7),true,(12163/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 452, 17, 46, 61, 492, 10],⟨areaIndex (0,5,8),true,(37307/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[7, 453, 18, 47, 481, 10],⟨areaIndex (1,4,8),true,(3223/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 451, 452, 456, 41, 12, 488],⟨areaIndex (0,7,8),true,(110473/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[477, 19],⟨areaIndex (1,3,5),true,(184021/250000)⟩⟩, .regular ⟨.polynomial 30,[467, 21],⟨areaIndex (2,3,5),true,(362529/500000)⟩⟩,
   .regular ⟨.polynomial 33,[504, 2, 468],⟨areaIndex (0,2,8),true,(296473/1000000)⟩⟩, .regular ⟨.polynomial 35,[500, 5, 464],⟨areaIndex (0,3,5),true,(83807/250000)⟩⟩,
   .regular ⟨.polynomial 36,[49, 16, 476],⟨areaIndex (1,2,4),true,(42271/125000)⟩⟩, .regular ⟨.polynomial 37,[486, 482, 25],⟨areaIndex (1,3,8),true,(38901/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(38901/125000)⟩, ⟨areaIndex (1,2,4),true,(42271/125000)⟩, ⟨areaIndex (0,3,5),true,(83807/250000)⟩,
   ⟨areaIndex (0,2,8),true,(296473/1000000)⟩, ⟨areaIndex (2,3,5),true,(362529/500000)⟩, ⟨areaIndex (1,3,5),true,(184021/250000)⟩,
   ⟨areaIndex (0,7,8),true,(110473/1000000)⟩, ⟨areaIndex (1,4,8),true,(3223/20000)⟩, ⟨areaIndex (0,5,8),true,(37307/250000)⟩,
   ⟨areaIndex (0,1,7),true,(12163/100000)⟩, ⟨areaIndex (3,7,9),true,(129103/1000000)⟩, ⟨areaIndex (3,7,8),false,(279851/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 69,[22, 477, 55],⟨areaIndex (2,3,4),true,(53509/125000)⟩⟩, .regular ⟨.polynomial 39,[478, 24, 460],⟨areaIndex (2,4,9),true,(189681/500000)⟩⟩,
   .regular ⟨.polynomial 40,[477, 474, 27],⟨areaIndex (2,5,8),true,(161117/500000)⟩⟩, .regular ⟨.polynomial 70,[478, 19, 47],⟨areaIndex (2,5,9),true,(379097/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[471, 24, 462],⟨areaIndex (3,5,9),true,(287481/1000000)⟩⟩, .regular ⟨.polynomial 41,[466, 464, 29],⟨areaIndex (4,7,9),true,(317481/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[495, 489, 493, 13, 23],⟨areaIndex (1,4,7),true,(152069/1000000)⟩⟩, .regular ⟨.polynomial 71,[6, 482, 11, 485, 35],⟨areaIndex (2,3,7),true,(3/16)⟩⟩,
   .regular ⟨.polynomial 72,[486, 4, 6, 483, 36],⟨areaIndex (2,7,9),true,(61663/500000)⟩⟩, .regular ⟨.polynomial 3,[39, 476, 9, 13, 459],⟨areaIndex (2,3,8),true,(240693/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[40, 5, 15, 490, 425],⟨areaIndex (1,3,9),true,(59351/500000)⟩⟩, .regular ⟨.polynomial 47,[500, 478, 11, 481, 461],⟨areaIndex (3,4,8),true,(23603/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(23603/250000)⟩, ⟨areaIndex (1,3,9),true,(59351/500000)⟩, ⟨areaIndex (2,3,8),true,(240693/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(61663/500000)⟩, ⟨areaIndex (2,3,7),true,(3/16)⟩, ⟨areaIndex (1,4,7),true,(152069/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(317481/1000000)⟩, ⟨areaIndex (3,5,9),true,(287481/1000000)⟩, ⟨areaIndex (2,5,9),true,(379097/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(161117/500000)⟩, ⟨areaIndex (2,4,9),true,(189681/500000)⟩, ⟨areaIndex (2,3,4),true,(53509/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 48,[12, 7, 1, 479, 462],⟨areaIndex (3,8,9),true,(101503/1000000)⟩⟩, .regular ⟨.polynomial 49,[58, 483, 514, 502, 48],⟨areaIndex (1,4,5),true,(23599/200000)⟩⟩,
   .regular ⟨.polynomial 63,[503, 475, 7, 2, 29],⟨areaIndex (1,4,8),true,(161167/1000000)⟩⟩, .regular ⟨.polynomial 73,[502, 487, 498, 7, 26],⟨areaIndex (1,2,7),true,(18643/200000)⟩⟩,
   .regular ⟨.polynomial 64,[503, 10, 9, 26, 31],⟨areaIndex (1,7,9),true,(20083/200000)⟩⟩, .regular ⟨.polynomial 7,[21, 512, 12, 525, 497, 36, 436],⟨areaIndex (0,3,7),true,(149439/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[84, 513, 480, 526, 16, 37, 437],⟨areaIndex (0,4,7),true,(78387/500000)⟩⟩, .regular ⟨.polynomial 50,[24, 496, 486, 20, 19, 85, 46],⟨areaIndex (1,5,8),true,(19527/62500)⟩⟩,
   .regular ⟨.polynomial 52,[61, 487, 497, 22, 23, 490, 435],⟨areaIndex (0,4,8),true,(19981/200000)⟩⟩, .regular ⟨.polynomial 54,[7, 516, 522, 4, 533, 15, 35],⟨areaIndex (0,1,4),true,(112969/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 517, 523, 5, 534, 16, 442],⟨areaIndex (5,7,9),true,(40717/250000)⟩⟩, .regular ⟨.polynomial 13,[32, 5, 510],⟨areaIndex (0,1,3),true,(364069/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(364069/1000000)⟩, ⟨areaIndex (5,7,9),true,(40717/250000)⟩, ⟨areaIndex (0,1,4),true,(112969/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(19981/200000)⟩, ⟨areaIndex (1,5,8),true,(19527/62500)⟩, ⟨areaIndex (0,4,7),true,(78387/500000)⟩,
   ⟨areaIndex (0,3,7),true,(149439/1000000)⟩, ⟨areaIndex (1,7,9),true,(20083/200000)⟩, ⟨areaIndex (1,2,7),true,(18643/200000)⟩,
   ⟨areaIndex (1,4,8),true,(161167/1000000)⟩, ⟨areaIndex (1,4,5),true,(23599/200000)⟩, ⟨areaIndex (3,8,9),true,(101503/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 66,[33, 519, 7],⟨areaIndex (0,1,9),true,(63009/200000)⟩⟩, .regular ⟨.polynomial 55,[533, 6, 503],⟨areaIndex (0,2,4),true,(171387/500000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 19, 504],⟨areaIndex (1,2,4),true,(84571/250000)⟩⟩, .regular ⟨.polynomial 74,[11, 510, 499],⟨areaIndex (1,2,8),true,(55843/200000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 505, 16],⟨areaIndex (2,3,4),true,(85621/200000)⟩⟩, .regular ⟨.polynomial 20,[504, 20, 6],⟨areaIndex (2,5,9),true,(189597/500000)⟩⟩,
   .regular ⟨.polynomial 58,[497, 17, 488],⟨areaIndex (3,5,9),true,(287503/1000000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (0,3,4),false,(635931/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10],⟨areaIndex (1,3,4),false,(887031/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (4,5,9),false,(310403/500000)⟩⟩,
   .support 59 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 62] ⟨areaIndex (1,2,5),true,(4661/31250)⟩, .support 60 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 52] ⟨areaIndex (1,2,3),true,(68237/500000)⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(68237/500000)⟩, ⟨areaIndex (1,2,5),true,(4661/31250)⟩, ⟨areaIndex (4,5,9),false,(310403/500000)⟩,
   ⟨areaIndex (1,3,4),false,(887031/1000000)⟩, ⟨areaIndex (0,3,4),false,(635931/1000000)⟩, ⟨areaIndex (3,5,9),true,(287503/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(189597/500000)⟩, ⟨areaIndex (2,3,4),true,(85621/200000)⟩, ⟨areaIndex (1,2,8),true,(55843/200000)⟩,
   ⟨areaIndex (1,2,4),true,(84571/250000)⟩, ⟨areaIndex (0,2,4),true,(171387/500000)⟩, ⟨areaIndex (0,1,9),true,(63009/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 26,[40],⟨areaIndex (3,4,5),false,(137471/500000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (2,4,5),false,(114379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[494, 21, 533, 47, 541, 38, 25],⟨areaIndex (3,7,8),true,(125219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[493, 30, 534, 547, 47, 36, 497],⟨areaIndex (5,7,8),true,(136271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 28, 19, 543, 535, 50, 34],⟨areaIndex (7,8,9),true,(263/2000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[8, 29, 26, 41, 531, 521, 39],⟨areaIndex (2,8,9),true,(193467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[492, 509, 22, 42, 6, 46],⟨areaIndex (2,3,8),true,(240701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[493, 510, 23, 43, 8, 458],⟨areaIndex (2,5,8),false,(32671/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[494, 511, 24, 44, 33, 13],⟨areaIndex (3,8,9),true,(10151/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[62, 6, 528, 532, 557, 47, 53],⟨areaIndex (0,5,7),true,(146073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[63, 7, 529, 533, 535, 31],⟨areaIndex (1,4,7),true,(19009/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[462, 514, 44, 4, 11, 497],⟨areaIndex (1,3,8),false,(522867/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(522867/1000000)⟩, ⟨areaIndex (1,4,7),true,(19009/125000)⟩, ⟨areaIndex (0,5,7),true,(146073/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(10151/100000)⟩, ⟨areaIndex (2,5,8),false,(32671/62500)⟩, ⟨areaIndex (2,3,8),true,(240701/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(193467/1000000)⟩, ⟨areaIndex (7,8,9),true,(263/2000)⟩, ⟨areaIndex (5,7,8),true,(136271/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(125219/1000000)⟩, ⟨areaIndex (2,4,5),false,(114379/200000)⟩, ⟨areaIndex (3,4,5),false,(137471/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[10, 141, 523, 526, 46, 18],⟨areaIndex (2,7,9),true,(61677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 142, 524, 527, 76, 12],⟨areaIndex (3,4,7),false,(244763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[12, 143, 525, 528, 469, 512],⟨areaIndex (5,7,9),false,(27571/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[7, 11, 523, 526, 63, 518],⟨areaIndex (3,7,8),false,(279839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 12, 524, 527, 532, 21, 7],⟨areaIndex (3,7,9),true,(64559/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[472, 30, 4, 528, 567, 565, 28],⟨areaIndex (0,1,7),true,(121641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 515, 15, 42, 56, 555, 8],⟨areaIndex (0,5,8),true,(74627/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[5, 516, 16, 43, 544, 8],⟨areaIndex (1,4,8),true,(6447/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[22, 514, 515, 519, 37, 10, 551],⟨areaIndex (0,7,8),true,(13813/125000)⟩⟩, .regular ⟨.polynomial 29,[540, 17],⟨areaIndex (1,3,5),true,(736121/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[530, 19],⟨areaIndex (2,3,5),true,(725069/1000000)⟩⟩, .regular ⟨.polynomial 75,[5, 41, 546],⟨areaIndex (0,1,3),true,(4551/12500)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(4551/12500)⟩, ⟨areaIndex (2,3,5),true,(725069/1000000)⟩, ⟨areaIndex (1,3,5),true,(736121/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(13813/125000)⟩, ⟨areaIndex (1,4,8),true,(6447/40000)⟩, ⟨areaIndex (0,5,8),true,(74627/500000)⟩,
   ⟨areaIndex (0,1,7),true,(121641/1000000)⟩, ⟨areaIndex (3,7,9),true,(64559/500000)⟩, ⟨areaIndex (3,7,8),false,(279839/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(27571/62500)⟩, ⟨areaIndex (3,4,7),false,(244763/500000)⟩, ⟨areaIndex (2,7,9),true,(61677/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 33,[568, 3, 532],⟨areaIndex (0,2,8),true,(37063/125000)⟩⟩, .regular ⟨.polynomial 35,[564, 6, 528],⟨areaIndex (0,3,5),true,(167627/500000)⟩⟩,
   .regular ⟨.polynomial 36,[46, 15, 540],⟨areaIndex (1,2,4),true,(338287/1000000)⟩⟩, .regular ⟨.polynomial 37,[550, 546, 24],⟨areaIndex (1,3,8),true,(311219/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[547, 47, 23],⟨areaIndex (1,8,9),true,(64983/200000)⟩⟩, .regular ⟨.polynomial 69,[22, 542, 53],⟨areaIndex (2,3,4),true,(428113/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[543, 24, 525],⟨areaIndex (2,4,9),true,(379467/1000000)⟩⟩, .regular ⟨.polynomial 40,[542, 539, 27],⟨areaIndex (2,5,8),true,(322271/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[543, 19, 45],⟨areaIndex (2,5,9),true,(189611/500000)⟩⟩, .regular ⟨.polynomial 61,[536, 24, 527],⟨areaIndex (3,5,9),true,(28751/100000)⟩⟩,
   .regular ⟨.polynomial 41,[531, 529, 29],⟨areaIndex (4,7,9),true,(127/400)⟩⟩, .regular ⟨.polynomial 44,[560, 554, 558, 15, 23],⟨areaIndex (1,4,7),true,(76053/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(76053/500000)⟩, ⟨areaIndex (4,7,9),true,(127/400)⟩, ⟨areaIndex (3,5,9),true,(28751/100000)⟩,
   ⟨areaIndex (2,5,9),true,(189611/500000)⟩, ⟨areaIndex (2,5,8),true,(322271/1000000)⟩, ⟨areaIndex (2,4,9),true,(379467/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(428113/1000000)⟩, ⟨areaIndex (1,8,9),true,(64983/200000)⟩, ⟨areaIndex (1,3,8),true,(311219/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(338287/1000000)⟩, ⟨areaIndex (0,3,5),true,(167627/500000)⟩, ⟨areaIndex (0,2,8),true,(37063/125000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 71,[6, 547, 13, 550, 34],⟨areaIndex (2,3,7),true,(187527/1000000)⟩⟩, .regular ⟨.polynomial 72,[551, 4, 6, 548, 35],⟨areaIndex (2,7,9),true,(987/8000)⟩⟩,
   .regular ⟨.polynomial 3,[38, 541, 10, 15, 524],⟨areaIndex (2,3,8),true,(240713/1000000)⟩⟩, .regular ⟨.polynomial 46,[39, 5, 17, 555, 490],⟨areaIndex (1,3,9),true,(118739/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[565, 543, 12, 546, 526],⟨areaIndex (3,4,8),true,(94413/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 7, 1, 544, 527],⟨areaIndex (3,8,9),true,(101519/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[56, 548, 579, 567, 46],⟨areaIndex (1,4,5),true,(29503/250000)⟩⟩, .regular ⟨.polynomial 63,[568, 540, 7, 2, 29],⟨areaIndex (1,4,8),true,(80591/500000)⟩⟩,
   .regular ⟨.polynomial 73,[567, 552, 563, 7, 28],⟨areaIndex (1,2,7),true,(23307/250000)⟩⟩, .regular ⟨.polynomial 64,[568, 10, 9, 28, 31],⟨areaIndex (1,7,9),true,(50219/500000)⟩⟩,
   .regular ⟨.polynomial 7,[23, 577, 12, 590, 562, 36, 501],⟨areaIndex (0,3,7),true,(149451/1000000)⟩⟩, .regular ⟨.polynomial 65,[149, 578, 545, 591, 16, 37, 502],⟨areaIndex (0,4,7),true,(156823/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(156823/1000000)⟩, ⟨areaIndex (0,3,7),true,(149451/1000000)⟩, ⟨areaIndex (1,7,9),true,(50219/500000)⟩,
   ⟨areaIndex (1,2,7),true,(23307/250000)⟩, ⟨areaIndex (1,4,8),true,(80591/500000)⟩, ⟨areaIndex (1,4,5),true,(29503/250000)⟩,
   ⟨areaIndex (3,8,9),true,(101519/1000000)⟩, ⟨areaIndex (3,4,8),true,(94413/1000000)⟩, ⟨areaIndex (1,3,9),true,(118739/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(240713/1000000)⟩, ⟨areaIndex (2,7,9),true,(987/8000)⟩, ⟨areaIndex (2,3,7),true,(187527/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 77,[25, 567, 551, 3, 16, 571, 96],⟨areaIndex (1,5,7),true,(46109/200000)⟩⟩, .regular ⟨.polynomial 50,[27, 562, 552, 22, 21, 151, 112],⟨areaIndex (1,5,8),true,(15623/50000)⟩⟩,
   .regular ⟨.polynomial 52,[60, 553, 563, 24, 25, 556, 501],⟨areaIndex (0,4,8),true,(24981/250000)⟩⟩, .regular ⟨.polynomial 54,[8, 582, 588, 5, 599, 16, 36],⟨areaIndex (0,1,4),true,(28247/250000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 583, 589, 6, 600, 17, 508],⟨areaIndex (5,7,9),true,(81443/500000)⟩⟩, .regular ⟨.polynomial 78,[29, 547, 27, 24, 601, 11, 539],⟨areaIndex (0,8,9),true,(7687/50000)⟩⟩,
   .regular ⟨.polynomial 13,[36, 7, 577],⟨areaIndex (0,1,3),true,(91023/250000)⟩⟩, .regular ⟨.polynomial 66,[37, 586, 9],⟨areaIndex (0,1,9),true,(315079/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[600, 8, 570],⟨areaIndex (0,2,4),true,(342823/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 3, 552],⟨areaIndex (0,4,9),true,(43333/125000)⟩⟩,
   .regular ⟨.polynomial 57,[13, 22, 572],⟨areaIndex (1,2,4),true,(169167/500000)⟩⟩, .regular ⟨.polynomial 74,[14, 578, 567],⟨areaIndex (1,2,8),true,(69807/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(69807/250000)⟩, ⟨areaIndex (1,2,4),true,(169167/500000)⟩, ⟨areaIndex (0,4,9),true,(43333/125000)⟩,
   ⟨areaIndex (0,2,4),true,(342823/1000000)⟩, ⟨areaIndex (0,1,9),true,(315079/1000000)⟩, ⟨areaIndex (0,1,3),true,(91023/250000)⟩,
   ⟨areaIndex (0,8,9),true,(7687/50000)⟩, ⟨areaIndex (5,7,9),true,(81443/500000)⟩, ⟨areaIndex (0,1,4),true,(28247/250000)⟩,
   ⟨areaIndex (0,4,8),true,(24981/250000)⟩, ⟨areaIndex (1,5,8),true,(15623/50000)⟩, ⟨areaIndex (1,5,7),true,(46109/200000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 79,[585, 546, 59],⟨areaIndex (1,4,5),false,(571113/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 574, 20],⟨areaIndex (2,3,4),true,(214063/500000)⟩⟩,
   .regular ⟨.polynomial 20,[573, 24, 9],⟨areaIndex (2,5,9),true,(379261/1000000)⟩⟩, .regular ⟨.polynomial 58,[566, 21, 557],⟨areaIndex (3,5,9),true,(287519/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9],⟨areaIndex (0,3,4),false,(158977/250000)⟩⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (1,3,4),false,(221753/250000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (4,5,9),false,(620739/1000000)⟩⟩, .support 59 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 65] ⟨areaIndex (1,2,5),true,(18649/125000)⟩,
   .support 60 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 56] ⟨areaIndex (1,2,3),true,(136511/1000000)⟩, .regular ⟨.polynomial 26,[46],⟨areaIndex (3,4,5),false,(274931/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (2,4,5),false,(285937/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[563, 25, 602, 53, 610, 43, 29],⟨areaIndex (3,7,8),true,(15653/125000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(15653/125000)⟩, ⟨areaIndex (2,4,5),false,(285937/500000)⟩, ⟨areaIndex (3,4,5),false,(274931/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(136511/1000000)⟩, ⟨areaIndex (1,2,5),true,(18649/125000)⟩, ⟨areaIndex (4,5,9),false,(620739/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(221753/250000)⟩, ⟨areaIndex (0,3,4),false,(158977/250000)⟩, ⟨areaIndex (3,5,9),true,(287519/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(379261/1000000)⟩, ⟨areaIndex (2,3,4),true,(214063/500000)⟩, ⟨areaIndex (1,4,5),false,(571113/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[562, 34, 603, 616, 46, 49, 8],⟨areaIndex (3,5,7),true,(17943/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[563, 35, 604, 617, 54, 41, 567],⟨areaIndex (5,7,8),true,(27257/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 33, 23, 613, 605, 57, 39],⟨areaIndex (7,8,9),true,(32877/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[9, 34, 31, 47, 601, 591, 44],⟨areaIndex (2,8,9),true,(19351/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[562, 3, 27, 599, 532, 11, 613],⟨areaIndex (0,4,7),false,(447881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[563, 580, 27, 49, 8, 54],⟨areaIndex (2,3,8),true,(60179/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[564, 581, 28, 50, 10, 529],⟨areaIndex (2,5,8),false,(261361/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[565, 582, 29, 51, 39, 15],⟨areaIndex (3,8,9),true,(50761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[68, 8, 599, 603, 628, 54, 61],⟨areaIndex (0,5,7),true,(73047/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[69, 9, 600, 604, 606, 37],⟨areaIndex (1,4,7),true,(152107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[533, 9, 593, 45, 533],⟨areaIndex (2,3,7),false,(22757/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[534, 586, 51, 5, 14, 569],⟨areaIndex (1,3,8),false,(522823/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(522823/1000000)⟩, ⟨areaIndex (2,3,7),false,(22757/50000)⟩, ⟨areaIndex (1,4,7),true,(152107/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(73047/500000)⟩, ⟨areaIndex (3,8,9),true,(50761/500000)⟩, ⟨areaIndex (2,5,8),false,(261361/500000)⟩,
   ⟨areaIndex (2,3,8),true,(60179/250000)⟩, ⟨areaIndex (0,4,7),false,(447881/1000000)⟩, ⟨areaIndex (2,8,9),true,(19351/100000)⟩,
   ⟨areaIndex (7,8,9),true,(32877/250000)⟩, ⟨areaIndex (5,7,8),true,(27257/200000)⟩, ⟨areaIndex (3,5,7),true,(17943/50000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[13, 213, 595, 598, 53, 21],⟨areaIndex (2,7,9),true,(61693/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 214, 596, 599, 148, 15],⟨areaIndex (3,4,7),false,(244759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 215, 597, 600, 537, 592],⟨areaIndex (3,5,7),false,(298439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[16, 216, 598, 601, 542, 585],⟨areaIndex (5,7,9),false,(220563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[9, 14, 596, 599, 136, 591],⟨areaIndex (3,7,8),false,(139917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 15, 597, 600, 605, 25, 9],⟨areaIndex (3,7,9),true,(32281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[545, 37, 5, 601, 640, 638, 34],⟨areaIndex (0,1,7),true,(24329/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 588, 19, 50, 65, 628, 10],⟨areaIndex (0,5,8),true,(9329/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[6, 589, 20, 51, 617, 10],⟨areaIndex (1,4,8),true,(5037/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[26, 587, 588, 592, 45, 12, 624],⟨areaIndex (0,7,8),true,(27629/250000)⟩⟩,
   .regular ⟨.polynomial 29,[613, 20],⟨areaIndex (1,3,5),true,(147227/200000)⟩⟩, .regular ⟨.polynomial 30,[603, 23],⟨areaIndex (2,3,5),true,(362537/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(362537/500000)⟩, ⟨areaIndex (1,3,5),true,(147227/200000)⟩, ⟨areaIndex (0,7,8),true,(27629/250000)⟩,
   ⟨areaIndex (1,4,8),true,(5037/31250)⟩, ⟨areaIndex (0,5,8),true,(9329/62500)⟩, ⟨areaIndex (0,1,7),true,(24329/200000)⟩,
   ⟨areaIndex (3,7,9),true,(32281/250000)⟩, ⟨areaIndex (3,7,8),false,(139917/500000)⟩, ⟨areaIndex (5,7,9),false,(220563/500000)⟩,
   ⟨areaIndex (3,5,7),false,(298439/500000)⟩, ⟨areaIndex (3,4,7),false,(244759/500000)⟩, ⟨areaIndex (2,7,9),true,(61693/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 75,[5, 49, 619],⟨areaIndex (0,1,3),true,(5689/15625)⟩⟩, .regular ⟨.polynomial 31,[6, 628, 51],⟨areaIndex (0,1,9),true,(315083/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[642, 4, 606],⟨areaIndex (0,2,8),true,(74129/250000)⟩⟩, .regular ⟨.polynomial 35,[638, 7, 602],⟨areaIndex (0,3,5),true,(10477/31250)⟩⟩,
   .regular ⟨.polynomial 36,[55, 18, 614],⟨areaIndex (1,2,4),true,(67667/200000)⟩⟩, .regular ⟨.polynomial 37,[624, 620, 29],⟨areaIndex (1,3,8),true,(38903/125000)⟩⟩,
   .regular ⟨.polynomial 76,[621, 56, 27],⟨areaIndex (1,8,9),true,(162473/500000)⟩⟩, .regular ⟨.polynomial 69,[25, 616, 62],⟨areaIndex (2,3,4),true,(428129/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[617, 28, 599],⟨areaIndex (2,4,9),true,(37951/100000)⟩⟩, .regular ⟨.polynomial 40,[616, 613, 31],⟨areaIndex (2,5,8),true,(64457/200000)⟩⟩,
   .regular ⟨.polynomial 70,[617, 21, 53],⟨areaIndex (2,5,9),true,(47409/125000)⟩⟩, .regular ⟨.polynomial 61,[610, 27, 601],⟨areaIndex (3,5,9),true,(143761/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(143761/500000)⟩, ⟨areaIndex (2,5,9),true,(47409/125000)⟩, ⟨areaIndex (2,5,8),true,(64457/200000)⟩,
   ⟨areaIndex (2,4,9),true,(37951/100000)⟩, ⟨areaIndex (2,3,4),true,(428129/1000000)⟩, ⟨areaIndex (1,8,9),true,(162473/500000)⟩,
   ⟨areaIndex (1,3,8),true,(38903/125000)⟩, ⟨areaIndex (1,2,4),true,(67667/200000)⟩, ⟨areaIndex (0,3,5),true,(10477/31250)⟩,
   ⟨areaIndex (0,2,8),true,(74129/250000)⟩, ⟨areaIndex (0,1,9),true,(315083/1000000)⟩, ⟨areaIndex (0,1,3),true,(5689/15625)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 41,[605, 603, 33],⟨areaIndex (4,7,9),true,(79377/250000)⟩⟩, .regular ⟨.polynomial 80,[657, 51, 11, 646, 565],⟨areaIndex (0,5,9),true,(201119/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[635, 629, 633, 17, 26],⟨areaIndex (1,4,7),true,(3803/25000)⟩⟩, .regular ⟨.polynomial 71,[7, 622, 15, 625, 40],⟨areaIndex (2,3,7),true,(187537/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[626, 5, 7, 623, 41],⟨areaIndex (2,7,9),true,(24679/200000)⟩⟩, .regular ⟨.polynomial 3,[44, 616, 11, 17, 599],⟨areaIndex (2,3,8),true,(120361/500000)⟩⟩,
   .regular ⟨.polynomial 46,[45, 6, 19, 630, 565],⟨areaIndex (1,3,9),true,(59377/500000)⟩⟩, .regular ⟨.polynomial 48,[13, 7, 0, 618, 601],⟨areaIndex (3,8,9),true,(4061/40000)⟩⟩,
   .regular ⟨.polynomial 49,[64, 622, 653, 641, 51],⟨areaIndex (1,4,5),true,(5901/50000)⟩⟩, .regular ⟨.polynomial 49,[52, 56, 65, 623, 642],⟨areaIndex (0,4,5),false,(508167/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[643, 615, 7, 77, 32],⟨areaIndex (1,4,8),true,(161187/1000000)⟩⟩, .regular ⟨.polynomial 73,[642, 627, 638, 7, 30],⟨areaIndex (1,2,7),true,(93233/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(93233/1000000)⟩, ⟨areaIndex (1,4,8),true,(161187/1000000)⟩, ⟨areaIndex (0,4,5),false,(508167/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(5901/50000)⟩, ⟨areaIndex (3,8,9),true,(4061/40000)⟩, ⟨areaIndex (1,3,9),true,(59377/500000)⟩,
   ⟨areaIndex (2,3,8),true,(120361/500000)⟩, ⟨areaIndex (2,7,9),true,(24679/200000)⟩, ⟨areaIndex (2,3,7),true,(187537/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(3803/25000)⟩, ⟨areaIndex (0,5,9),true,(201119/1000000)⟩, ⟨areaIndex (4,7,9),true,(79377/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 64,[643, 11, 9, 30, 34],⟨areaIndex (1,7,9),true,(50223/500000)⟩⟩, .regular ⟨.polynomial 81,[604, 44, 4, 652, 619, 30, 641],⟨areaIndex (0,5,7),false,(13899/25000)⟩⟩,
   .regular ⟨.polynomial 7,[26, 653, 14, 666, 638, 41, 577],⟨areaIndex (0,3,7),true,(9341/62500)⟩⟩, .regular ⟨.polynomial 65,[225, 654, 621, 667, 18, 42, 578],⟨areaIndex (0,4,7),true,(156843/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[28, 643, 627, 4, 18, 647, 172],⟨areaIndex (1,5,7),true,(4611/20000)⟩⟩, .regular ⟨.polynomial 50,[30, 638, 628, 24, 23, 227, 188],⟨areaIndex (1,5,8),true,(312471/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[69, 629, 639, 26, 27, 632, 577],⟨areaIndex (0,4,8),true,(99931/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 658, 664, 6, 675, 18, 39],⟨areaIndex (0,1,4),true,(28249/250000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 659, 665, 7, 676, 19, 584],⟨areaIndex (5,7,9),true,(81447/500000)⟩⟩, .regular ⟨.polynomial 78,[32, 623, 29, 26, 677, 13, 615],⟨areaIndex (0,8,9),true,(38439/250000)⟩⟩,
   .regular ⟨.polynomial 13,[39, 7, 653],⟨areaIndex (0,1,3),true,(364101/1000000)⟩⟩, .regular ⟨.polynomial 66,[40, 662, 10],⟨areaIndex (0,1,9),true,(315091/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(315091/1000000)⟩, ⟨areaIndex (0,1,3),true,(364101/1000000)⟩, ⟨areaIndex (0,8,9),true,(38439/250000)⟩,
   ⟨areaIndex (5,7,9),true,(81447/500000)⟩, ⟨areaIndex (0,1,4),true,(28249/250000)⟩, ⟨areaIndex (0,4,8),true,(99931/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(312471/1000000)⟩, ⟨areaIndex (1,5,7),true,(4611/20000)⟩, ⟨areaIndex (0,4,7),true,(156843/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(9341/62500)⟩, ⟨areaIndex (0,5,7),false,(13899/25000)⟩, ⟨areaIndex (1,7,9),true,(50223/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 82,[676, 663, 19],⟨areaIndex (0,2,9),true,(61879/200000)⟩⟩, .regular ⟨.polynomial 14,[6, 3, 628],⟨areaIndex (0,4,9),true,(346687/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[14, 23, 648],⟨areaIndex (1,2,4),true,(338353/1000000)⟩⟩, .regular ⟨.polynomial 74,[15, 654, 643],⟨areaIndex (1,2,8),true,(279233/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[622, 34, 639],⟨areaIndex (1,5,8),false,(585947/1000000)⟩⟩, .regular ⟨.polynomial 84,[12, 16, 8],⟨areaIndex (1,5,9),true,(49389/100000)⟩⟩,
   .regular ⟨.polynomial 85,[657, 17, 63],⟨areaIndex (1,8,9),true,(162477/500000)⟩⟩, .regular ⟨.polynomial 17,[25, 652, 98],⟨areaIndex (2,3,4),true,(85627/200000)⟩⟩,
   .regular ⟨.polynomial 20,[651, 27, 11],⟨areaIndex (2,5,9),true,(379289/1000000)⟩⟩, .regular ⟨.polynomial 58,[644, 25, 635],⟨areaIndex (3,5,9),true,(11501/40000)⟩⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (0,3,4),false,(635899/1000000)⟩⟩, .regular ⟨.polynomial 22,[15],⟨areaIndex (1,3,4),false,(221751/250000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(221751/250000)⟩, ⟨areaIndex (0,3,4),false,(635899/1000000)⟩, ⟨areaIndex (3,5,9),true,(11501/40000)⟩,
   ⟨areaIndex (2,5,9),true,(379289/1000000)⟩, ⟨areaIndex (2,3,4),true,(85627/200000)⟩, ⟨areaIndex (1,8,9),true,(162477/500000)⟩,
   ⟨areaIndex (1,5,9),true,(49389/100000)⟩, ⟨areaIndex (1,5,8),false,(585947/1000000)⟩, ⟨areaIndex (1,2,8),true,(279233/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(338353/1000000)⟩, ⟨areaIndex (0,4,9),true,(346687/1000000)⟩, ⟨areaIndex (0,2,9),true,(61879/200000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (4,5,9),false,(620711/1000000)⟩⟩, .support 59 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [10, 74] ⟨areaIndex (1,2,5),true,(18651/125000)⟩,
   .support 60 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 62] ⟨areaIndex (1,2,3),true,(5461/40000)⟩, .regular ⟨.polynomial 26,[51],⟨areaIndex (3,4,5),false,(137463/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (2,4,5),false,(114373/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[641, 28, 680, 58, 688, 47, 33],⟨areaIndex (3,7,8),true,(62613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[640, 37, 681, 694, 50, 54, 8],⟨areaIndex (3,5,7),true,(89717/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[641, 38, 682, 695, 59, 45, 645],⟨areaIndex (5,7,8),true,(136291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 111, 25, 691, 683, 62, 43],⟨areaIndex (7,8,9),true,(131511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[639, 2, 28, 676, 609, 10, 690],⟨areaIndex (0,4,7),false,(447873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[640, 3, 29, 677, 10, 37],⟨areaIndex (1,4,7),false,(117783/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[641, 658, 29, 53, 8, 59],⟨areaIndex (2,3,8),true,(240723/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(240723/1000000)⟩, ⟨areaIndex (1,4,7),false,(117783/250000)⟩, ⟨areaIndex (0,4,7),false,(447873/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(131511/1000000)⟩, ⟨areaIndex (5,7,8),true,(136291/1000000)⟩, ⟨areaIndex (3,5,7),true,(89717/250000)⟩,
   ⟨areaIndex (3,7,8),true,(62613/500000)⟩, ⟨areaIndex (2,4,5),false,(114373/200000)⟩, ⟨areaIndex (3,4,5),false,(137463/500000)⟩,
   ⟨areaIndex (1,2,3),true,(5461/40000)⟩, ⟨areaIndex (1,2,5),true,(18651/125000)⟩, ⟨areaIndex (4,5,9),false,(620711/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[642, 659, 30, 54, 10, 607],⟨areaIndex (2,5,8),false,(130679/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,7, false⟩,[643, 660, 31, 55, 37, 74, 668],⟨areaIndex (2,7,8),false,(57837/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[644, 661, 32, 56, 43, 16],⟨areaIndex (3,8,9),true,(50763/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,5,7, true⟩,[645, 662, 33, 57, 34, 72],⟨areaIndex (5,7,8),false,(331557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[76, 10, 679, 683, 708, 60, 68],⟨areaIndex (0,5,7),true,(73051/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[77, 11, 680, 684, 686, 42],⟨areaIndex (1,4,7),true,(152121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[646, 53, 41, 0, 618, 654],⟨areaIndex (0,1,7),false,(48369/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[647, 658, 24, 44, 647],⟨areaIndex (1,4,8),false,(476351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[615, 667, 58, 8, 17, 650],⟨areaIndex (1,3,8),false,(261403/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[16, 294, 676, 679, 60, 24],⟨areaIndex (2,7,9),true,(617/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 295, 677, 680, 229, 18],⟨areaIndex (3,4,7),false,(97903/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[18, 296, 678, 681, 18],⟨areaIndex (4,5,7),false,(77173/200000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(77173/200000)⟩, ⟨areaIndex (3,4,7),false,(97903/200000)⟩, ⟨areaIndex (2,7,9),true,(617/5000)⟩,
   ⟨areaIndex (1,3,8),false,(261403/500000)⟩, ⟨areaIndex (1,4,8),false,(476351/1000000)⟩, ⟨areaIndex (0,1,7),false,(48369/125000)⟩,
   ⟨areaIndex (1,4,7),true,(152121/1000000)⟩, ⟨areaIndex (0,5,7),true,(73051/500000)⟩, ⟨areaIndex (5,7,8),false,(331557/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(50763/500000)⟩, ⟨areaIndex (2,7,8),false,(57837/250000)⟩, ⟨areaIndex (2,5,8),false,(130679/250000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[19, 297, 679, 682, 237, 23],⟨areaIndex (4,7,9),false,(136437/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[20, 298, 680, 683, 624, 667],⟨areaIndex (5,7,9),false,(220561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[13, 18, 678, 681, 218, 673],⟨areaIndex (3,7,8),false,(34979/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[626, 42, 5, 682, 721, 719, 39],⟨areaIndex (0,1,7),true,(60823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[5, 669, 22, 131, 697, 10],⟨areaIndex (1,4,8),true,(40297/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,9, false⟩,[6, 670, 23, 132, 677, 4],⟨areaIndex (4,8,9),false,(56957/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,7,9, true⟩,[5, 21, 669, 671, 5],⟨areaIndex (7,8,9),false,(89937/250000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(89937/250000)⟩, ⟨areaIndex (4,8,9),false,(56957/200000)⟩, ⟨areaIndex (1,4,8),true,(40297/250000)⟩,
   ⟨areaIndex (0,1,7),true,(60823/500000)⟩, ⟨areaIndex (3,7,8),false,(34979/125000)⟩, ⟨areaIndex (5,7,9),false,(220561/500000)⟩,
   ⟨areaIndex (4,7,9),false,(136437/250000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(60823/500000)⟩,
   ⟨areaIndex (0,1,7),false,(48369/125000)⟩, ⟨areaIndex (0,2,9),true,(61879/200000)⟩, ⟨areaIndex (0,2,9),false,(5223474603/8000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(508167/1000000)⟩, ⟨areaIndex (0,4,7),true,(156843/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(447873/1000000)⟩, ⟨areaIndex (0,4,9),true,(346687/1000000)⟩, ⟨areaIndex (0,5,7),true,(73051/500000)⟩,
   ⟨areaIndex (0,5,7),false,(13899/25000)⟩, ⟨areaIndex (0,5,9),true,(201119/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(338353/1000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(147227/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(38903/125000)⟩,
   ⟨areaIndex (1,3,8),false,(261403/500000)⟩, ⟨areaIndex (1,3,9),true,(59377/500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(5901/50000)⟩, ⟨areaIndex (1,4,7),true,(152121/1000000)⟩, ⟨areaIndex (1,4,7),false,(117783/250000)⟩,
   ⟨areaIndex (1,4,8),true,(40297/250000)⟩, ⟨areaIndex (1,4,8),false,(476351/1000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,8),true,(312471/1000000)⟩, ⟨areaIndex (1,5,8),false,(585947/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(49389/100000)⟩, ⟨areaIndex (1,5,9),false,(19235043007/20000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(50223/500000)⟩, ⟨areaIndex (1,8,9),true,(162477/500000)⟩, ⟨areaIndex (1,8,9),false,(314427/500000)⟩,
   ⟨areaIndex (2,3,4),false,(131843/200000)⟩, ⟨areaIndex (2,3,5),true,(362537/500000)⟩, ⟨areaIndex (2,4,5),true,(68157/200000)⟩,
   ⟨areaIndex (2,4,5),false,(114373/200000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,8),false,(57837/250000)⟩,
   ⟨areaIndex (3,4,5),false,(137463/500000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(11501/40000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(62613/500000)⟩,
   ⟨areaIndex (3,7,8),false,(34979/125000)⟩, ⟨areaIndex (3,8,9),true,(50763/500000)⟩, ⟨areaIndex (4,5,7),true,(30957/200000)⟩,
   ⟨areaIndex (4,5,7),false,(77173/200000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(620711/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(79377/250000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),false,(56957/200000)⟩, ⟨areaIndex (5,7,8),true,(136291/1000000)⟩, ⟨areaIndex (5,7,8),false,(331557/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(81447/500000)⟩, ⟨areaIndex (5,7,9),false,(220561/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),false,(89937/250000)⟩]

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
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hsub : exported.all (state54.contains) = true := by decide +kernel
  intro e he
  exact hb55 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpppmStage2
