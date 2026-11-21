module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((257769/1000000),(7689/10000)), ((125297/1000000),(201211/500000)), ((476781/1000000),(440689/500000)), ((619643/1000000),(907/1000)), ((125297/1000000),(435611/500000)), ((619153/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((8957/50000),(322067/500000)), ((172933/1000000),(319891/500000)), ((421501/1000000),(440689/500000)), ((187669/1000000),(677677/1000000)), ((65027/100000),(1)), ((61499/500000),(567279/1000000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (4,8,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(81652689/100000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(793686848899/1000000000000)⟩,
   ⟨areaIndex (2,3,9),false,(205102371219/500000000000)⟩, ⟨areaIndex (2,3,5),false,(955659367/1000000000)⟩, ⟨areaIndex (2,3,4),false,(210503747/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(945781356863/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(435611/500000)⟩, ⟨areaIndex (1,3,5),false,(988347379/1000000000)⟩,
   ⟨areaIndex (1,2,9),false,(428908873599/1000000000000)⟩, ⟨areaIndex (1,2,3),false,(685765467/1000000000)⟩, ⟨areaIndex (0,3,9),false,(392001/500000)⟩,
   ⟨areaIndex (0,2,9),false,(672770937999/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(634198151037/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(219690024509/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(4453091509/5000000000)⟩, ⟨areaIndex (0,1,9),false,(743637493563/1000000000000)⟩, ⟨areaIndex (0,1,8),false,(666261575969/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(9536029/12500000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(61921439553/100000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(553921209/5000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(151555363289/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (81652689/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (793686848899/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (205102371219/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955659367/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (210503747/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (945781356863/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (435611/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (988347379/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (428908873599/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (685765467/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (392001/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (672770937999/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (634198151037/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (219690024509/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (4453091509/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (743637493563/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (666261575969/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (9536029/12500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (61921439553/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (553921209/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (151555363289/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 2 1 3 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 8 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 5 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 7 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 3 4 5 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 0 3 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 4 0 2 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 7 0 1 2 3

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 8 0 2 3 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 8 9 0 2 3 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 8 9 1 2 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 8 9 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,1,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,2,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,2,3,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,3,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,5,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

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

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,2,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,3) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,4,5) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,7) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,5,8) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,7,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 0 7 2 3 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 5 1 3 4 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 5 1 3 7 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 4 7 1 2 3 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 0 1 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,1,8) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 0 7 2 4 5 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 1 7 2 4 5 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 2 3 0 5 7 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 2 5 0 1 7 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 5 1 3 7 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 4 8 2 3 5 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,1,4,7)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,3,5,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (1,5,7,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (2,5,8,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def terms74 : SignedPoly := [((1),[(5,8,9),(7,8,9)]), ((1023/1000),[(5,8,9)]), ((1023/1000),[(5,7,8)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 5) (c := 0) (d := 7) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation75 : Relation := .fan (1,3,5) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (1,5,8) 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .fan (2,3,4) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (2,3,5) 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (3,5,9) 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 1 8 2 3 4 5

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (0,2,3,7)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (0,3,8,9)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (1,4,5,7)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (2,3,5,7)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (3,4,8,9)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .fan (3,4,9) 8

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨7,0,4,5,8⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 0 3 2 5 8 9

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 0 4 5 7 8 9

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .six 0 7 1 5 8 9

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .six 0 7 2 3 8 9

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .six 0 7 2 5 8 9

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .six 0 8 1 2 3 7

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .six 0 9 1 2 4 7

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .six 0 9 1 4 5 7

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .six 0 9 1 5 7 8

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .six 0 9 2 3 5 7

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .six 0 9 2 3 7 8

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .six 1 3 0 2 7 8

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .six 1 3 0 2 7 9

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .six 1 3 2 5 7 8

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .six 1 3 2 5 8 9

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .six 1 5 0 3 7 9

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .six 1 7 2 3 4 5

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .six 1 7 2 5 8 9

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .six 1 7 3 4 5 9

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .six 2 3 0 4 5 9

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .six 2 3 0 4 8 9

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .six 2 3 1 4 5 7

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .six 2 5 0 1 3 7

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .six 2 7 3 4 8 9

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .six 2 7 4 5 8 9

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .six 2 8 0 3 4 5

def clause133 : Clause := [(relation133.index facts true).getD []]

def relation134 : Relation := .six 2 8 1 3 4 7

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .six 3 4 0 1 7 9

def clause135 : Clause := [(relation135.index facts false).getD []]

def relation136 : Relation := .six 4 5 0 1 7 9

def clause136 : Clause := [(relation136.index facts false).getD []]

def relation137 : Relation := .six 4 7 0 1 3 8

def clause137 : Clause := [(relation137.index facts true).getD []]

def relation138 : Relation := .six 4 7 1 2 5 8

def clause138 : Clause := [(relation138.index facts false).getD []]

def relation139 : Relation := .six 5 8 0 1 7 9

def clause139 : Clause := [(relation139.index facts true).getD []]

def relation140 : Relation := .six 7 8 0 1 3 5

def clause140 : Clause := [(relation140.index facts true).getD []]

def relation141 : Relation := .affine (0,5,7,8)

def clause141 : Clause := [(relation141.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   clause74_holds S hs,
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 63, 38],⟨areaIndex (0,3,7),false,(518619/1000000)⟩⟩, .regular ⟨.polynomial 1,[16, 63, 38],⟨areaIndex (0,3,8),false,(518619/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[74, 41, 66, 52, 17],⟨areaIndex (1,2,5),true,(50801/500000)⟩⟩, .regular ⟨.polynomial 3,[69, 37, 67, 41, 7],⟨areaIndex (0,2,7),true,(94687/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[75, 41, 70, 50, 14],⟨areaIndex (0,3,8),true,(135223/1000000)⟩⟩, .regular ⟨.polynomial 5,[52, 42, 51, 44, 15],⟨areaIndex (3,5,8),true,(178091/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 32, 51, 35, 6],⟨areaIndex (1,3,4),true,(243357/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 32, 39, 36, 11],⟨areaIndex (4,5,9),true,(108603/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 32, 59, 46, 7],⟨areaIndex (2,7,9),true,(100969/1000000)⟩⟩, .regular ⟨.polynomial 9,[76, 46, 71, 55, 7],⟨areaIndex (1,2,8),true,(100061/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 6, 38, 82, 53, 76, 24],⟨areaIndex (1,3,7),true,(10951/100000)⟩⟩, .regular ⟨.polynomial 11,[51, 65, 40, 73, 46, 6, 15],⟨areaIndex (0,4,8),true,(93779/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(93779/1000000)⟩, ⟨areaIndex (1,3,7),true,(10951/100000)⟩, ⟨areaIndex (1,2,8),true,(100061/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(100969/1000000)⟩, ⟨areaIndex (4,5,9),true,(108603/1000000)⟩, ⟨areaIndex (1,3,4),true,(243357/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(178091/1000000)⟩, ⟨areaIndex (0,3,8),true,(135223/1000000)⟩, ⟨areaIndex (0,2,7),true,(94687/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(50801/500000)⟩, ⟨areaIndex (0,3,8),false,(518619/1000000)⟩, ⟨areaIndex (0,3,7),false,(518619/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 57, 63, 59, 65, 1, 31],⟨areaIndex (5,7,9),true,(11367/100000)⟩⟩, .regular ⟨.polynomial 13,[79, 56, 53, 81, 73, 62, 27],⟨areaIndex (1,3,7),true,(114697/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 50, 34, 53, 6, 51, 19],⟨areaIndex (5,8,9),true,(49459/500000)⟩⟩, .regular ⟨.polynomial 15,[39, 79, 66, 54, 73, 49, 17],⟨areaIndex (0,3,7),true,(73351/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 42, 7, 76, 67, 56, 28],⟨areaIndex (3,4,7),true,(4723/50000)⟩⟩, .regular ⟨.polynomial 17,[89, 0, 67, 73, 83, 60, 36],⟨areaIndex (2,4,7),true,(15051/125000)⟩⟩,
   .regular ⟨.polynomial 18,[84, 38, 54, 6, 79, 45, 29],⟨areaIndex (2,4,8),true,(126543/1000000)⟩⟩, .regular ⟨.polynomial 19,[85, 39, 79, 49, 84, 42, 24],⟨areaIndex (0,8,9),true,(119703/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[70, 5, 67, 50, 17, 43, 24],⟨areaIndex (1,8,9),true,(6189/62500)⟩⟩, .regular ⟨.polynomial 21,[50, 51, 56, 44, 60, 41, 26],⟨areaIndex (5,8,9),true,(58869/500000)⟩⟩,
   .regular ⟨.polynomial 22,[90, 6, 8],⟨areaIndex (0,1,3),true,(354399/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 79, 5],⟨areaIndex (0,2,4),true,(61619/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(61619/200000)⟩, ⟨areaIndex (0,1,3),true,(354399/1000000)⟩, ⟨areaIndex (5,8,9),true,(58869/500000)⟩,
   ⟨areaIndex (1,8,9),true,(6189/62500)⟩, ⟨areaIndex (0,8,9),true,(119703/1000000)⟩, ⟨areaIndex (2,4,8),true,(126543/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(15051/125000)⟩, ⟨areaIndex (3,4,7),true,(4723/50000)⟩, ⟨areaIndex (0,3,7),true,(73351/500000)⟩,
   ⟨areaIndex (5,8,9),true,(49459/500000)⟩, ⟨areaIndex (1,3,7),true,(114697/1000000)⟩, ⟨areaIndex (5,7,9),true,(11367/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[20, 76, 55],⟨areaIndex (0,2,8),true,(280687/1000000)⟩⟩, .regular ⟨.polynomial 25,[21, 76, 16],⟨areaIndex (0,2,9),true,(18041/62500)⟩⟩,
   .regular ⟨.polynomial 26,[16, 72, 63],⟨areaIndex (1,2,3),true,(286061/1000000)⟩⟩, .regular ⟨.polynomial 27,[73, 6, 50],⟨areaIndex (1,3,9),true,(8907/31250)⟩⟩,
   .regular ⟨.polynomial 28,[65, 9, 55],⟨areaIndex (2,3,4),true,(312543/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 63, 51],⟨areaIndex (2,4,5),true,(38301/125000)⟩⟩,
   .regular ⟨.polynomial 30,[64, 21, 17],⟨areaIndex (2,5,9),true,(307639/1000000)⟩⟩, .regular ⟨.polynomial 31,[25, 54, 9],⟨areaIndex (3,5,9),true,(388829/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(286061/1000000)⟩⟩, .regular ⟨.polynomial 33,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (2,4,5),false,(687457/1000000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,4),false,(86699/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(86699/125000)⟩, ⟨areaIndex (2,4,5),false,(687457/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(286061/1000000)⟩, ⟨areaIndex (3,5,9),true,(388829/1000000)⟩, ⟨areaIndex (2,5,9),true,(307639/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(38301/125000)⟩, ⟨areaIndex (2,3,4),true,(312543/1000000)⟩, ⟨areaIndex (1,3,9),true,(8907/31250)⟩,
   ⟨areaIndex (1,2,3),true,(286061/1000000)⟩, ⟨areaIndex (0,2,9),true,(18041/62500)⟩, ⟨areaIndex (0,2,8),true,(280687/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[54, 79, 92, 104, 102, 9, 7],⟨areaIndex (2,3,7),true,(339019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[55, 80, 93, 105, 12, 27, 18],⟨areaIndex (2,7,8),true,(31327/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[55, 79, 90, 106, 12, 86, 68],⟨areaIndex (2,7,9),true,(12031/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[54, 76, 34, 14, 96, 9, 68],⟨areaIndex (4,5,8),true,(125401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[53, 2, 92, 36, 97, 10, 0],⟨areaIndex (4,5,7),true,(32283/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[53, 2, 92, 37, 101, 12, 67],⟨areaIndex (3,4,7),true,(162349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[54, 3, 93, 38, 101, 81, 10],⟨areaIndex (3,5,7),true,(108857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[55, 4, 94, 39, 97, 76, 21],⟨areaIndex (5,7,8),true,(122193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[55, 67, 24, 39, 116, 17, 92],⟨areaIndex (1,2,8),true,(30619/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[55, 82, 91, 0, 22, 111],⟨areaIndex (0,3,8),true,(71089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,4, true⟩,[56, 83, 92, 1, 116, 22, 106],⟨areaIndex (0,4,8),true,(32071/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[57, 84, 93, 2, 14, 13],⟨areaIndex (2,5,8),false,(622201/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(622201/1000000)⟩, ⟨areaIndex (0,4,8),true,(32071/200000)⟩, ⟨areaIndex (0,3,8),true,(71089/500000)⟩,
   ⟨areaIndex (1,2,8),true,(30619/250000)⟩, ⟨areaIndex (5,7,8),true,(122193/1000000)⟩, ⟨areaIndex (3,5,7),true,(108857/500000)⟩,
   ⟨areaIndex (3,4,7),true,(162349/1000000)⟩, ⟨areaIndex (4,5,7),true,(32283/250000)⟩, ⟨areaIndex (4,5,8),true,(125401/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(12031/100000)⟩, ⟨areaIndex (2,7,8),true,(31327/250000)⟩, ⟨areaIndex (2,3,7),true,(339019/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[58, 85, 94, 3, 92, 18, 77],⟨areaIndex (4,5,8),true,(29433/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[56, 8, 91, 92, 4, 30, 82],⟨areaIndex (2,7,8),true,(69809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[57, 9, 92, 93, 96, 77, 44],⟨areaIndex (3,7,8),true,(102083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[17, 8, 85, 14, 117, 115],⟨areaIndex (0,2,7),true,(105921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[18, 9, 86, 15, 67, 111],⟨areaIndex (0,3,7),false,(431641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[19, 10, 87, 16, 20, 100],⟨areaIndex (1,5,7),true,(132157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[20, 11, 88, 17, 90, 23],⟨areaIndex (2,7,9),true,(4981/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[20, 14, 89, 37, 85, 75, 33],⟨areaIndex (7,8,9),true,(24333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 12, 6, 90, 128, 125, 123],⟨areaIndex (0,1,7),true,(120801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[58, 77, 80, 84, 20, 39, 2],⟨areaIndex (2,7,8),true,(75127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[59, 78, 81, 85, 15, 17, 45],⟨areaIndex (5,7,8),true,(32421/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[59, 37, 82, 53, 43, 114, 110],⟨areaIndex (0,7,8),true,(100743/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(100743/1000000)⟩, ⟨areaIndex (5,7,8),true,(32421/250000)⟩, ⟨areaIndex (2,7,8),true,(75127/500000)⟩,
   ⟨areaIndex (0,1,7),true,(120801/1000000)⟩, ⟨areaIndex (7,8,9),true,(24333/250000)⟩, ⟨areaIndex (2,7,9),true,(4981/40000)⟩,
   ⟨areaIndex (1,5,7),true,(132157/1000000)⟩, ⟨areaIndex (0,3,7),false,(431641/1000000)⟩, ⟨areaIndex (0,2,7),true,(105921/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(102083/1000000)⟩, ⟨areaIndex (2,7,8),true,(69809/500000)⟩, ⟨areaIndex (4,5,8),true,(29433/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[60, 38, 83, 54, 33, 27, 108],⟨areaIndex (1,2,8),true,(142827/1000000)⟩⟩, .regular ⟨.polynomial 35,[1, 10],⟨areaIndex (0,2,3),true,(177419/250000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 3],⟨areaIndex (2,3,5),true,(738617/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 119, 45],⟨areaIndex (0,2,4),true,(319329/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 115, 9],⟨areaIndex (0,2,9),true,(161723/500000)⟩⟩, .regular ⟨.polynomial 39,[19, 45, 88],⟨areaIndex (0,3,9),true,(354881/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 112, 103],⟨areaIndex (1,2,3),true,(328827/1000000)⟩⟩, .regular ⟨.polynomial 41,[110, 13, 26],⟨areaIndex (1,4,5),true,(354289/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[105, 10, 17],⟨areaIndex (2,3,7),true,(345337/1000000)⟩⟩, .regular ⟨.polynomial 43,[51, 103, 28],⟨areaIndex (2,4,5),true,(17127/50000)⟩⟩,
   .regular ⟨.polynomial 44,[104, 12, 11],⟨areaIndex (2,5,8),true,(186469/500000)⟩⟩, .regular ⟨.polynomial 45,[105, 16, 58],⟨areaIndex (2,5,9),true,(66239/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(66239/200000)⟩, ⟨areaIndex (2,5,8),true,(186469/500000)⟩, ⟨areaIndex (2,4,5),true,(17127/50000)⟩,
   ⟨areaIndex (2,3,7),true,(345337/1000000)⟩, ⟨areaIndex (1,4,5),true,(354289/1000000)⟩, ⟨areaIndex (1,2,3),true,(328827/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(354881/1000000)⟩, ⟨areaIndex (0,2,9),true,(161723/500000)⟩, ⟨areaIndex (0,2,4),true,(319329/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(738617/1000000)⟩, ⟨areaIndex (0,2,3),true,(177419/250000)⟩, ⟨areaIndex (1,2,8),true,(142827/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[21, 95, 16],⟨areaIndex (3,7,9),true,(58483/200000)⟩⟩, .regular ⟨.polynomial 47,[11, 124, 21, 7, 85],⟨areaIndex (0,3,7),true,(153973/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[12, 108, 138, 5, 40],⟨areaIndex (0,2,7),true,(6761/62500)⟩⟩, .regular ⟨.polynomial 48,[8, 109, 42, 6, 41],⟨areaIndex (1,2,7),true,(142633/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 5, 43, 113, 42],⟨areaIndex (1,2,8),true,(164537/1000000)⟩⟩, .regular ⟨.polynomial 50,[10, 106, 124, 48, 43],⟨areaIndex (1,3,4),true,(247091/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[125, 115, 124, 15, 88],⟨areaIndex (3,5,8),true,(92071/500000)⟩⟩, .regular ⟨.polynomial 51,[148, 16, 138, 46, 87],⟨areaIndex (0,2,5),true,(48209/500000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 109, 137, 17, 45],⟨areaIndex (0,3,5),true,(28241/250000)⟩⟩, .regular ⟨.polynomial 7,[11, 49, 9, 110, 47],⟨areaIndex (4,5,9),true,(36161/200000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 9, 133, 13, 29],⟨areaIndex (2,7,9),true,(18461/125000)⟩⟩, .regular ⟨.polynomial 53,[54, 138, 112, 8, 13, 9, 49],⟨areaIndex (0,4,7),true,(12661/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(12661/125000)⟩, ⟨areaIndex (2,7,9),true,(18461/125000)⟩, ⟨areaIndex (4,5,9),true,(36161/200000)⟩,
   ⟨areaIndex (0,3,5),true,(28241/250000)⟩, ⟨areaIndex (0,2,5),true,(48209/500000)⟩, ⟨areaIndex (3,5,8),true,(92071/500000)⟩,
   ⟨areaIndex (1,3,4),true,(247091/1000000)⟩, ⟨areaIndex (1,2,8),true,(164537/1000000)⟩, ⟨areaIndex (1,2,7),true,(142633/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(6761/62500)⟩, ⟨areaIndex (0,3,7),true,(153973/1000000)⟩, ⟨areaIndex (3,7,9),true,(58483/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[35, 120, 104, 21, 2, 121, 48],⟨areaIndex (5,8,9),true,(35753/250000)⟩⟩, .regular ⟨.polynomial 15,[12, 5, 136, 22, 19, 119, 87],⟨areaIndex (0,3,7),true,(163653/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 120, 44, 53, 129, 23, 51],⟨areaIndex (1,3,7),true,(200903/1000000)⟩⟩, .regular ⟨.polynomial 55,[0, 15, 14, 54, 59, 121, 53],⟨areaIndex (1,7,9),true,(194811/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 47, 25, 131, 55, 46, 96],⟨areaIndex (2,4,7),true,(159453/1000000)⟩⟩, .regular ⟨.polynomial 18,[27, 109, 125, 42, 24, 116, 100],⟨areaIndex (2,4,8),true,(35393/250000)⟩⟩,
   .regular ⟨.polynomial 57,[137, 141, 9, 2, 159, 17, 109],⟨areaIndex (5,7,9),true,(64761/500000)⟩⟩, .regular ⟨.polynomial 19,[29, 111, 151, 121, 27, 114, 55],⟨areaIndex (0,8,9),true,(38207/250000)⟩⟩,
   .regular ⟨.polynomial 20,[25, 7, 139, 122, 59, 115, 58],⟨areaIndex (1,8,9),true,(144671/1000000)⟩⟩, .regular ⟨.polynomial 21,[122, 123, 23, 116, 30, 113, 57],⟨areaIndex (5,8,9),true,(39359/250000)⟩⟩,
   .regular ⟨.polynomial 22,[37, 8, 7],⟨areaIndex (0,1,3),true,(485357/1000000)⟩⟩, .regular ⟨.polynomial 24,[20, 35, 37],⟨areaIndex (0,2,8),true,(359173/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(359173/1000000)⟩, ⟨areaIndex (0,1,3),true,(485357/1000000)⟩, ⟨areaIndex (5,8,9),true,(39359/250000)⟩,
   ⟨areaIndex (1,8,9),true,(144671/1000000)⟩, ⟨areaIndex (0,8,9),true,(38207/250000)⟩, ⟨areaIndex (5,7,9),true,(64761/500000)⟩,
   ⟨areaIndex (2,4,8),true,(35393/250000)⟩, ⟨areaIndex (2,4,7),true,(159453/1000000)⟩, ⟨areaIndex (1,7,9),true,(194811/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(200903/1000000)⟩, ⟨areaIndex (0,3,7),true,(163653/1000000)⟩, ⟨areaIndex (5,8,9),true,(35753/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[21, 147, 13],⟨areaIndex (0,2,9),true,(5451/15625)⟩⟩, .regular ⟨.polynomial 26,[20, 143, 134],⟨areaIndex (1,2,3),true,(350537/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[144, 5, 121],⟨areaIndex (1,3,9),true,(330671/1000000)⟩⟩, .regular ⟨.polynomial 28,[136, 9, 126],⟨areaIndex (2,3,4),true,(81893/250000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 134, 59],⟨areaIndex (2,4,5),true,(76317/200000)⟩⟩, .regular ⟨.polynomial 30,[135, 18, 10],⟨areaIndex (2,5,9),true,(37021/100000)⟩⟩,
   .regular ⟨.polynomial 31,[23, 125, 8],⟨areaIndex (3,5,9),true,(217289/500000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(350537/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4],⟨areaIndex (2,4,5),false,(168107/250000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (2,3,4),false,(123683/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[124, 149, 22, 49, 44, 8, 6],⟨areaIndex (2,3,7),true,(377201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[125, 150, 23, 50, 11, 30, 17],⟨areaIndex (2,7,8),true,(171147/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(171147/1000000)⟩, ⟨areaIndex (2,3,7),true,(377201/1000000)⟩, ⟨areaIndex (2,3,4),false,(123683/200000)⟩,
   ⟨areaIndex (2,4,5),false,(168107/250000)⟩, ⟨areaIndex (1,2,5),true,(350537/1000000)⟩, ⟨areaIndex (3,5,9),true,(217289/500000)⟩,
   ⟨areaIndex (2,5,9),true,(37021/100000)⟩, ⟨areaIndex (2,4,5),true,(76317/200000)⟩, ⟨areaIndex (2,3,4),true,(81893/250000)⟩,
   ⟨areaIndex (1,3,9),true,(330671/1000000)⟩, ⟨areaIndex (1,2,3),true,(350537/1000000)⟩, ⟨areaIndex (0,2,9),true,(5451/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,9, false⟩,[123, 1, 22, 33, 11, 144],⟨areaIndex (2,7,9),true,(159049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[122, 1, 49, 34, 166, 8, 60],⟨areaIndex (4,5,7),true,(148081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[122, 1, 161, 35, 170, 10, 136],⟨areaIndex (3,4,7),true,(167799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[123, 2, 162, 36, 30, 48, 8],⟨areaIndex (3,5,7),true,(251163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[124, 3, 163, 37, 166, 41, 18],⟨areaIndex (5,7,8),true,(142057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[123, 150, 159, 36, 18, 51],⟨areaIndex (0,3,8),true,(10129/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[124, 151, 160, 37, 10, 80],⟨areaIndex (2,5,8),false,(613457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,9, true⟩,[125, 152, 161, 38, 124, 118],⟨areaIndex (2,8,9),false,(73251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[126, 153, 162, 39, 48, 15, 145],⟨areaIndex (4,5,8),true,(167571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[124, 7, 63, 160, 163, 144, 38],⟨areaIndex (3,7,8),true,(102729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[125, 8, 64, 161, 19, 144, 15],⟨areaIndex (3,7,9),true,(304389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[13, 146, 29, 156, 43, 32, 162],⟨areaIndex (1,7,8),true,(25033/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(25033/200000)⟩, ⟨areaIndex (3,7,9),true,(304389/1000000)⟩, ⟨areaIndex (3,7,8),true,(102729/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(167571/1000000)⟩, ⟨areaIndex (2,8,9),false,(73251/200000)⟩, ⟨areaIndex (2,5,8),false,(613457/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(10129/62500)⟩, ⟨areaIndex (5,7,8),true,(142057/1000000)⟩, ⟨areaIndex (3,5,7),true,(251163/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(167799/1000000)⟩, ⟨areaIndex (4,5,7),true,(148081/1000000)⟩, ⟨areaIndex (2,7,9),true,(159049/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[86, 8, 154, 13, 192, 25, 189],⟨areaIndex (0,1,7),true,(13323/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[87, 9, 155, 14, 59, 41],⟨areaIndex (0,2,7),true,(22573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[88, 10, 156, 15, 137, 41],⟨areaIndex (0,3,7),false,(381931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[89, 11, 157, 16, 19, 170],⟨areaIndex (1,5,7),true,(160561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[90, 12, 158, 17, 90],⟨areaIndex (2,3,7),false,(562837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[91, 13, 159, 18, 161, 23],⟨areaIndex (2,7,9),true,(163497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[92, 14, 160, 19, 92],⟨areaIndex (3,5,7),false,(436799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[93, 48, 56, 164, 29, 23],⟨areaIndex (1,2,8),true,(7203/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[3, 10, 20, 165, 48, 47, 183],⟨areaIndex (0,5,8),true,(49847/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,5,7, true⟩,[4, 11, 21, 166, 163, 2],⟨areaIndex (5,7,8),false,(133963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,5,9, true⟩,[5, 12, 22, 167, 28, 130, 39],⟨areaIndex (5,8,9),false,(110901/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,8,9, false⟩,[16, 18, 23, 165, 15, 0],⟨areaIndex (7,8,9),false,(358443/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(358443/1000000)⟩, ⟨areaIndex (5,8,9),false,(110901/250000)⟩, ⟨areaIndex (5,7,8),false,(133963/500000)⟩,
   ⟨areaIndex (0,5,8),true,(49847/500000)⟩, ⟨areaIndex (1,2,8),true,(7203/40000)⟩, ⟨areaIndex (3,5,7),false,(436799/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(163497/1000000)⟩, ⟨areaIndex (2,3,7),false,(562837/1000000)⟩, ⟨areaIndex (1,5,7),true,(160561/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(381931/1000000)⟩, ⟨areaIndex (0,2,7),true,(22573/200000)⟩, ⟨areaIndex (0,1,7),true,(13323/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[133, 152, 155, 159, 25, 43, 6],⟨areaIndex (2,7,8),true,(94587/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[134, 153, 156, 160, 21, 23, 42],⟨areaIndex (5,7,8),true,(148309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[134, 40, 157, 55, 48, 189, 185],⟨areaIndex (0,7,8),true,(53311/500000)⟩⟩, .regular ⟨.polynomial 35,[0, 17],⟨areaIndex (0,2,3),true,(716201/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 2],⟨areaIndex (2,3,5),true,(11842/15625)⟩⟩, .regular ⟨.polynomial 58,[16, 2, 17],⟨areaIndex (0,1,8),true,(365017/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 54, 49],⟨areaIndex (0,2,4),true,(186803/500000)⟩⟩, .regular ⟨.polynomial 39,[25, 47, 162],⟨areaIndex (0,3,9),true,(101973/250000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 186, 177],⟨areaIndex (1,2,3),true,(14643/40000)⟩⟩, .regular ⟨.polynomial 41,[184, 17, 31],⟨areaIndex (1,4,5),true,(200821/500000)⟩⟩,
   .regular ⟨.polynomial 42,[179, 9, 24],⟨areaIndex (2,3,7),true,(384903/1000000)⟩⟩, .regular ⟨.polynomial 43,[54, 177, 33],⟨areaIndex (2,4,5),true,(200267/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(200267/500000)⟩, ⟨areaIndex (2,3,7),true,(384903/1000000)⟩, ⟨areaIndex (1,4,5),true,(200821/500000)⟩,
   ⟨areaIndex (1,2,3),true,(14643/40000)⟩, ⟨areaIndex (0,3,9),true,(101973/250000)⟩, ⟨areaIndex (0,2,4),true,(186803/500000)⟩,
   ⟨areaIndex (0,1,8),true,(365017/1000000)⟩, ⟨areaIndex (2,3,5),true,(11842/15625)⟩, ⟨areaIndex (0,2,3),true,(716201/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(53311/500000)⟩, ⟨areaIndex (5,7,8),true,(148309/1000000)⟩, ⟨areaIndex (2,7,8),true,(94587/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 44,[178, 11, 10],⟨areaIndex (2,5,8),true,(430483/1000000)⟩⟩, .regular ⟨.polynomial 45,[179, 19, 54],⟨areaIndex (2,5,9),true,(386019/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 197, 24, 6, 158],⟨areaIndex (0,3,7),true,(20929/125000)⟩⟩, .regular ⟨.polynomial 48,[6, 181, 43, 4, 113],⟨areaIndex (1,2,7),true,(46573/250000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 3, 44, 185, 114],⟨areaIndex (1,2,8),true,(20969/100000)⟩⟩, .regular ⟨.polynomial 59,[13, 178, 68, 49, 115],⟨areaIndex (0,3,4),true,(57117/500000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 179, 197, 50, 116],⟨areaIndex (1,3,4),true,(261171/1000000)⟩⟩, .regular ⟨.polynomial 5,[198, 188, 197, 14, 161],⟨areaIndex (3,5,8),true,(37351/200000)⟩⟩,
   .regular ⟨.polynomial 60,[46, 152, 188, 181, 15],⟨areaIndex (3,4,9),false,(654851/1000000)⟩⟩, .regular ⟨.polynomial 51,[222, 16, 72, 49, 161],⟨areaIndex (0,2,5),true,(111379/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 183, 211, 17, 49],⟨areaIndex (0,3,5),true,(120223/1000000)⟩⟩, .regular ⟨.polynomial 61,[0, 64, 210, 52, 28],⟨areaIndex (0,5,9),true,(8011/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(8011/62500)⟩, ⟨areaIndex (0,3,5),true,(120223/1000000)⟩, ⟨areaIndex (0,2,5),true,(111379/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(654851/1000000)⟩, ⟨areaIndex (3,5,8),true,(37351/200000)⟩, ⟨areaIndex (1,3,4),true,(261171/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(57117/500000)⟩, ⟨areaIndex (1,2,8),true,(20969/100000)⟩, ⟨areaIndex (1,2,7),true,(46573/250000)⟩,
   ⟨areaIndex (0,3,7),true,(20929/125000)⟩, ⟨areaIndex (2,5,9),true,(386019/1000000)⟩, ⟨areaIndex (2,5,8),true,(430483/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 62,[164, 51, 52, 185, 19],⟨areaIndex (1,4,5),false,(833887/1000000)⟩⟩, .regular ⟨.polynomial 7,[13, 54, 11, 186, 123],⟨areaIndex (4,5,9),true,(231491/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 192, 213, 15, 31],⟨areaIndex (0,2,7),true,(117599/1000000)⟩⟩, .regular ⟨.polynomial 8,[0, 40, 210, 16, 36],⟨areaIndex (2,7,9),true,(187447/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[16, 25, 43, 1, 70, 215, 45],⟨areaIndex (0,4,7),true,(77/625)⟩⟩, .regular ⟨.polynomial 65,[44, 13, 16, 204, 71, 37, 56],⟨areaIndex (1,7,8),true,(69883/500000)⟩⟩,
   .regular ⟨.polynomial 66,[217, 198, 213, 25, 6, 19, 177],⟨areaIndex (5,7,9),true,(28849/200000)⟩⟩, .regular ⟨.polynomial 14,[46, 199, 183, 26, 5, 200, 57],⟨areaIndex (5,8,9),true,(173987/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[2, 10, 29, 60, 26, 198, 49],⟨areaIndex (0,1,7),true,(141637/1000000)⟩⟩, .regular ⟨.polynomial 15,[46, 11, 216, 28, 25, 199, 167],⟨areaIndex (0,3,7),true,(35863/200000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 200, 55, 62, 209, 29, 61],⟨areaIndex (1,3,7),true,(114207/500000)⟩⟩, .regular ⟨.polynomial 68,[0, 22, 49, 63, 213, 201, 133],⟨areaIndex (1,7,8),true,(157649/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(157649/1000000)⟩, ⟨areaIndex (1,3,7),true,(114207/500000)⟩, ⟨areaIndex (0,3,7),true,(35863/200000)⟩,
   ⟨areaIndex (0,1,7),true,(141637/1000000)⟩, ⟨areaIndex (5,8,9),true,(173987/1000000)⟩, ⟨areaIndex (5,7,9),true,(28849/200000)⟩,
   ⟨areaIndex (1,7,8),true,(69883/500000)⟩, ⟨areaIndex (0,4,7),true,(77/625)⟩, ⟨areaIndex (2,7,9),true,(187447/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(117599/1000000)⟩, ⟨areaIndex (4,5,9),true,(231491/1000000)⟩, ⟨areaIndex (1,4,5),false,(833887/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 55,[1, 22, 49, 64, 69, 202, 134],⟨areaIndex (1,7,9),true,(124379/500000)⟩⟩, .regular ⟨.polynomial 56,[28, 59, 32, 212, 65, 58, 177],⟨areaIndex (2,4,7),true,(7427/40000)⟩⟩,
   .regular ⟨.polynomial 69,[33, 190, 24, 197, 206, 53, 170],⟨areaIndex (2,4,8),true,(149373/1000000)⟩⟩, .regular ⟨.polynomial 19,[35, 191, 21, 201, 32, 194, 65],⟨areaIndex (0,8,9),true,(181069/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[31, 8, 219, 202, 68, 195, 138],⟨areaIndex (1,8,9),true,(169657/1000000)⟩⟩, .regular ⟨.polynomial 21,[202, 203, 29, 196, 36, 193, 67],⟨areaIndex (5,8,9),true,(94097/500000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 8, 7],⟨areaIndex (0,1,3),true,(274683/500000)⟩⟩, .regular ⟨.polynomial 70,[10, 14, 218],⟨areaIndex (0,1,4),true,(357837/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 15, 6],⟨areaIndex (0,2,4),true,(213237/500000)⟩⟩, .regular ⟨.polynomial 25,[18, 189, 228],⟨areaIndex (2,7,9),false,(115543/250000)⟩⟩,
   .regular ⟨.polynomial 26,[29, 224, 215],⟨areaIndex (1,2,3),true,(39569/100000)⟩⟩, .regular ⟨.polynomial 71,[12, 55, 67],⟨areaIndex (1,3,5),true,(320069/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(320069/500000)⟩, ⟨areaIndex (1,2,3),true,(39569/100000)⟩, ⟨areaIndex (2,7,9),false,(115543/250000)⟩,
   ⟨areaIndex (0,2,4),true,(213237/500000)⟩, ⟨areaIndex (0,1,4),true,(357837/1000000)⟩, ⟨areaIndex (0,1,3),true,(274683/500000)⟩,
   ⟨areaIndex (5,8,9),true,(94097/500000)⟩, ⟨areaIndex (1,8,9),true,(169657/1000000)⟩, ⟨areaIndex (0,8,9),true,(181069/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(149373/1000000)⟩, ⟨areaIndex (2,4,7),true,(7427/40000)⟩, ⟨areaIndex (1,7,9),true,(124379/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[226, 7, 203],⟨areaIndex (1,3,9),true,(355657/1000000)⟩⟩, .regular ⟨.polynomial 72,[57, 13, 47],⟨areaIndex (1,5,8),true,(466519/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[219, 11, 209],⟨areaIndex (2,3,4),true,(335373/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 217, 73],⟨areaIndex (2,4,5),true,(106689/250000)⟩⟩,
   .regular ⟨.polynomial 30,[218, 24, 21],⟨areaIndex (2,5,9),true,(106173/250000)⟩⟩, .regular ⟨.polynomial 73,[70, 69, 11],⟨areaIndex (2,5,9),false,(395759/500000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 209, 12],⟨areaIndex (3,5,9),true,(467949/1000000)⟩⟩, .support 74 ⟨areaIndex (5,8,9), areaIndex (7,8,9), areaIndex (5,7,8), (1023/1000)⟩ [57, 55] ⟨areaIndex (5,8,9),false,(206219/500000)⟩,
   .regular ⟨.polynomial 32,[9],⟨areaIndex (1,2,5),true,(39569/100000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(664627/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(143311/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[207, 22, 242, 26, 62, 9, 17],⟨areaIndex (5,7,8),true,(6497/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(6497/40000)⟩, ⟨areaIndex (2,3,4),false,(143311/250000)⟩, ⟨areaIndex (2,4,5),false,(664627/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(39569/100000)⟩, ⟨areaIndex (5,8,9),false,(206219/500000)⟩, ⟨areaIndex (3,5,9),true,(467949/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(395759/500000)⟩, ⟨areaIndex (2,5,9),true,(106173/250000)⟩, ⟨areaIndex (2,4,5),true,(106689/250000)⟩,
   ⟨areaIndex (2,3,4),true,(335373/1000000)⟩, ⟨areaIndex (1,5,8),true,(466519/1000000)⟩, ⟨areaIndex (1,3,9),true,(355657/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[204, 32, 243, 33, 42, 9, 218],⟨areaIndex (3,4,7),true,(173603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[205, 33, 244, 34, 38, 56, 6],⟨areaIndex (3,5,7),true,(269151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[206, 34, 245, 35, 251, 10, 36],⟨areaIndex (4,5,7),true,(10209/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[205, 232, 241, 46, 20, 59],⟨areaIndex (0,3,8),true,(171629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,4, true⟩,[206, 233, 242, 47, 20, 19, 46],⟨areaIndex (0,4,8),true,(94807/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[207, 234, 243, 48, 8, 163],⟨areaIndex (2,5,8),false,(303667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[208, 235, 244, 49, 18, 61],⟨areaIndex (3,5,8),true,(189593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[209, 236, 245, 50, 57, 15, 228],⟨areaIndex (4,5,8),true,(90059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[43, 5, 76, 243, 21, 17, 63],⟨areaIndex (2,3,7),true,(394309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[44, 6, 77, 244, 52, 30, 56],⟨areaIndex (2,7,8),true,(192539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[45, 7, 78, 245, 248, 229, 3],⟨areaIndex (3,7,8),true,(25943/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[169, 9, 237, 2, 67, 49],⟨areaIndex (0,2,7),true,(121857/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(121857/1000000)⟩, ⟨areaIndex (3,7,8),true,(25943/250000)⟩, ⟨areaIndex (2,7,8),true,(192539/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(394309/1000000)⟩, ⟨areaIndex (4,5,8),true,(90059/500000)⟩, ⟨areaIndex (3,5,8),true,(189593/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(303667/500000)⟩, ⟨areaIndex (0,4,8),true,(94807/500000)⟩, ⟨areaIndex (0,3,8),true,(171629/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(10209/62500)⟩, ⟨areaIndex (3,5,7),true,(269151/1000000)⟩, ⟨areaIndex (3,4,7),true,(173603/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[170, 10, 238, 3, 219, 49],⟨areaIndex (0,3,7),false,(179923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[171, 11, 239, 4, 16, 25],⟨areaIndex (1,5,7),true,(183057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[172, 12, 240, 5, 172],⟨areaIndex (2,3,7),false,(544849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[173, 13, 241, 6, 243, 22],⟨areaIndex (2,7,9),true,(97083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[174, 14, 242, 7, 174],⟨areaIndex (3,5,7),false,(419691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[175, 10, 64, 246, 30, 20],⟨areaIndex (1,2,8),true,(1827/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[3, 7, 8, 247, 56, 55, 265],⟨areaIndex (0,5,8),true,(2653/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[4, 8, 9, 248, 214, 33],⟨areaIndex (2,8,9),false,(355783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[5, 9, 10, 249, 29, 19],⟨areaIndex (3,4,8),true,(93507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[6, 10, 11, 250, 76, 19],⟨areaIndex (3,5,8),true,(11893/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,5,7, true⟩,[7, 11, 12, 251, 248, 5],⟨areaIndex (5,7,8),false,(250407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[25, 20, 249, 45, 245, 235, 41],⟨areaIndex (7,8,9),true,(59797/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(59797/500000)⟩, ⟨areaIndex (5,7,8),false,(250407/1000000)⟩, ⟨areaIndex (3,5,8),true,(11893/62500)⟩,
   ⟨areaIndex (3,4,8),true,(93507/1000000)⟩, ⟨areaIndex (2,8,9),false,(355783/1000000)⟩, ⟨areaIndex (0,5,8),true,(2653/25000)⟩,
   ⟨areaIndex (1,2,8),true,(1827/8000)⟩, ⟨areaIndex (3,5,7),false,(419691/1000000)⟩, ⟨areaIndex (2,7,9),true,(97083/500000)⟩,
   ⟨areaIndex (2,3,7),false,(544849/1000000)⟩, ⟨areaIndex (1,5,7),true,(183057/1000000)⟩, ⟨areaIndex (0,3,7),false,(179923/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,8,9, false⟩,[18, 24, 14, 250, 4, 28],⟨areaIndex (7,8,9),false,(334131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[64, 237, 240, 4, 80, 33, 32],⟨areaIndex (2,5,8),true,(29519/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[65, 238, 241, 5, 17, 48, 10],⟨areaIndex (2,7,8),true,(216517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[66, 239, 242, 6, 25, 24, 56],⟨areaIndex (5,7,8),true,(20587/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[220, 46, 243, 6, 54, 275, 271],⟨areaIndex (0,7,8),true,(112893/1000000)⟩⟩, .regular ⟨.polynomial 35,[0, 18],⟨areaIndex (0,2,3),true,(144703/200000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 2],⟨areaIndex (2,3,5),true,(387659/500000)⟩⟩, .regular ⟨.polynomial 58,[58, 2, 55],⟨areaIndex (0,1,8),true,(412179/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 63, 54],⟨areaIndex (0,2,4),true,(107683/250000)⟩⟩, .regular ⟨.polynomial 39,[29, 53, 248],⟨areaIndex (0,3,9),true,(222849/500000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 272, 263],⟨areaIndex (1,2,3),true,(663/1600)⟩⟩, .regular ⟨.polynomial 75,[60, 21, 33],⟨areaIndex (1,3,5),true,(340311/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(340311/500000)⟩, ⟨areaIndex (1,2,3),true,(663/1600)⟩, ⟨areaIndex (0,3,9),true,(222849/500000)⟩,
   ⟨areaIndex (0,2,4),true,(107683/250000)⟩, ⟨areaIndex (0,1,8),true,(412179/1000000)⟩, ⟨areaIndex (2,3,5),true,(387659/500000)⟩,
   ⟨areaIndex (0,2,3),true,(144703/200000)⟩, ⟨areaIndex (0,7,8),true,(112893/1000000)⟩, ⟨areaIndex (5,7,8),true,(20587/125000)⟩,
   ⟨areaIndex (2,7,8),true,(216517/1000000)⟩, ⟨areaIndex (2,5,8),true,(29519/62500)⟩, ⟨areaIndex (7,8,9),false,(334131/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 76,[22, 60, 8],⟨areaIndex (1,5,8),true,(252701/500000)⟩⟩, .regular ⟨.polynomial 77,[266, 58, 16],⟨areaIndex (2,3,4),true,(8397/25000)⟩⟩,
   .regular ⟨.polynomial 78,[196, 267, 12],⟨areaIndex (3,5,8),false,(5339/15625)⟩⟩, .regular ⟨.polynomial 42,[268, 12, 28],⟨areaIndex (2,3,7),true,(413289/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[62, 266, 37],⟨areaIndex (2,4,5),true,(442019/1000000)⟩⟩, .regular ⟨.polynomial 44,[267, 14, 13],⟨areaIndex (2,5,8),true,(474213/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[268, 26, 71],⟨areaIndex (2,5,9),true,(431411/1000000)⟩⟩, .regular ⟨.polynomial 79,[21, 258, 61],⟨areaIndex (3,5,9),true,(235741/500000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 259, 20],⟨areaIndex (3,7,9),true,(158183/500000)⟩⟩, .regular ⟨.polynomial 47,[15, 288, 33, 11, 249],⟨areaIndex (0,3,7),true,(90371/500000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 272, 49, 6, 204],⟨areaIndex (1,2,7),true,(22279/100000)⟩⟩, .regular ⟨.polynomial 4,[64, 276, 17, 285, 249],⟨areaIndex (0,3,8),true,(172621/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(172621/1000000)⟩, ⟨areaIndex (1,2,7),true,(22279/100000)⟩, ⟨areaIndex (0,3,7),true,(90371/500000)⟩,
   ⟨areaIndex (3,7,9),true,(158183/500000)⟩, ⟨areaIndex (3,5,9),true,(235741/500000)⟩, ⟨areaIndex (2,5,9),true,(431411/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(474213/1000000)⟩, ⟨areaIndex (2,4,5),true,(442019/1000000)⟩, ⟨areaIndex (2,3,7),true,(413289/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(5339/15625)⟩, ⟨areaIndex (2,3,4),true,(8397/25000)⟩, ⟨areaIndex (1,5,8),true,(252701/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 59,[18, 269, 85, 10, 206],⟨areaIndex (0,3,4),true,(118707/1000000)⟩⟩, .regular ⟨.polynomial 50,[14, 270, 13, 11, 207],⟨areaIndex (1,3,4),true,(36817/125000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 279, 288, 19, 252],⟨areaIndex (3,5,8),true,(197447/1000000)⟩⟩, .regular ⟨.polynomial 60,[52, 243, 279, 272, 20],⟨areaIndex (3,4,9),false,(296279/500000)⟩⟩,
   .regular ⟨.polynomial 80,[14, 41, 281, 51, 37],⟨areaIndex (3,4,8),true,(93603/1000000)⟩⟩, .regular ⟨.polynomial 51,[314, 22, 90, 56, 253],⟨areaIndex (0,2,5),true,(60543/500000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 275, 303, 23, 56],⟨areaIndex (0,3,5),true,(15679/125000)⟩⟩, .regular ⟨.polynomial 61,[0, 84, 302, 11, 38],⟨areaIndex (0,5,9),true,(73793/500000)⟩⟩,
   .regular ⟨.polynomial 62,[256, 58, 59, 277, 25],⟨areaIndex (1,4,5),false,(39989/50000)⟩⟩, .regular ⟨.polynomial 81,[60, 55, 21, 283, 215],⟨areaIndex (1,5,7),true,(23401/125000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 14, 15, 279, 216],⟨areaIndex (4,5,9),true,(274007/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 285, 306, 19, 42],⟨areaIndex (0,2,7),true,(8227/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(8227/62500)⟩, ⟨areaIndex (4,5,9),true,(274007/1000000)⟩, ⟨areaIndex (1,5,7),true,(23401/125000)⟩,
   ⟨areaIndex (1,4,5),false,(39989/50000)⟩, ⟨areaIndex (0,5,9),true,(73793/500000)⟩, ⟨areaIndex (0,3,5),true,(15679/125000)⟩,
   ⟨areaIndex (0,2,5),true,(60543/500000)⟩, ⟨areaIndex (3,4,8),true,(93603/1000000)⟩, ⟨areaIndex (3,4,9),false,(296279/500000)⟩,
   ⟨areaIndex (3,5,8),true,(197447/1000000)⟩, ⟨areaIndex (1,3,4),true,(36817/125000)⟩, ⟨areaIndex (0,3,4),true,(118707/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 8,[0, 15, 303, 20, 47],⟨areaIndex (2,7,9),true,(111269/500000)⟩⟩, .regular ⟨.polynomial 82,[299, 19, 24, 290, 22],⟨areaIndex (1,2,8),true,(266623/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[21, 33, 54, 2, 83, 309, 56],⟨areaIndex (0,4,7),true,(5763/40000)⟩⟩, .regular ⟨.polynomial 65,[55, 16, 21, 298, 84, 5, 65],⟨areaIndex (1,7,8),true,(168807/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[26, 27, 285, 2, 23, 302, 222],⟨areaIndex (1,4,8),true,(259821/1000000)⟩⟩, .regular ⟨.polynomial 66,[312, 293, 308, 34, 9, 25, 272],⟨areaIndex (5,7,9),true,(79579/500000)⟩⟩,
   .regular ⟨.polynomial 67,[2, 12, 37, 69, 34, 292, 60],⟨areaIndex (0,1,7),true,(170323/1000000)⟩⟩, .regular ⟨.polynomial 15,[22, 13, 310, 36, 33, 293, 73],⟨areaIndex (0,3,7),true,(191861/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 294, 67, 71, 303, 37, 70],⟨areaIndex (1,3,7),true,(126529/500000)⟩⟩, .regular ⟨.polynomial 68,[0, 27, 58, 72, 307, 295, 227],⟨areaIndex (1,7,8),true,(37423/200000)⟩⟩,
   .regular ⟨.polynomial 55,[1, 27, 25, 73, 81, 296, 228],⟨areaIndex (1,7,9),true,(73713/250000)⟩⟩, .regular ⟨.polynomial 56,[36, 68, 40, 306, 74, 70, 271],⟨areaIndex (2,4,7),true,(210941/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(210941/1000000)⟩, ⟨areaIndex (1,7,9),true,(73713/250000)⟩, ⟨areaIndex (1,7,8),true,(37423/200000)⟩,
   ⟨areaIndex (1,3,7),true,(126529/500000)⟩, ⟨areaIndex (0,3,7),true,(191861/1000000)⟩, ⟨areaIndex (0,1,7),true,(170323/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(79579/500000)⟩, ⟨areaIndex (1,4,8),true,(259821/1000000)⟩, ⟨areaIndex (1,7,8),true,(168807/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(5763/40000)⟩, ⟨areaIndex (1,2,8),true,(266623/1000000)⟩, ⟨areaIndex (2,7,9),true,(111269/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 69,[41, 284, 29, 19, 300, 64, 264],⟨areaIndex (2,4,8),true,(39569/250000)⟩⟩, .regular ⟨.polynomial 19,[43, 285, 24, 295, 40, 288, 74],⟨areaIndex (0,8,9),true,(206517/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[295, 296, 33, 289, 43, 286, 75],⟨areaIndex (5,8,9),true,(212581/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 7, 6],⟨areaIndex (0,1,3),true,(307621/500000)⟩⟩,
   .regular ⟨.polynomial 70,[9, 13, 311],⟨areaIndex (0,1,4),true,(203699/500000)⟩⟩, .regular ⟨.polynomial 84,[17, 9, 37],⟨areaIndex (0,2,3),true,(368391/500000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 15, 6],⟨areaIndex (0,2,4),true,(60831/125000)⟩⟩, .regular ⟨.polynomial 25,[19, 322, 18],⟨areaIndex (0,2,9),true,(44717/100000)⟩⟩,
   .regular ⟨.polynomial 85,[32, 6, 295],⟨areaIndex (0,3,9),true,(236069/500000)⟩⟩, .regular ⟨.polynomial 26,[19, 319, 310],⟨areaIndex (1,2,3),true,(452623/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[13, 24, 80],⟨areaIndex (1,3,5),true,(709417/1000000)⟩⟩, .regular ⟨.polynomial 86,[318, 25, 80],⟨areaIndex (1,4,5),true,(13861/31250)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(13861/31250)⟩, ⟨areaIndex (1,3,5),true,(709417/1000000)⟩, ⟨areaIndex (1,2,3),true,(452623/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(236069/500000)⟩, ⟨areaIndex (0,2,9),true,(44717/100000)⟩, ⟨areaIndex (0,2,4),true,(60831/125000)⟩,
   ⟨areaIndex (0,2,3),true,(368391/500000)⟩, ⟨areaIndex (0,1,4),true,(203699/500000)⟩, ⟨areaIndex (0,1,3),true,(307621/500000)⟩,
   ⟨areaIndex (5,8,9),true,(212581/1000000)⟩, ⟨areaIndex (0,8,9),true,(206517/1000000)⟩, ⟨areaIndex (2,4,8),true,(39569/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 72,[26, 14, 56],⟨areaIndex (1,5,8),true,(539019/1000000)⟩⟩, .regular ⟨.polynomial 28,[314, 12, 32],⟨areaIndex (2,3,4),true,(344879/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[46, 312, 84],⟨areaIndex (2,3,5),true,(9693/12500)⟩⟩, .regular ⟨.polynomial 29,[15, 313, 84],⟨areaIndex (2,4,5),true,(93457/200000)⟩⟩,
   .regular ⟨.polynomial 30,[314, 27, 22],⟨areaIndex (2,5,9),true,(59337/125000)⟩⟩, .regular ⟨.polynomial 88,[36, 304, 301],⟨areaIndex (3,4,9),true,(279603/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[39, 305, 15],⟨areaIndex (3,5,9),true,(125757/250000)⟩⟩, .support 74 ⟨areaIndex (5,8,9), areaIndex (7,8,9), areaIndex (5,7,8), (1023/1000)⟩ [68, 66] ⟨areaIndex (5,8,9),false,(185933/500000)⟩,
   .regular ⟨.polynomial 32,[10],⟨areaIndex (1,2,5),true,(452623/1000000)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (2,4,5),false,(655121/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(106543/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[303, 24, 338, 28, 90, 30, 307],⟨areaIndex (4,7,8),true,(15217/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(15217/100000)⟩, ⟨areaIndex (2,3,4),false,(106543/200000)⟩, ⟨areaIndex (2,4,5),false,(655121/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(452623/1000000)⟩, ⟨areaIndex (5,8,9),false,(185933/500000)⟩, ⟨areaIndex (3,5,9),true,(125757/250000)⟩,
   ⟨areaIndex (3,4,9),true,(279603/1000000)⟩, ⟨areaIndex (2,5,9),true,(59337/125000)⟩, ⟨areaIndex (2,4,5),true,(93457/200000)⟩,
   ⟨areaIndex (2,3,5),true,(9693/12500)⟩, ⟨areaIndex (2,3,4),true,(344879/1000000)⟩, ⟨areaIndex (1,5,8),true,(539019/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[304, 25, 339, 29, 77, 11, 21],⟨areaIndex (5,7,8),true,(92321/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,3, true⟩,[301, 36, 340, 37, 19, 16],⟨areaIndex (0,3,7),true,(7769/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[302, 37, 341, 38, 49, 12, 8],⟨areaIndex (3,4,7),true,(45363/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[303, 38, 342, 39, 44, 12, 8],⟨areaIndex (3,5,7),true,(72291/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[304, 39, 343, 40, 349, 12, 41],⟨areaIndex (4,5,7),true,(90077/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[303, 330, 339, 39, 25, 23],⟨areaIndex (0,3,8),true,(91677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,4, true⟩,[304, 331, 340, 40, 25, 23, 53],⟨areaIndex (0,4,8),true,(51939/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[305, 332, 341, 41, 20, 16],⟨areaIndex (3,5,8),true,(25171/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[306, 333, 342, 42, 20, 16, 325],⟨areaIndex (4,5,8),true,(95649/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[48, 4, 47, 340, 23, 19, 18],⟨areaIndex (2,3,7),true,(83843/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[49, 5, 48, 341, 44, 33, 64],⟨areaIndex (2,7,8),true,(219419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[50, 6, 49, 342, 345, 54, 3],⟨areaIndex (3,7,8),true,(52871/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(52871/500000)⟩, ⟨areaIndex (2,7,8),true,(219419/1000000)⟩, ⟨areaIndex (2,3,7),true,(83843/200000)⟩,
   ⟨areaIndex (4,5,8),true,(95649/500000)⟩, ⟨areaIndex (3,5,8),true,(25171/125000)⟩, ⟨areaIndex (0,4,8),true,(51939/250000)⟩,
   ⟨areaIndex (0,3,8),true,(91677/500000)⟩, ⟨areaIndex (4,5,7),true,(90077/500000)⟩, ⟨areaIndex (3,5,7),true,(72291/250000)⟩,
   ⟨areaIndex (3,4,7),true,(45363/250000)⟩, ⟨areaIndex (0,3,7),true,(7769/40000)⟩, ⟨areaIndex (5,7,8),true,(92321/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[266, 8, 334, 2, 315, 53],⟨areaIndex (0,3,7),false,(329681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[267, 9, 335, 3, 267],⟨areaIndex (2,3,7),false,(131209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[268, 10, 336, 4, 268],⟨areaIndex (2,5,7),false,(198621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[269, 11, 337, 5, 339, 22],⟨areaIndex (2,7,9),true,(11447/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[270, 12, 338, 6, 270],⟨areaIndex (3,5,7),false,(78957/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[271, 9, 71, 342, 31, 20],⟨areaIndex (1,2,8),true,(141529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[272, 10, 72, 343, 342, 25],⟨areaIndex (2,8,9),true,(97297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,7, true⟩,[5, 7, 8, 344, 55, 6],⟨areaIndex (0,7,8),false,(178319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,3, true⟩,[6, 8, 9, 345, 6],⟨areaIndex (2,3,8),false,(7987/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,2,4, false⟩,[7, 9, 10, 346, 22, 45],⟨areaIndex (2,4,8),false,(73403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,5, false⟩,[8, 10, 11, 347, 276, 7],⟨areaIndex (2,5,8),false,(299369/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[9, 11, 12, 348, 33, 20],⟨areaIndex (3,4,8),true,(101637/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101637/1000000)⟩, ⟨areaIndex (2,5,8),false,(299369/500000)⟩, ⟨areaIndex (2,4,8),false,(73403/250000)⟩,
   ⟨areaIndex (2,3,8),false,(7987/40000)⟩, ⟨areaIndex (0,7,8),false,(178319/1000000)⟩, ⟨areaIndex (2,8,9),true,(97297/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(141529/500000)⟩, ⟨areaIndex (3,5,7),false,(78957/200000)⟩, ⟨areaIndex (2,7,9),true,(11447/50000)⟩,
   ⟨areaIndex (2,5,7),false,(198621/1000000)⟩, ⟨areaIndex (2,3,7),false,(131209/250000)⟩, ⟨areaIndex (0,3,7),false,(329681/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[10, 12, 13, 349, 33, 20],⟨areaIndex (3,5,8),true,(12967/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,5,7, true⟩,[11, 13, 14, 350, 347, 8],⟨areaIndex (5,7,8),false,(226553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[28, 21, 348, 50, 7, 334, 47],⟨areaIndex (7,8,9),true,(26537/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,5, true⟩,[4, 26, 16, 349, 30, 38],⟨areaIndex (1,5,7),true,(111653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, true⟩,[5, 27, 17, 350, 282, 7],⟨areaIndex (2,3,7),false,(517429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[6, 28, 18, 351, 31, 52],⟨areaIndex (2,4,7),false,(1307/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[74, 338, 341, 6, 48, 47, 46],⟨areaIndex (0,2,8),true,(498819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[75, 339, 342, 7, 40, 39, 38],⟨areaIndex (2,5,8),true,(12923/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[76, 340, 343, 8, 22, 56, 16],⟨areaIndex (2,7,8),true,(61679/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[321, 54, 344, 8, 31, 376, 372],⟨areaIndex (0,7,8),true,(119353/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 28, 359],⟨areaIndex (0,2,3),true,(775173/1000000)⟩⟩, .regular ⟨.polynomial 38,[71, 374, 19],⟨areaIndex (0,2,9),true,(113393/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(113393/250000)⟩, ⟨areaIndex (0,2,3),true,(775173/1000000)⟩, ⟨areaIndex (0,7,8),true,(119353/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(61679/250000)⟩, ⟨areaIndex (2,5,8),true,(12923/25000)⟩, ⟨areaIndex (0,2,8),true,(498819/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(1307/4000)⟩, ⟨areaIndex (2,3,7),false,(517429/1000000)⟩, ⟨areaIndex (1,5,7),true,(111653/500000)⟩,
   ⟨areaIndex (7,8,9),true,(26537/200000)⟩, ⟨areaIndex (5,7,8),false,(226553/1000000)⟩, ⟨areaIndex (3,5,8),true,(12967/62500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 39,[30, 58, 347],⟨areaIndex (0,3,9),true,(482871/1000000)⟩⟩, .regular ⟨.polynomial 40,[19, 371, 362],⟨areaIndex (1,2,3),true,(234529/500000)⟩⟩,
   .regular ⟨.polynomial 75,[65, 10, 34],⟨areaIndex (1,3,5),true,(95691/125000)⟩⟩, .regular ⟨.polynomial 41,[370, 11, 34],⟨areaIndex (1,4,5),true,(24823/50000)⟩⟩,
   .regular ⟨.polynomial 76,[12, 66, 39],⟨areaIndex (1,5,8),true,(595063/1000000)⟩⟩, .regular ⟨.polynomial 77,[366, 64, 17],⟨areaIndex (2,3,4),true,(352913/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[367, 10, 17],⟨areaIndex (2,3,5),true,(51087/62500)⟩⟩, .regular ⟨.polynomial 78,[297, 368, 11],⟨areaIndex (3,5,8),false,(7427/25000)⟩⟩,
   .regular ⟨.polynomial 42,[369, 11, 32],⟨areaIndex (2,3,7),true,(222729/500000)⟩⟩, .regular ⟨.polynomial 42,[16, 370, 33],⟨areaIndex (2,7,8),false,(318687/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[70, 368, 41],⟨areaIndex (2,4,5),true,(96819/200000)⟩⟩, .regular ⟨.polynomial 44,[369, 14, 46],⟨areaIndex (2,5,8),true,(262179/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(262179/500000)⟩, ⟨areaIndex (2,4,5),true,(96819/200000)⟩, ⟨areaIndex (2,7,8),false,(318687/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(222729/500000)⟩, ⟨areaIndex (3,5,8),false,(7427/25000)⟩, ⟨areaIndex (2,3,5),true,(51087/62500)⟩,
   ⟨areaIndex (2,3,4),true,(352913/1000000)⟩, ⟨areaIndex (1,5,8),true,(595063/1000000)⟩, ⟨areaIndex (1,4,5),true,(24823/50000)⟩,
   ⟨areaIndex (1,3,5),true,(95691/125000)⟩, ⟨areaIndex (1,2,3),true,(234529/500000)⟩, ⟨areaIndex (0,3,9),true,(482871/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 45,[370, 32, 78],⟨areaIndex (2,5,9),true,(240549/500000)⟩⟩, .regular ⟨.polynomial 89,[25, 360, 357],⟨areaIndex (3,4,9),true,(287637/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[25, 361, 71],⟨areaIndex (3,5,9),true,(513053/1000000)⟩⟩, .regular ⟨.polynomial 46,[39, 362, 24],⟨areaIndex (3,7,9),true,(331427/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 391, 88, 15, 352],⟨areaIndex (0,3,7),true,(6301/31250)⟩⟩, .regular ⟨.polynomial 90,[15, 6, 56, 11, 307],⟨areaIndex (1,2,4),true,(213233/500000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 376, 57, 9, 308],⟨areaIndex (1,2,7),true,(270393/1000000)⟩⟩, .regular ⟨.polynomial 91,[380, 6, 379, 7, 309],⟨areaIndex (2,8,9),true,(20619/200000)⟩⟩,
   .regular ⟨.polynomial 50,[18, 373, 17, 14, 310],⟨areaIndex (1,3,4),true,(345961/1000000)⟩⟩, .regular ⟨.polynomial 5,[18, 382, 391, 14, 13],⟨areaIndex (1,2,3),true,(61941/125000)⟩⟩,
   .regular ⟨.polynomial 92,[19, 369, 392, 7, 14],⟨areaIndex (1,3,9),true,(80051/200000)⟩⟩, .regular ⟨.polynomial 93,[16, 47, 384, 55, 30],⟨areaIndex (3,5,8),true,(43803/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(43803/200000)⟩, ⟨areaIndex (1,3,9),true,(80051/200000)⟩, ⟨areaIndex (1,2,3),true,(61941/125000)⟩,
   ⟨areaIndex (1,3,4),true,(345961/1000000)⟩, ⟨areaIndex (2,8,9),true,(20619/200000)⟩, ⟨areaIndex (1,2,7),true,(270393/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(213233/500000)⟩, ⟨areaIndex (0,3,7),true,(6301/31250)⟩, ⟨areaIndex (3,7,9),true,(331427/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(513053/1000000)⟩, ⟨areaIndex (3,4,9),true,(287637/1000000)⟩, ⟨areaIndex (2,5,9),true,(240549/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 51,[417, 17, 101, 63, 356],⟨areaIndex (0,2,5),true,(33589/250000)⟩⟩, .regular ⟨.polynomial 52,[0, 378, 406, 18, 63],⟨areaIndex (0,3,5),true,(33777/250000)⟩⟩,
   .regular ⟨.polynomial 94,[0, 61, 405, 2, 45],⟨areaIndex (0,5,8),true,(3587/31250)⟩⟩, .regular ⟨.polynomial 61,[1, 93, 406, 12, 46],⟨areaIndex (0,5,9),true,(175329/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[67, 63, 23, 386, 41],⟨areaIndex (1,5,7),true,(232011/1000000)⟩⟩, .regular ⟨.polynomial 96,[408, 91, 31, 0, 39],⟨areaIndex (0,1,7),true,(199039/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[13, 388, 409, 21, 49],⟨areaIndex (0,2,7),true,(30487/200000)⟩⟩, .regular ⟨.polynomial 97,[410, 15, 406, 63, 54],⟨areaIndex (5,7,9),true,(175063/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[411, 68, 34, 63, 42],⟨areaIndex (0,4,7),true,(78687/500000)⟩⟩, .regular ⟨.polynomial 99,[14, 66, 400, 24, 39],⟨areaIndex (1,3,7),true,(138471/500000)⟩⟩,
   .regular ⟨.polynomial 100,[15, 70, 401, 37, 40],⟨areaIndex (1,7,8),true,(12259/62500)⟩⟩, .regular ⟨.polynomial 101,[40, 59, 37, 396, 25],⟨areaIndex (0,3,8),true,(10017/50000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(10017/50000)⟩, ⟨areaIndex (1,7,8),true,(12259/62500)⟩, ⟨areaIndex (1,3,7),true,(138471/500000)⟩,
   ⟨areaIndex (0,4,7),true,(78687/500000)⟩, ⟨areaIndex (5,7,9),true,(175063/1000000)⟩, ⟨areaIndex (0,2,7),true,(30487/200000)⟩,
   ⟨areaIndex (0,1,7),true,(199039/1000000)⟩, ⟨areaIndex (1,5,7),true,(232011/1000000)⟩, ⟨areaIndex (0,5,9),true,(175329/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3587/31250)⟩, ⟨areaIndex (0,3,5),true,(33777/250000)⟩, ⟨areaIndex (0,2,5),true,(33589/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 102,[41, 380, 65, 16, 50],⟨areaIndex (0,8,9),true,(115473/500000)⟩⟩, .regular ⟨.polynomial 82,[407, 25, 32, 398, 29],⟨areaIndex (1,2,8),true,(350431/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[408, 95, 33, 385, 30],⟨areaIndex (1,8,9),true,(25283/100000)⟩⟩, .regular ⟨.polynomial 104,[400, 74, 27, 63, 29],⟨areaIndex (3,5,8),true,(227867/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[28, 384, 20, 67, 80],⟨areaIndex (2,4,8),true,(184171/1000000)⟩⟩, .regular ⟨.polynomial 105,[29, 385, 21, 68, 55],⟨areaIndex (5,8,9),true,(233257/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[2, 386, 389, 69, 82],⟨areaIndex (3,4,8),true,(104829/1000000)⟩⟩, .regular ⟨.polynomial 107,[67, 1, 390, 78, 35],⟨areaIndex (7,8,9),true,(70413/500000)⟩⟩,
   .regular ⟨.polynomial 108,[2, 45, 24, 18, 31, 8, 57],⟨areaIndex (0,3,9),true,(486233/1000000)⟩⟩, .regular ⟨.polynomial 109,[1, 426, 3, 12, 13, 74, 55],⟨areaIndex (0,4,9),true,(190189/500000)⟩⟩,
   .regular ⟨.polynomial 110,[41, 421, 4, 16, 7, 425, 376],⟨areaIndex (0,7,8),true,(132463/1000000)⟩⟩, .regular ⟨.polynomial 111,[408, 422, 394, 16, 407, 0, 70],⟨areaIndex (2,8,9),true,(106601/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(106601/1000000)⟩, ⟨areaIndex (0,7,8),true,(132463/1000000)⟩, ⟨areaIndex (0,4,9),true,(190189/500000)⟩,
   ⟨areaIndex (0,3,9),true,(486233/1000000)⟩, ⟨areaIndex (7,8,9),true,(70413/500000)⟩, ⟨areaIndex (3,4,8),true,(104829/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(233257/1000000)⟩, ⟨areaIndex (2,4,8),true,(184171/1000000)⟩, ⟨areaIndex (3,5,8),true,(227867/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(25283/100000)⟩, ⟨areaIndex (1,2,8),true,(350431/1000000)⟩, ⟨areaIndex (0,8,9),true,(115473/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 64,[37, 1, 75, 17, 7, 427, 61],⟨areaIndex (0,4,7),true,(184409/1000000)⟩⟩, .regular ⟨.polynomial 112,[37, 424, 7, 18, 1, 428, 65],⟨areaIndex (2,5,9),true,(528467/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[28, 3, 16, 55, 31, 14, 57],⟨areaIndex (0,1,8),true,(498529/1000000)⟩⟩, .regular ⟨.polynomial 114,[33, 426, 418, 51, 32, 5, 391],⟨areaIndex (2,4,7),true,(248367/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[48, 427, 23, 6, 419, 24, 392],⟨areaIndex (4,5,7),true,(20269/100000)⟩⟩, .regular ⟨.polynomial 116,[63, 393, 18, 25, 48, 428, 24],⟨areaIndex (0,8,9),false,(339393/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[25, 17, 19, 26, 49, 429, 394],⟨areaIndex (5,7,8),true,(96359/500000)⟩⟩, .regular ⟨.polynomial 117,[48, 430, 413, 10, 46, 27, 74],⟨areaIndex (0,2,9),true,(50493/100000)⟩⟩,
   .regular ⟨.polynomial 118,[47, 19, 80, 0, 417, 431, 46],⟨areaIndex (0,3,9),true,(129373/250000)⟩⟩, .regular ⟨.polynomial 119,[26, 427, 10, 35, 62, 23, 47],⟨areaIndex (0,1,3),true,(683929/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[48, 401, 27, 428, 11, 36, 63],⟨areaIndex (1,3,7),false,(183367/500000)⟩⟩, .regular ⟨.polynomial 120,[28, 36, 434, 37, 3, 25, 402],⟨areaIndex (2,7,9),true,(299503/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(299503/1000000)⟩, ⟨areaIndex (1,3,7),false,(183367/500000)⟩, ⟨areaIndex (0,1,3),true,(683929/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(129373/250000)⟩, ⟨areaIndex (0,2,9),true,(50493/100000)⟩, ⟨areaIndex (5,7,8),true,(96359/500000)⟩,
   ⟨areaIndex (0,8,9),false,(339393/1000000)⟩, ⟨areaIndex (4,5,7),true,(20269/100000)⟩, ⟨areaIndex (2,4,7),true,(248367/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(498529/1000000)⟩, ⟨areaIndex (2,5,9),true,(528467/1000000)⟩, ⟨areaIndex (0,4,7),true,(184409/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 121,[418, 430, 5, 38, 48, 26, 50],⟨areaIndex (1,3,5),true,(782469/1000000)⟩⟩, .regular ⟨.polynomial 122,[19, 39, 13, 0, 11, 431, 74],⟨areaIndex (1,3,9),true,(207223/500000)⟩⟩,
   .regular ⟨.polynomial 123,[46, 455, 437, 1, 5, 33, 392],⟨areaIndex (0,3,7),true,(236477/1000000)⟩⟩, .regular ⟨.polynomial 124,[57, 34, 416, 44, 56, 430, 101],⟨areaIndex (1,3,7),true,(69851/250000)⟩⟩,
   .regular ⟨.polynomial 65,[91, 45, 52, 431, 23, 35, 102],⟨areaIndex (1,7,8),true,(218617/1000000)⟩⟩, .regular ⟨.polynomial 125,[23, 46, 17, 36, 15, 0, 78],⟨areaIndex (1,7,9),true,(169803/500000)⟩⟩,
   .regular ⟨.polynomial 126,[419, 0, 51, 433, 52, 37, 7],⟨areaIndex (4,5,9),true,(99549/250000)⟩⟩, .regular ⟨.polynomial 127,[448, 427, 0, 68, 39, 61, 357],⟨areaIndex (0,4,9),true,(104519/250000)⟩⟩,
   .regular ⟨.polynomial 128,[97, 428, 412, 69, 0, 429, 14],⟨areaIndex (2,3,4),true,(383901/1000000)⟩⟩, .regular ⟨.polynomial 129,[16, 47, 40, 0, 436, 62, 76],⟨areaIndex (1,4,5),true,(256581/500000)⟩⟩,
   .regular ⟨.polynomial 14,[97, 430, 414, 63, 3, 431, 107],⟨areaIndex (5,8,9),true,(24561/100000)⟩⟩, .regular ⟨.polynomial 130,[13, 429, 7, 46, 8, 110, 361],⟨areaIndex (0,1,7),true,(9181/40000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(9181/40000)⟩, ⟨areaIndex (5,8,9),true,(24561/100000)⟩, ⟨areaIndex (1,4,5),true,(256581/500000)⟩,
   ⟨areaIndex (2,3,4),true,(383901/1000000)⟩, ⟨areaIndex (0,4,9),true,(104519/250000)⟩, ⟨areaIndex (4,5,9),true,(99549/250000)⟩,
   ⟨areaIndex (1,7,9),true,(169803/500000)⟩, ⟨areaIndex (1,7,8),true,(218617/1000000)⟩, ⟨areaIndex (1,3,7),true,(69851/250000)⟩,
   ⟨areaIndex (0,3,7),true,(236477/1000000)⟩, ⟨areaIndex (1,3,9),true,(207223/500000)⟩, ⟨areaIndex (1,3,5),true,(782469/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 54,[51, 430, 105, 111, 439, 65, 110],⟨areaIndex (1,3,7),true,(290513/1000000)⟩⟩, .regular ⟨.polynomial 68,[0, 61, 97, 112, 443, 431, 363],⟨areaIndex (1,7,8),true,(14391/62500)⟩⟩,
   .regular ⟨.polynomial 55,[1, 24, 58, 113, 12, 432, 364],⟨areaIndex (1,7,9),true,(377157/1000000)⟩⟩, .regular ⟨.polynomial 131,[32, 15, 419, 66, 422, 23, 65],⟨areaIndex (3,4,9),true,(4703/15625)⟩⟩,
   .regular ⟨.polynomial 132,[103, 16, 5, 24, 420, 434, 66],⟨areaIndex (4,5,9),true,(6224/15625)⟩⟩, .regular ⟨.polynomial 133,[430, 82, 458, 438, 51, 36, 90],⟨areaIndex (0,3,4),true,(33371/250000)⟩⟩,
   .regular ⟨.polynomial 134,[111, 40, 445, 439, 5, 37, 68],⟨areaIndex (1,3,4),true,(197277/500000)⟩⟩, .regular ⟨.polynomial 135,[7, 3, 4, 1, 454, 0, 419],⟨areaIndex (3,4,7),true,(41989/200000)⟩⟩,
   .regular ⟨.polynomial 136,[8, 3, 5, 461, 455, 10, 420],⟨areaIndex (4,5,7),true,(234291/1000000)⟩⟩, .regular ⟨.polynomial 137,[451, 32, 45, 448, 30, 1, 424],⟨areaIndex (4,7,8),true,(34069/200000)⟩⟩,
   .regular ⟨.polynomial 56,[60, 1, 75, 449, 121, 2, 88],⟨areaIndex (1,3,5),true,(878779/1000000)⟩⟩, .regular ⟨.polynomial 138,[122, 1, 71, 450, 45, 2, 89],⟨areaIndex (1,5,8),true,(636481/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(636481/1000000)⟩, ⟨areaIndex (1,3,5),true,(878779/1000000)⟩, ⟨areaIndex (4,7,8),true,(34069/200000)⟩,
   ⟨areaIndex (4,5,7),true,(234291/1000000)⟩, ⟨areaIndex (3,4,7),true,(41989/200000)⟩, ⟨areaIndex (1,3,4),true,(197277/500000)⟩,
   ⟨areaIndex (0,3,4),true,(33371/250000)⟩, ⟨areaIndex (4,5,9),true,(6224/15625)⟩, ⟨areaIndex (3,4,9),true,(4703/15625)⟩,
   ⟨areaIndex (1,7,9),true,(377157/1000000)⟩, ⟨areaIndex (1,7,8),true,(14391/62500)⟩, ⟨areaIndex (1,3,7),true,(290513/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 139,[424, 94, 12, 13, 459, 0, 9],⟨areaIndex (0,5,8),false,(140279/1000000)⟩⟩, .regular ⟨.polynomial 139,[13, 14, 10, 58, 460, 1, 425],⟨areaIndex (5,7,8),true,(106811/500000)⟩⟩,
   .regular ⟨.polynomial 140,[429, 96, 60, 12, 479, 110, 3],⟨areaIndex (0,7,8),false,(82981/500000)⟩⟩, .regular ⟨.polynomial 141,[2, 0, 1],⟨areaIndex (0,5,7),false,(92619/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(92619/1000000)⟩, ⟨areaIndex (0,7,8),false,(82981/500000)⟩, ⟨areaIndex (5,7,8),true,(106811/500000)⟩,
   ⟨areaIndex (0,5,8),false,(140279/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 467) (u := 0)
    (index := areaIndex (0,5,7)) (low := (93/1000))
    (high := (92619/1000000)) hb35
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmpmStage0
