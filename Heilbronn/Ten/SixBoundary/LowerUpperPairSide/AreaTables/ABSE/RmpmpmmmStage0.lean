module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmmmStage0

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
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(81652689/100000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(793686848899/1000000000000)⟩,
   ⟨areaIndex (2,3,9),false,(205102371219/500000000000)⟩, ⟨areaIndex (2,3,5),false,(955659367/1000000000)⟩, ⟨areaIndex (2,3,4),false,(210503747/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(945781356863/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(342884450703/500000000000)⟩, ⟨areaIndex (1,3,5),false,(988347379/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(874703/1000000)⟩, ⟨areaIndex (1,2,9),false,(428908873599/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(756081/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(685765467/1000000000)⟩, ⟨areaIndex (0,5,7),false,(239048111477/500000000000)⟩, ⟨areaIndex (0,3,9),false,(392001/500000)⟩,
   ⟨areaIndex (0,2,9),false,(672770937999/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(634198151037/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(4453091509/5000000000)⟩,
   ⟨areaIndex (0,1,9),false,(743637493563/1000000000000)⟩, ⟨areaIndex (0,1,8),false,(666261575969/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(149345041741/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (0,1,2),false,(5813506809/10000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(61921439553/100000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(553921209/5000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(125297/1000000)⟩, ⟨areaIndex (0,1,3),true,(151555363289/500000000000)⟩,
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (342884450703/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (874703/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (756081/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (239048111477/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (149345041741/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[0, 1]), ((1),[0, 2])] (5813506809/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (61921439553/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (125297/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation2 : Relation := .fan (1,2,3) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 8 2 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 3 4 5 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 0 3 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 0 2 3 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 0 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 8 9 0 2 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 8 9 1 2 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 8 9 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,2,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,2,3,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,5) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,5,8) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,5,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,7,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 7 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 5 1 3 7 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 9 0 1 3 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,5,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((1),[(0,5,8),(0,5,7)]), ((1023/1000),[(0,5,8)]), ((1023/1000),[(5,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation50 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 8 2 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,1,7,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 5 0 1 7 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (2,3,5,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,5,8) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (3,4,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (2,3,4) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (2,3,5) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 5 0 3 7 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,3,8,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,5,7,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 63, 41],⟨areaIndex (0,3,7),false,(518619/1000000)⟩⟩, .regular ⟨.polynomial 1,[18, 63, 41],⟨areaIndex (0,3,8),false,(518619/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 48, 42],⟨areaIndex (1,2,8),false,(249883/500000)⟩⟩, .regular ⟨.polynomial 3,[75, 45, 67, 54, 20],⟨areaIndex (1,2,5),true,(50801/500000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 40, 68, 45, 8],⟨areaIndex (0,2,7),true,(94687/1000000)⟩⟩, .regular ⟨.polynomial 5,[76, 45, 71, 51, 17],⟨areaIndex (0,3,8),true,(135223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 46, 52, 48, 18],⟨areaIndex (3,5,8),true,(178091/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 35, 41, 38, 11],⟨areaIndex (4,5,9),true,(108603/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 34, 60, 49, 7],⟨areaIndex (2,7,9),true,(100969/1000000)⟩⟩, .regular ⟨.polynomial 9,[76, 49, 71, 55, 7],⟨areaIndex (1,2,8),true,(100061/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 64, 41, 72, 48, 4, 14],⟨areaIndex (0,4,8),true,(93779/1000000)⟩⟩, .regular ⟨.polynomial 11,[35, 50, 34, 53, 3, 51, 16],⟨areaIndex (5,8,9),true,(49459/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(49459/500000)⟩, ⟨areaIndex (0,4,8),true,(93779/1000000)⟩, ⟨areaIndex (1,2,8),true,(100061/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(100969/1000000)⟩, ⟨areaIndex (4,5,9),true,(108603/1000000)⟩, ⟨areaIndex (3,5,8),true,(178091/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(135223/1000000)⟩, ⟨areaIndex (0,2,7),true,(94687/1000000)⟩, ⟨areaIndex (1,2,5),true,(50801/500000)⟩,
   ⟨areaIndex (1,2,8),false,(249883/500000)⟩, ⟨areaIndex (0,3,8),false,(518619/1000000)⟩, ⟨areaIndex (0,3,7),false,(518619/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[38, 76, 64, 54, 70, 48, 14],⟨areaIndex (0,3,7),true,(73351/500000)⟩⟩, .regular ⟨.polynomial 13,[79, 36, 52, 2, 74, 43, 27],⟨areaIndex (2,4,8),true,(126543/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 66, 73, 5, 78, 40, 31],⟨areaIndex (5,7,9),true,(22429/200000)⟩⟩, .regular ⟨.polynomial 15,[81, 38, 75, 47, 80, 40, 20],⟨areaIndex (0,8,9),true,(119703/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[67, 4, 64, 48, 12, 41, 20],⟨areaIndex (1,8,9),true,(6189/62500)⟩⟩, .regular ⟨.polynomial 17,[48, 49, 55, 42, 59, 40, 22],⟨areaIndex (5,8,9),true,(58869/500000)⟩⟩,
   .regular ⟨.polynomial 18,[86, 5, 65],⟨areaIndex (0,1,3),true,(166351/500000)⟩⟩, .regular ⟨.polynomial 19,[14, 75, 56],⟨areaIndex (0,2,4),true,(280687/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 73, 53],⟨areaIndex (0,2,8),true,(280687/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 73, 12],⟨areaIndex (0,2,9),true,(18041/62500)⟩⟩,
   .regular ⟨.polynomial 22,[12, 68, 62],⟨areaIndex (1,2,3),true,(286061/1000000)⟩⟩, .regular ⟨.polynomial 23,[69, 6, 48],⟨areaIndex (1,3,9),true,(8907/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(8907/31250)⟩, ⟨areaIndex (1,2,3),true,(286061/1000000)⟩, ⟨areaIndex (0,2,9),true,(18041/62500)⟩,
   ⟨areaIndex (0,2,8),true,(280687/1000000)⟩, ⟨areaIndex (0,2,4),true,(280687/1000000)⟩, ⟨areaIndex (0,1,3),true,(166351/500000)⟩,
   ⟨areaIndex (5,8,9),true,(58869/500000)⟩, ⟨areaIndex (1,8,9),true,(6189/62500)⟩, ⟨areaIndex (0,8,9),true,(119703/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(22429/200000)⟩, ⟨areaIndex (2,4,8),true,(126543/1000000)⟩, ⟨areaIndex (0,3,7),true,(73351/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[64, 10, 54],⟨areaIndex (2,3,4),true,(312543/1000000)⟩⟩, .regular ⟨.polynomial 25,[18, 50, 7],⟨areaIndex (3,5,9),true,(388829/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(286061/1000000)⟩⟩, .regular ⟨.polynomial 27,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(687457/1000000)⟩⟩, .regular ⟨.polynomial 28,[67],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[49, 74, 83, 98, 8, 79, 62],⟨areaIndex (2,7,9),true,(12031/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[48, 71, 25, 10, 88, 69, 62],⟨areaIndex (4,5,8),true,(3031/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[48, 65, 85, 27, 89, 70, 0],⟨areaIndex (4,5,7),true,(124491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[48, 2, 85, 28, 93, 8, 62],⟨areaIndex (3,4,7),true,(162349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[49, 3, 86, 29, 93, 76, 8],⟨areaIndex (3,5,7),true,(108857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[50, 4, 87, 30, 89, 70, 17],⟨areaIndex (5,7,8),true,(122193/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(122193/1000000)⟩, ⟨areaIndex (3,5,7),true,(108857/500000)⟩, ⟨areaIndex (3,4,7),true,(162349/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(124491/1000000)⟩, ⟨areaIndex (4,5,8),true,(3031/25000)⟩, ⟨areaIndex (2,7,9),true,(12031/100000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(687457/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(286061/1000000)⟩, ⟨areaIndex (3,5,9),true,(388829/1000000)⟩, ⟨areaIndex (2,3,4),true,(312543/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[50, 61, 20, 30, 108, 13, 85],⟨areaIndex (1,2,8),true,(30619/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[49, 77, 83, 0, 18, 103],⟨areaIndex (0,3,8),true,(34809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,4, true⟩,[50, 78, 84, 1, 108, 18, 98],⟨areaIndex (0,4,8),true,(135793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[51, 79, 85, 2, 12, 11],⟨areaIndex (2,5,8),false,(622201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[12, 5, 76, 81, 106, 104],⟨areaIndex (0,2,7),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[13, 6, 77, 82, 13],⟨areaIndex (2,3,7),false,(298143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 69, 75, 82, 80, 73, 9],⟨areaIndex (4,5,8),true,(126921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[14, 10, 79, 80, 75, 66, 25],⟨areaIndex (7,8,9),true,(48173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 8, 77, 80, 116, 113, 111],⟨areaIndex (0,1,7),true,(120801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,2, false⟩,[46, 68, 70, 75, 22, 95, 94],⟨areaIndex (1,2,8),true,(35949/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[47, 69, 71, 76, 87, 83, 15],⟨areaIndex (2,7,8),true,(7599/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[48, 70, 72, 77, 12, 14, 32],⟨areaIndex (5,7,8),true,(63973/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(63973/500000)⟩, ⟨areaIndex (2,7,8),true,(7599/62500)⟩, ⟨areaIndex (1,2,8),true,(35949/250000)⟩,
   ⟨areaIndex (0,1,7),true,(120801/1000000)⟩, ⟨areaIndex (7,8,9),true,(48173/500000)⟩, ⟨areaIndex (4,5,8),true,(126921/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(298143/500000)⟩, ⟨areaIndex (0,2,7),true,(99767/1000000)⟩, ⟨areaIndex (2,5,8),false,(622201/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(135793/1000000)⟩, ⟨areaIndex (0,3,8),true,(34809/250000)⟩, ⟨areaIndex (1,2,8),true,(30619/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[48, 30, 73, 41, 35, 103, 100],⟨areaIndex (0,7,8),true,(100743/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 76],⟨areaIndex (0,2,3),true,(700593/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[77, 2],⟨areaIndex (2,3,5),true,(181949/250000)⟩⟩, .regular ⟨.polynomial 30,[23, 78],⟨areaIndex (5,7,8),false,(6143/20000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 3, 96],⟨areaIndex (0,1,8),true,(19659/62500)⟩⟩, .regular ⟨.polynomial 32,[12, 109, 90],⟨areaIndex (0,2,4),true,(285767/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 106, 23],⟨areaIndex (0,2,9),true,(313077/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 39, 80],⟨areaIndex (0,3,9),true,(351939/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 102, 96],⟨areaIndex (1,2,3),true,(82449/250000)⟩⟩, .regular ⟨.polynomial 35,[104, 102, 23],⟨areaIndex (1,3,4),true,(348349/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[98, 11, 85],⟨areaIndex (2,3,7),true,(4806/15625)⟩⟩, .regular ⟨.polynomial 37,[96, 95, 26],⟨areaIndex (2,4,5),true,(310491/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(310491/1000000)⟩, ⟨areaIndex (2,3,7),true,(4806/15625)⟩, ⟨areaIndex (1,3,4),true,(348349/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(82449/250000)⟩, ⟨areaIndex (0,3,9),true,(351939/1000000)⟩, ⟨areaIndex (0,2,9),true,(313077/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(285767/1000000)⟩, ⟨areaIndex (0,1,8),true,(19659/62500)⟩, ⟨areaIndex (5,7,8),false,(6143/20000)⟩,
   ⟨areaIndex (2,3,5),true,(181949/250000)⟩, ⟨areaIndex (0,2,3),true,(700593/1000000)⟩, ⟨areaIndex (0,7,8),true,(100743/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[96, 13, 12],⟨areaIndex (2,5,8),true,(34253/100000)⟩⟩, .regular ⟨.polynomial 39,[97, 30, 46],⟨areaIndex (2,5,9),true,(65091/200000)⟩⟩,
   .regular ⟨.polynomial 40,[89, 87, 18],⟨areaIndex (3,7,9),true,(141173/500000)⟩⟩, .regular ⟨.polynomial 41,[13, 115, 22, 7, 78],⟨areaIndex (0,3,7),true,(29807/200000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 100, 128, 5, 36],⟨areaIndex (0,2,7),true,(51687/500000)⟩⟩, .regular ⟨.polynomial 42,[8, 4, 38, 105, 37],⟨areaIndex (1,2,8),true,(153879/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[114, 106, 112, 15, 78],⟨areaIndex (3,5,8),true,(91337/500000)⟩⟩, .regular ⟨.polynomial 43,[136, 16, 126, 40, 75],⟨areaIndex (0,2,5),true,(477/5000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 99, 125, 17, 39],⟨areaIndex (0,3,5),true,(55681/500000)⟩⟩, .regular ⟨.polynomial 7,[9, 43, 7, 100, 41],⟨areaIndex (4,5,9),true,(166477/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[45, 125, 101, 5, 10, 6, 42],⟨areaIndex (0,4,7),true,(18733/200000)⟩⟩, .regular ⟨.polynomial 11,[28, 110, 94, 20, 1, 111, 41],⟨areaIndex (5,8,9),true,(131721/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(131721/1000000)⟩, ⟨areaIndex (0,4,7),true,(18733/200000)⟩, ⟨areaIndex (4,5,9),true,(166477/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(55681/500000)⟩, ⟨areaIndex (0,2,5),true,(477/5000)⟩, ⟨areaIndex (3,5,8),true,(91337/500000)⟩,
   ⟨areaIndex (1,2,8),true,(153879/1000000)⟩, ⟨areaIndex (0,2,7),true,(51687/500000)⟩, ⟨areaIndex (0,3,7),true,(29807/200000)⟩,
   ⟨areaIndex (3,7,9),true,(141173/500000)⟩, ⟨areaIndex (2,5,9),true,(65091/200000)⟩, ⟨areaIndex (2,5,8),true,(34253/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[9, 4, 124, 21, 16, 108, 74],⟨areaIndex (0,3,7),true,(32091/200000)⟩⟩, .regular ⟨.polynomial 46,[120, 11, 10, 46, 49, 109, 45],⟨areaIndex (1,7,9),true,(30329/200000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 97, 113, 35, 19, 104, 88],⟨areaIndex (2,4,8),true,(136351/1000000)⟩⟩, .regular ⟨.polynomial 47,[123, 127, 6, 1, 144, 12, 96],⟨areaIndex (5,7,9),true,(122177/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[26, 99, 136, 108, 22, 101, 46],⟨areaIndex (0,8,9),true,(141517/1000000)⟩⟩, .regular ⟨.polynomial 16,[20, 5, 125, 109, 50, 102, 49],⟨areaIndex (1,8,9),true,(70359/500000)⟩⟩,
   .regular ⟨.polynomial 17,[109, 110, 18, 103, 27, 101, 48],⟨areaIndex (5,8,9),true,(145921/1000000)⟩⟩, .regular ⟨.polynomial 18,[34, 6, 126],⟨areaIndex (0,1,3),true,(23391/62500)⟩⟩,
   .regular ⟨.polynomial 21,[15, 132, 49],⟨areaIndex (0,2,9),true,(79171/250000)⟩⟩, .regular ⟨.polynomial 22,[15, 127, 121],⟨areaIndex (1,2,3),true,(339879/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[128, 4, 107],⟨areaIndex (1,3,9),true,(163359/500000)⟩⟩, .regular ⟨.polynomial 24,[123, 8, 113],⟨areaIndex (2,3,4),true,(322351/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(322351/1000000)⟩, ⟨areaIndex (1,3,9),true,(163359/500000)⟩, ⟨areaIndex (1,2,3),true,(339879/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(79171/250000)⟩, ⟨areaIndex (0,1,3),true,(23391/62500)⟩, ⟨areaIndex (5,8,9),true,(145921/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(70359/500000)⟩, ⟨areaIndex (0,8,9),true,(141517/1000000)⟩, ⟨areaIndex (5,7,9),true,(122177/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(136351/1000000)⟩, ⟨areaIndex (1,7,9),true,(30329/200000)⟩, ⟨areaIndex (0,3,7),true,(32091/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[120, 53, 8],⟨areaIndex (2,5,9),true,(335487/1000000)⟩⟩, .regular ⟨.polynomial 25,[18, 110, 6],⟨areaIndex (3,5,9),true,(84319/200000)⟩⟩,
   .support 49 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [34, 99] ⟨areaIndex (0,5,8),false,(576643/1000000)⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (1,2,5),true,(339879/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(677649/1000000)⟩⟩, .regular ⟨.polynomial 28,[29],⟨areaIndex (2,3,4),false,(689509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[109, 134, 41, 45, 110, 3],⟨areaIndex (0,5,7),false,(3633/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[110, 135, 42, 46, 10, 140, 123],⟨areaIndex (2,7,9),true,(62111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[110, 18, 144, 47, 152, 34, 121],⟨areaIndex (3,4,7),true,(8391/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[108, 1, 145, 28, 24, 42, 7],⟨areaIndex (3,5,7),true,(122121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[109, 2, 146, 29, 151, 34, 24],⟨areaIndex (4,5,7),true,(67177/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[110, 3, 147, 30, 149, 34, 16],⟨areaIndex (5,7,8),true,(217/1600)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(217/1600)⟩, ⟨areaIndex (4,5,7),true,(67177/500000)⟩, ⟨areaIndex (3,5,7),true,(122121/500000)⟩,
   ⟨areaIndex (3,4,7),true,(8391/50000)⟩, ⟨areaIndex (2,7,9),true,(62111/500000)⟩, ⟨areaIndex (0,5,7),false,(3633/8000)⟩,
   ⟨areaIndex (2,3,4),false,(689509/1000000)⟩, ⟨areaIndex (2,4,5),false,(677649/1000000)⟩, ⟨areaIndex (1,2,5),true,(339879/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(576643/1000000)⟩, ⟨areaIndex (3,5,9),true,(84319/200000)⟩, ⟨areaIndex (2,5,9),true,(335487/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[108, 136, 142, 30, 16, 46],⟨areaIndex (0,3,8),true,(29153/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[109, 137, 143, 31, 9, 69],⟨areaIndex (2,5,8),false,(307451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[107, 5, 143, 145, 167, 29, 155],⟨areaIndex (0,5,7),true,(11869/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[71, 5, 135, 40, 49, 31],⟨areaIndex (0,2,7),true,(26047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[72, 6, 136, 41, 117, 31],⟨areaIndex (0,3,7),false,(91901/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[73, 7, 137, 42, 73],⟨areaIndex (2,3,7),false,(284879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 129, 55, 142, 42, 133, 7],⟨areaIndex (4,5,8),true,(541/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[14, 8, 139, 140, 135, 126, 24],⟨areaIndex (7,8,9),true,(50131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 8, 57, 140, 176, 173, 51],⟨areaIndex (0,1,7),true,(126507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[106, 128, 130, 135, 54, 45, 20],⟨areaIndex (2,5,8),true,(369761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[107, 129, 131, 136, 47, 143, 14],⟨areaIndex (2,7,8),true,(125939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[108, 130, 132, 137, 13, 12, 31],⟨areaIndex (5,7,8),true,(70083/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(70083/500000)⟩, ⟨areaIndex (2,7,8),true,(125939/1000000)⟩, ⟨areaIndex (2,5,8),true,(369761/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(126507/1000000)⟩, ⟨areaIndex (7,8,9),true,(50131/500000)⟩, ⟨areaIndex (4,5,8),true,(541/4000)⟩,
   ⟨areaIndex (2,3,7),false,(284879/500000)⟩, ⟨areaIndex (0,3,7),false,(91901/200000)⟩, ⟨areaIndex (0,2,7),true,(26047/250000)⟩,
   ⟨areaIndex (0,5,7),true,(11869/125000)⟩, ⟨areaIndex (2,5,8),false,(307451/500000)⟩, ⟨areaIndex (0,3,8),true,(29153/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[108, 29, 133, 41, 35, 9, 160],⟨areaIndex (0,7,8),true,(105277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[109, 30, 134, 42, 27, 21, 158],⟨areaIndex (1,2,8),true,(82619/500000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 137],⟨areaIndex (0,2,3),true,(705127/1000000)⟩⟩, .regular ⟨.polynomial 30,[138, 3],⟨areaIndex (2,3,5),true,(46251/62500)⟩⟩,
   .regular ⟨.polynomial 32,[12, 41, 149],⟨areaIndex (0,2,4),true,(290853/1000000)⟩⟩, .regular ⟨.polynomial 34,[16, 36, 138],⟨areaIndex (0,3,9),true,(190141/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 160, 154],⟨areaIndex (1,2,3),true,(175619/500000)⟩⟩, .regular ⟨.polynomial 35,[162, 160, 22],⟨areaIndex (1,3,4),true,(17691/50000)⟩⟩,
   .regular ⟨.polynomial 36,[156, 9, 143],⟨areaIndex (2,3,7),true,(311939/1000000)⟩⟩, .regular ⟨.polynomial 37,[154, 153, 22],⟨areaIndex (2,4,5),true,(160177/500000)⟩⟩,
   .regular ⟨.polynomial 39,[154, 26, 42],⟨areaIndex (2,5,9),true,(339399/1000000)⟩⟩, .regular ⟨.polynomial 40,[146, 144, 15],⟨areaIndex (3,7,9),true,(143131/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(143131/500000)⟩, ⟨areaIndex (2,5,9),true,(339399/1000000)⟩, ⟨areaIndex (2,4,5),true,(160177/500000)⟩,
   ⟨areaIndex (2,3,7),true,(311939/1000000)⟩, ⟨areaIndex (1,3,4),true,(17691/50000)⟩, ⟨areaIndex (1,2,3),true,(175619/500000)⟩,
   ⟨areaIndex (0,3,9),true,(190141/500000)⟩, ⟨areaIndex (0,2,4),true,(290853/1000000)⟩, ⟨areaIndex (2,3,5),true,(46251/62500)⟩,
   ⟨areaIndex (0,2,3),true,(705127/1000000)⟩, ⟨areaIndex (1,2,8),true,(82619/500000)⟩, ⟨areaIndex (0,7,8),true,(105277/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 4,[9, 156, 52, 3, 92],⟨areaIndex (0,2,7),true,(105111/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 15, 33, 161, 93],⟨areaIndex (1,2,8),true,(4451/25000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 153, 53, 38, 94],⟨areaIndex (0,3,4),true,(111879/1000000)⟩⟩, .regular ⟨.polynomial 6,[171, 163, 169, 11, 135],⟨areaIndex (3,5,8),true,(184331/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[193, 12, 55, 36, 132],⟨areaIndex (0,2,5),true,(13491/125000)⟩⟩, .regular ⟨.polynomial 44,[0, 156, 182, 13, 36],⟨areaIndex (0,3,5),true,(116371/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 40, 7, 157, 98],⟨areaIndex (4,5,9),true,(45927/250000)⟩⟩, .regular ⟨.polynomial 8,[6, 7, 179, 10, 26],⟨areaIndex (2,7,9),true,(25723/200000)⟩⟩,
   .regular ⟨.polynomial 45,[44, 29, 159, 7, 10, 55, 100],⟨areaIndex (0,4,7),true,(25299/250000)⟩⟩, .regular ⟨.polynomial 12,[9, 4, 181, 17, 15, 165, 131],⟨areaIndex (0,3,7),true,(170197/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[177, 11, 10, 42, 47, 166, 102],⟨areaIndex (1,7,9),true,(175571/1000000)⟩⟩, .regular ⟨.polynomial 51,[19, 154, 12, 161, 170, 28, 131],⟨areaIndex (2,4,8),true,(69173/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(69173/500000)⟩, ⟨areaIndex (1,7,9),true,(175571/1000000)⟩, ⟨areaIndex (0,3,7),true,(170197/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(25299/250000)⟩, ⟨areaIndex (2,7,9),true,(25723/200000)⟩, ⟨areaIndex (4,5,9),true,(45927/250000)⟩,
   ⟨areaIndex (0,3,5),true,(116371/1000000)⟩, ⟨areaIndex (0,2,5),true,(13491/125000)⟩, ⟨areaIndex (3,5,8),true,(184331/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(111879/1000000)⟩, ⟨areaIndex (1,2,8),true,(4451/25000)⟩, ⟨areaIndex (0,2,7),true,(105111/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[20, 184, 6, 4, 7, 12, 149],⟨areaIndex (5,7,9),true,(128769/1000000)⟩⟩, .regular ⟨.polynomial 15,[22, 156, 10, 165, 20, 158, 43],⟨areaIndex (0,8,9),true,(74713/500000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 55, 182, 166, 46, 159, 106],⟨areaIndex (1,8,9),true,(154849/1000000)⟩⟩, .regular ⟨.polynomial 17,[166, 167, 17, 160, 23, 158, 45],⟨areaIndex (5,8,9),true,(38891/250000)⟩⟩,
   .regular ⟨.polynomial 18,[31, 6, 183],⟨areaIndex (0,1,3),true,(48713/125000)⟩⟩, .regular ⟨.polynomial 52,[32, 189, 6],⟨areaIndex (0,1,9),true,(197539/500000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 184, 178],⟨areaIndex (1,2,3),true,(9101/25000)⟩⟩, .regular ⟨.polynomial 23,[185, 4, 164],⟨areaIndex (1,3,9),true,(340849/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[180, 8, 170],⟨areaIndex (2,3,4),true,(162173/500000)⟩⟩, .regular ⟨.polynomial 48,[177, 13, 8],⟨areaIndex (2,5,9),true,(21899/62500)⟩⟩,
   .regular ⟨.polynomial 25,[18, 167, 6],⟨areaIndex (3,5,9),true,(86579/200000)⟩⟩, .support 49 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [91, 52] ⟨areaIndex (0,5,8),false,(69043/125000)⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(69043/125000)⟩, ⟨areaIndex (3,5,9),true,(86579/200000)⟩, ⟨areaIndex (2,5,9),true,(21899/62500)⟩,
   ⟨areaIndex (2,3,4),true,(162173/500000)⟩, ⟨areaIndex (1,3,9),true,(340849/1000000)⟩, ⟨areaIndex (1,2,3),true,(9101/25000)⟩,
   ⟨areaIndex (0,1,9),true,(197539/500000)⟩, ⟨areaIndex (0,1,3),true,(48713/125000)⟩, ⟨areaIndex (5,8,9),true,(38891/250000)⟩,
   ⟨areaIndex (1,8,9),true,(154849/1000000)⟩, ⟨areaIndex (0,8,9),true,(74713/500000)⟩, ⟨areaIndex (5,7,9),true,(128769/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[5],⟨areaIndex (1,2,5),true,(9101/25000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(337827/500000)⟩⟩,
   .regular ⟨.polynomial 28,[28],⟨areaIndex (2,3,4),false,(339823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[166, 191, 38, 42, 167, 3],⟨areaIndex (0,5,7),false,(87033/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[166, 17, 200, 43, 25, 32, 177],⟨areaIndex (3,4,7),true,(85283/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[164, 21, 201, 28, 23, 37, 6],⟨areaIndex (3,5,7),true,(3938/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[165, 22, 202, 29, 207, 32, 23],⟨areaIndex (4,5,7),true,(138599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[163, 191, 197, 29, 14, 40],⟨areaIndex (0,3,8),true,(5939/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[164, 192, 198, 30, 7, 124],⟨areaIndex (2,5,8),false,(305813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[162, 4, 198, 200, 222, 27, 210],⟨areaIndex (0,5,7),true,(23871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[126, 4, 190, 37, 43, 29],⟨areaIndex (0,2,7),true,(109419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[127, 5, 191, 38, 172, 29],⟨areaIndex (0,3,7),false,(452971/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(452971/1000000)⟩, ⟨areaIndex (0,2,7),true,(109419/1000000)⟩, ⟨areaIndex (0,5,7),true,(23871/250000)⟩,
   ⟨areaIndex (2,5,8),false,(305813/500000)⟩, ⟨areaIndex (0,3,8),true,(5939/40000)⟩, ⟨areaIndex (4,5,7),true,(138599/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(3938/15625)⟩, ⟨areaIndex (3,4,7),true,(85283/500000)⟩, ⟨areaIndex (0,5,7),false,(87033/200000)⟩,
   ⟨areaIndex (2,3,4),false,(339823/500000)⟩, ⟨areaIndex (2,4,5),false,(337827/500000)⟩, ⟨areaIndex (1,2,5),true,(9101/25000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[128, 6, 192, 39, 128],⟨areaIndex (2,3,7),false,(35123/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[129, 7, 193, 40, 196, 15],⟨areaIndex (2,7,9),true,(130041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[130, 34, 52, 198, 19, 13],⟨areaIndex (1,2,8),true,(185737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 186, 52, 199, 41, 190, 8],⟨areaIndex (4,5,8),true,(13817/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[14, 9, 196, 197, 192, 183, 24],⟨areaIndex (7,8,9),true,(101611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[163, 28, 3, 197, 233, 230, 23],⟨areaIndex (0,1,7),true,(25679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[163, 185, 187, 192, 50, 44, 20],⟨areaIndex (2,5,8),true,(76123/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[164, 186, 188, 193, 46, 200, 5],⟨areaIndex (2,7,8),true,(63651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[165, 187, 189, 194, 14, 13, 31],⟨areaIndex (5,7,8),true,(36651/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[165, 29, 190, 41, 35, 11, 217],⟨areaIndex (0,7,8),true,(10799/100000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 193],⟨areaIndex (0,2,3),true,(2212/3125)⟩⟩, .regular ⟨.polynomial 30,[194, 2],⟨areaIndex (2,3,5),true,(373227/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(373227/500000)⟩, ⟨areaIndex (0,2,3),true,(2212/3125)⟩, ⟨areaIndex (0,7,8),true,(10799/100000)⟩,
   ⟨areaIndex (5,7,8),true,(36651/250000)⟩, ⟨areaIndex (2,7,8),true,(63651/500000)⟩, ⟨areaIndex (2,5,8),true,(76123/200000)⟩,
   ⟨areaIndex (0,1,7),true,(25679/200000)⟩, ⟨areaIndex (7,8,9),true,(101611/1000000)⟩, ⟨areaIndex (4,5,8),true,(13817/100000)⟩,
   ⟨areaIndex (1,2,8),true,(185737/1000000)⟩, ⟨areaIndex (2,7,9),true,(130041/1000000)⟩, ⟨areaIndex (2,3,7),false,(35123/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 31,[6, 2, 212],⟨areaIndex (0,1,8),true,(65877/200000)⟩⟩, .regular ⟨.polynomial 32,[14, 40, 206],⟨areaIndex (0,2,4),true,(60723/200000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 36, 195],⟨areaIndex (0,3,9),true,(390901/1000000)⟩⟩, .regular ⟨.polynomial 2,[12, 217, 211],⟨areaIndex (1,2,3),true,(371737/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[219, 217, 23],⟨areaIndex (1,3,4),true,(178283/500000)⟩⟩, .regular ⟨.polynomial 36,[213, 9, 200],⟨areaIndex (2,3,7),true,(156651/500000)⟩⟩,
   .regular ⟨.polynomial 37,[211, 210, 23],⟨areaIndex (2,4,5),true,(324599/1000000)⟩⟩, .regular ⟨.polynomial 39,[211, 17, 42],⟨areaIndex (2,5,9),true,(35181/100000)⟩⟩,
   .regular ⟨.polynomial 40,[203, 201, 15],⟨areaIndex (3,7,9),true,(287611/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 213, 52, 3, 149],⟨areaIndex (0,2,7),true,(5493/50000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 15, 33, 218, 150],⟨areaIndex (1,2,8),true,(193323/1000000)⟩⟩, .regular ⟨.polynomial 50,[12, 210, 53, 38, 151],⟨areaIndex (0,3,4),true,(114193/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(114193/1000000)⟩, ⟨areaIndex (1,2,8),true,(193323/1000000)⟩, ⟨areaIndex (0,2,7),true,(5493/50000)⟩,
   ⟨areaIndex (3,7,9),true,(287611/1000000)⟩, ⟨areaIndex (2,5,9),true,(35181/100000)⟩, ⟨areaIndex (2,4,5),true,(324599/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(156651/500000)⟩, ⟨areaIndex (1,3,4),true,(178283/500000)⟩, ⟨areaIndex (1,2,3),true,(371737/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(390901/1000000)⟩, ⟨areaIndex (0,2,4),true,(60723/200000)⟩, ⟨areaIndex (0,1,8),true,(65877/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 6,[228, 220, 226, 12, 192],⟨areaIndex (3,5,8),true,(46301/250000)⟩⟩, .regular ⟨.polynomial 43,[250, 13, 55, 36, 189],⟨areaIndex (0,2,5),true,(113101/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 213, 239, 14, 36],⟨areaIndex (0,3,5),true,(14789/125000)⟩⟩, .regular ⟨.polynomial 7,[8, 40, 7, 214, 155],⟨areaIndex (4,5,9),true,(95499/500000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 7, 236, 10, 28],⟨areaIndex (2,7,9),true,(134079/1000000)⟩⟩, .regular ⟨.polynomial 45,[44, 31, 216, 7, 10, 55, 157],⟨areaIndex (0,4,7),true,(1329/12500)⟩⟩,
   .regular ⟨.polynomial 53,[230, 4, 20, 41, 17, 222, 33],⟨areaIndex (0,1,7),true,(131557/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 5, 239, 19, 16, 223, 189],⟨areaIndex (0,3,7),true,(174253/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[235, 12, 11, 43, 48, 224, 160],⟨areaIndex (1,7,9),true,(186459/1000000)⟩⟩, .regular ⟨.polynomial 51,[21, 212, 13, 219, 228, 29, 189],⟨areaIndex (2,4,8),true,(70413/500000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 242, 7, 5, 8, 13, 207],⟨areaIndex (5,7,9),true,(132281/1000000)⟩⟩, .regular ⟨.polynomial 15,[24, 214, 11, 223, 21, 216, 44],⟨areaIndex (0,8,9),true,(154029/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(154029/1000000)⟩, ⟨areaIndex (5,7,9),true,(132281/1000000)⟩, ⟨areaIndex (2,4,8),true,(70413/500000)⟩,
   ⟨areaIndex (1,7,9),true,(186459/1000000)⟩, ⟨areaIndex (0,3,7),true,(174253/1000000)⟩, ⟨areaIndex (0,1,7),true,(131557/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(1329/12500)⟩, ⟨areaIndex (2,7,9),true,(134079/1000000)⟩, ⟨areaIndex (4,5,9),true,(95499/500000)⟩,
   ⟨areaIndex (0,3,5),true,(14789/125000)⟩, ⟨areaIndex (0,2,5),true,(113101/1000000)⟩, ⟨areaIndex (3,5,8),true,(46301/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[20, 56, 240, 224, 47, 217, 164],⟨areaIndex (1,8,9),true,(164577/1000000)⟩⟩, .regular ⟨.polynomial 17,[224, 225, 18, 218, 25, 216, 46],⟨areaIndex (5,8,9),true,(39821/250000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 6, 241],⟨areaIndex (0,1,3),true,(39881/100000)⟩⟩, .regular ⟨.polynomial 22,[16, 241, 235],⟨areaIndex (1,2,3),true,(379323/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[242, 3, 221],⟨areaIndex (1,3,9),true,(350577/1000000)⟩⟩, .regular ⟨.polynomial 24,[237, 7, 227],⟨areaIndex (2,3,4),true,(163413/500000)⟩⟩,
   .regular ⟨.polynomial 54,[170, 24, 234],⟨areaIndex (3,5,7),false,(250349/500000)⟩⟩, .regular ⟨.polynomial 48,[235, 14, 8],⟨areaIndex (2,5,9),true,(1123/3125)⟩⟩,
   .regular ⟨.polynomial 25,[19, 225, 6],⟨areaIndex (3,5,9),true,(27343/62500)⟩⟩, .support 49 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [149, 53] ⟨areaIndex (0,5,8),false,(534529/1000000)⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (1,2,5),true,(379323/1000000)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,5),false,(336587/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(336587/500000)⟩, ⟨areaIndex (1,2,5),true,(379323/1000000)⟩, ⟨areaIndex (0,5,8),false,(534529/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(27343/62500)⟩, ⟨areaIndex (2,5,9),true,(1123/3125)⟩, ⟨areaIndex (3,5,7),false,(250349/500000)⟩,
   ⟨areaIndex (2,3,4),true,(163413/500000)⟩, ⟨areaIndex (1,3,9),true,(350577/1000000)⟩, ⟨areaIndex (1,2,3),true,(379323/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(39881/100000)⟩, ⟨areaIndex (5,8,9),true,(39821/250000)⟩, ⟨areaIndex (1,8,9),true,(164577/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[29],⟨areaIndex (2,3,4),false,(675401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[224, 249, 39, 18, 225, 3],⟨areaIndex (0,5,7),false,(105423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[224, 17, 258, 19, 26, 33, 235],⟨areaIndex (3,4,7),true,(8683/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[222, 22, 259, 29, 24, 39, 6],⟨areaIndex (3,5,7),true,(128631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[223, 23, 260, 30, 265, 33, 24],⟨areaIndex (4,5,7),true,(141017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[221, 249, 255, 30, 14, 42],⟨areaIndex (0,3,8),true,(75039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[222, 250, 256, 31, 7, 182],⟨areaIndex (2,5,8),false,(609553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[220, 4, 256, 258, 280, 28, 268],⟨areaIndex (0,5,7),true,(95691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[184, 4, 248, 38, 45, 30],⟨areaIndex (0,2,7),true,(111647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[185, 5, 249, 39, 10, 261],⟨areaIndex (1,5,7),true,(171083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[186, 6, 250, 40, 186],⟨areaIndex (2,3,7),false,(278369/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[187, 34, 52, 255, 19, 12],⟨areaIndex (1,2,8),true,(198073/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(198073/1000000)⟩, ⟨areaIndex (2,3,7),false,(278369/500000)⟩, ⟨areaIndex (1,5,7),true,(171083/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(111647/1000000)⟩, ⟨areaIndex (0,5,7),true,(95691/1000000)⟩, ⟨areaIndex (2,5,8),false,(609553/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(75039/500000)⟩, ⟨areaIndex (4,5,7),true,(141017/1000000)⟩, ⟨areaIndex (3,5,7),true,(128631/500000)⟩,
   ⟨areaIndex (3,4,7),true,(8683/50000)⟩, ⟨areaIndex (0,5,7),false,(105423/250000)⟩, ⟨areaIndex (2,3,4),false,(675401/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 243, 52, 256, 34, 33, 4],⟨areaIndex (0,5,8),true,(103771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 244, 53, 257, 42, 248, 8],⟨areaIndex (4,5,8),true,(34927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[14, 9, 254, 255, 250, 241, 24],⟨areaIndex (7,8,9),true,(102157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[220, 242, 244, 249, 51, 44, 19],⟨areaIndex (2,5,8),true,(96447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[221, 243, 245, 250, 46, 257, 35],⟨areaIndex (2,7,8),true,(64013/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[222, 244, 246, 251, 13, 12, 30],⟨areaIndex (5,7,8),true,(150199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[222, 28, 247, 41, 34, 10, 274],⟨areaIndex (0,7,8),true,(27289/250000)⟩⟩, .regular ⟨.polynomial 29,[0, 250],⟨areaIndex (0,2,3),true,(354503/500000)⟩⟩,
   .regular ⟨.polynomial 30,[251, 2],⟨areaIndex (2,3,5),true,(750049/1000000)⟩⟩, .regular ⟨.polynomial 31,[38, 2, 269],⟨areaIndex (0,1,8),true,(333713/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 40, 263],⟨areaIndex (0,2,4),true,(310967/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 35, 252],⟨areaIndex (0,3,9),true,(397107/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(397107/1000000)⟩, ⟨areaIndex (0,2,4),true,(310967/1000000)⟩, ⟨areaIndex (0,1,8),true,(333713/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(750049/1000000)⟩, ⟨areaIndex (0,2,3),true,(354503/500000)⟩, ⟨areaIndex (0,7,8),true,(27289/250000)⟩,
   ⟨areaIndex (5,7,8),true,(150199/1000000)⟩, ⟨areaIndex (2,7,8),true,(64013/500000)⟩, ⟨areaIndex (2,5,8),true,(96447/250000)⟩,
   ⟨areaIndex (7,8,9),true,(102157/1000000)⟩, ⟨areaIndex (4,5,8),true,(34927/250000)⟩, ⟨areaIndex (0,5,8),true,(103771/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 2,[12, 274, 268],⟨areaIndex (1,2,3),true,(384073/1000000)⟩⟩, .regular ⟨.polynomial 35,[276, 274, 22],⟨areaIndex (1,3,4),true,(17983/50000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 274, 8],⟨areaIndex (1,5,8),true,(207141/500000)⟩⟩, .regular ⟨.polynomial 36,[271, 10, 258],⟨areaIndex (2,3,7),true,(157013/500000)⟩⟩,
   .regular ⟨.polynomial 37,[269, 268, 23],⟨areaIndex (2,4,5),true,(327017/1000000)⟩⟩, .regular ⟨.polynomial 40,[260, 258, 14],⟨areaIndex (3,7,9),true,(288157/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 270, 52, 2, 206],⟨areaIndex (0,2,7),true,(6991/62500)⟩⟩, .regular ⟨.polynomial 56,[6, 271, 32, 3, 207],⟨areaIndex (1,2,7),true,(21339/125000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 16, 33, 276, 208],⟨areaIndex (1,2,8),true,(202257/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 268, 54, 39, 209],⟨areaIndex (0,3,4),true,(11533/100000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 278, 284, 40, 250],⟨areaIndex (3,4,8),true,(93097/1000000)⟩⟩, .regular ⟨.polynomial 6,[287, 279, 285, 14, 251],⟨areaIndex (3,5,8),true,(46423/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(46423/250000)⟩, ⟨areaIndex (3,4,8),true,(93097/1000000)⟩, ⟨areaIndex (0,3,4),true,(11533/100000)⟩,
   ⟨areaIndex (1,2,8),true,(202257/1000000)⟩, ⟨areaIndex (1,2,7),true,(21339/125000)⟩, ⟨areaIndex (0,2,7),true,(6991/62500)⟩,
   ⟨areaIndex (3,7,9),true,(288157/1000000)⟩, ⟨areaIndex (2,4,5),true,(327017/1000000)⟩, ⟨areaIndex (2,3,7),true,(157013/500000)⟩,
   ⟨areaIndex (1,5,8),true,(207141/500000)⟩, ⟨areaIndex (1,3,4),true,(17983/50000)⟩, ⟨areaIndex (1,2,3),true,(384073/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 43,[309, 15, 57, 37, 248],⟨areaIndex (0,2,5),true,(7249/62500)⟩⟩, .regular ⟨.polynomial 44,[0, 272, 298, 16, 37],⟨areaIndex (0,3,5),true,(119643/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 41, 42, 273, 214],⟨areaIndex (4,5,9),true,(97291/500000)⟩⟩, .regular ⟨.polynomial 58,[11, 52, 279, 9, 44],⟨areaIndex (2,7,9),true,(68243/500000)⟩⟩,
   .regular ⟨.polynomial 45,[46, 32, 275, 9, 11, 56, 216],⟨areaIndex (0,4,7),true,(13597/125000)⟩⟩, .regular ⟨.polynomial 53,[289, 4, 22, 42, 19, 281, 34],⟨areaIndex (0,1,7),true,(68269/500000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 5, 298, 21, 18, 282, 248],⟨areaIndex (0,3,7),true,(88263/500000)⟩⟩, .regular ⟨.polynomial 46,[294, 47, 13, 44, 50, 283, 219],⟨areaIndex (1,7,9),true,(96653/500000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 271, 48, 9, 287, 30, 248],⟨areaIndex (2,4,8),true,(142313/1000000)⟩⟩, .regular ⟨.polynomial 14,[24, 301, 7, 5, 8, 15, 266],⟨areaIndex (5,7,9),true,(67091/500000)⟩⟩,
   .regular ⟨.polynomial 15,[26, 273, 12, 282, 23, 275, 45],⟨areaIndex (0,8,9),true,(78163/500000)⟩⟩, .regular ⟨.polynomial 16,[22, 57, 299, 283, 48, 276, 223],⟨areaIndex (1,8,9),true,(33967/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(33967/200000)⟩, ⟨areaIndex (0,8,9),true,(78163/500000)⟩, ⟨areaIndex (5,7,9),true,(67091/500000)⟩,
   ⟨areaIndex (2,4,8),true,(142313/1000000)⟩, ⟨areaIndex (1,7,9),true,(96653/500000)⟩, ⟨areaIndex (0,3,7),true,(88263/500000)⟩,
   ⟨areaIndex (0,1,7),true,(68269/500000)⟩, ⟨areaIndex (0,4,7),true,(13597/125000)⟩, ⟨areaIndex (2,7,9),true,(68243/500000)⟩,
   ⟨areaIndex (4,5,9),true,(97291/500000)⟩, ⟨areaIndex (0,3,5),true,(119643/1000000)⟩, ⟨areaIndex (0,2,5),true,(7249/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[283, 284, 19, 277, 27, 275, 47],⟨areaIndex (5,8,9),true,(161113/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 6, 300],⟨areaIndex (0,1,3),true,(25379/62500)⟩⟩,
   .regular ⟨.polynomial 22,[17, 300, 294],⟨areaIndex (1,2,3),true,(388257/1000000)⟩⟩, .regular ⟨.polynomial 23,[301, 3, 280],⟨areaIndex (1,3,9),true,(71167/200000)⟩⟩,
   .regular ⟨.polynomial 24,[296, 7, 17],⟨areaIndex (2,3,4),true,(32841/100000)⟩⟩, .regular ⟨.polynomial 54,[229, 25, 293],⟨areaIndex (3,5,7),false,(249987/500000)⟩⟩,
   .regular ⟨.polynomial 48,[294, 14, 8],⟨areaIndex (2,5,9),true,(90917/250000)⟩⟩, .regular ⟨.polynomial 59,[20, 284, 282],⟨areaIndex (3,4,9),true,(279097/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 285, 7],⟨areaIndex (3,5,9),true,(87961/200000)⟩⟩, .support 49 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [209, 55] ⟨areaIndex (0,5,8),false,(65319/125000)⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(388257/1000000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(67159/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(67159/100000)⟩, ⟨areaIndex (1,2,5),true,(388257/1000000)⟩, ⟨areaIndex (0,5,8),false,(65319/125000)⟩,
   ⟨areaIndex (3,5,9),true,(87961/200000)⟩, ⟨areaIndex (3,4,9),true,(279097/1000000)⟩, ⟨areaIndex (2,5,9),true,(90917/250000)⟩,
   ⟨areaIndex (3,5,7),false,(249987/500000)⟩, ⟨areaIndex (2,3,4),true,(32841/100000)⟩, ⟨areaIndex (1,3,9),true,(71167/200000)⟩,
   ⟨areaIndex (1,2,3),true,(388257/1000000)⟩, ⟨areaIndex (0,1,3),true,(25379/62500)⟩, ⟨areaIndex (5,8,9),true,(161113/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[31],⟨areaIndex (2,3,4),false,(672983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[284, 309, 42, 19, 285, 3],⟨areaIndex (0,5,7),false,(51617/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[284, 18, 318, 20, 28, 36, 6],⟨areaIndex (3,4,7),true,(35191/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[285, 19, 319, 21, 50, 36, 14],⟨areaIndex (5,7,8),true,(38283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[283, 24, 320, 33, 26, 43, 7],⟨areaIndex (3,5,7),true,(260017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[284, 25, 321, 34, 326, 36, 26],⟨areaIndex (4,5,7),true,(71119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[282, 310, 316, 33, 16, 46],⟨areaIndex (0,3,8),true,(7561/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[283, 311, 317, 34, 8, 243],⟨areaIndex (2,5,8),false,(304171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,3,4, false⟩,[284, 312, 318, 35, 42, 15],⟨areaIndex (3,4,8),true,(1458/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[284, 310, 318, 37, 21, 305, 296],⟨areaIndex (7,8,9),true,(2049/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[283, 7, 319, 321, 343, 32, 331],⟨areaIndex (0,5,7),true,(11979/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[247, 6, 311, 43, 51, 34],⟨areaIndex (0,2,7),true,(22571/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(22571/200000)⟩, ⟨areaIndex (0,5,7),true,(11979/125000)⟩, ⟨areaIndex (7,8,9),true,(2049/20000)⟩,
   ⟨areaIndex (3,4,8),true,(1458/15625)⟩, ⟨areaIndex (2,5,8),false,(304171/500000)⟩, ⟨areaIndex (0,3,8),true,(7561/50000)⟩,
   ⟨areaIndex (4,5,7),true,(71119/500000)⟩, ⟨areaIndex (3,5,7),true,(260017/1000000)⟩, ⟨areaIndex (5,7,8),true,(38283/250000)⟩,
   ⟨areaIndex (3,4,7),true,(35191/200000)⟩, ⟨areaIndex (0,5,7),false,(51617/125000)⟩, ⟨areaIndex (2,3,4),false,(672983/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[248, 7, 312, 44, 13, 324],⟨areaIndex (1,5,7),true,(43699/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[249, 8, 313, 45, 249],⟨areaIndex (2,3,7),false,(553983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[250, 38, 58, 318, 23, 15],⟨areaIndex (1,2,8),true,(204953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 306, 58, 319, 38, 37, 4],⟨areaIndex (0,5,8),true,(104717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 307, 59, 320, 47, 311, 10],⟨areaIndex (4,5,8),true,(140551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[282, 304, 306, 8, 56, 48, 22],⟨areaIndex (2,5,8),true,(388633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[283, 305, 307, 9, 50, 319, 38],⟨areaIndex (2,7,8),true,(25693/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[283, 30, 308, 43, 36, 8, 335],⟨areaIndex (0,7,8),true,(109803/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 311],⟨areaIndex (0,2,3),true,(709653/1000000)⟩⟩, .regular ⟨.polynomial 30,[312, 17],⟨areaIndex (2,3,5),true,(376491/500000)⟩⟩,
   .regular ⟨.polynomial 31,[40, 2, 330],⟨areaIndex (0,1,8),true,(339341/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 42, 324],⟨areaIndex (0,2,4),true,(314631/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(314631/1000000)⟩, ⟨areaIndex (0,1,8),true,(339341/1000000)⟩, ⟨areaIndex (2,3,5),true,(376491/500000)⟩,
   ⟨areaIndex (0,2,3),true,(709653/1000000)⟩, ⟨areaIndex (0,7,8),true,(109803/1000000)⟩, ⟨areaIndex (2,7,8),true,(25693/200000)⟩,
   ⟨areaIndex (2,5,8),true,(388633/1000000)⟩, ⟨areaIndex (4,5,8),true,(140551/1000000)⟩, ⟨areaIndex (0,5,8),true,(104717/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(204953/1000000)⟩, ⟨areaIndex (2,3,7),false,(553983/1000000)⟩, ⟨areaIndex (1,5,7),true,(43699/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 34,[17, 37, 313],⟨areaIndex (0,3,9),true,(200273/500000)⟩⟩, .regular ⟨.polynomial 2,[10, 335, 329],⟨areaIndex (1,2,3),true,(390953/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[337, 335, 23],⟨areaIndex (1,3,4),true,(72391/200000)⟩⟩, .regular ⟨.polynomial 55,[14, 335, 23],⟨areaIndex (1,5,8),true,(6577/15625)⟩⟩,
   .regular ⟨.polynomial 60,[332, 43, 19],⟨areaIndex (2,3,4),true,(2629/8000)⟩⟩, .regular ⟨.polynomial 36,[333, 10, 320],⟨areaIndex (2,3,7),true,(62893/200000)⟩⟩,
   .regular ⟨.polynomial 37,[331, 330, 24],⟨areaIndex (2,4,5),true,(164119/500000)⟩⟩, .regular ⟨.polynomial 40,[322, 320, 21],⟨areaIndex (3,7,9),true,(5769/20000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 332, 55, 2, 268],⟨areaIndex (0,2,7),true,(112977/1000000)⟩⟩, .regular ⟨.polynomial 56,[7, 333, 34, 3, 269],⟨areaIndex (1,2,7),true,(87349/500000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 16, 35, 338, 270],⟨areaIndex (1,2,8),true,(103663/500000)⟩⟩, .regular ⟨.polynomial 50,[14, 330, 57, 6, 271],⟨areaIndex (0,3,4),true,(58057/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(58057/500000)⟩, ⟨areaIndex (1,2,8),true,(103663/500000)⟩, ⟨areaIndex (1,2,7),true,(87349/500000)⟩,
   ⟨areaIndex (0,2,7),true,(112977/1000000)⟩, ⟨areaIndex (3,7,9),true,(5769/20000)⟩, ⟨areaIndex (2,4,5),true,(164119/500000)⟩,
   ⟨areaIndex (2,3,7),true,(62893/200000)⟩, ⟨areaIndex (2,3,4),true,(2629/8000)⟩, ⟨areaIndex (1,5,8),true,(6577/15625)⟩,
   ⟨areaIndex (1,3,4),true,(72391/200000)⟩, ⟨areaIndex (1,2,3),true,(390953/1000000)⟩, ⟨areaIndex (0,3,9),true,(200273/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 57,[9, 340, 346, 7, 312],⟨areaIndex (3,4,8),true,(23413/250000)⟩⟩, .regular ⟨.polynomial 6,[349, 341, 347, 15, 313],⟨areaIndex (3,5,8),true,(18609/100000)⟩⟩,
   .regular ⟨.polynomial 43,[371, 16, 60, 39, 310],⟨areaIndex (0,2,5),true,(29463/250000)⟩⟩, .regular ⟨.polynomial 44,[0, 334, 360, 17, 39],⟨areaIndex (0,3,5),true,(12059/100000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 43, 45, 335, 276],⟨areaIndex (4,5,9),true,(196451/1000000)⟩⟩, .regular ⟨.polynomial 58,[11, 55, 341, 9, 47],⟨areaIndex (2,7,9),true,(138049/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 31, 337, 9, 11, 59, 278],⟨areaIndex (0,4,7),true,(110189/1000000)⟩⟩, .regular ⟨.polynomial 53,[351, 4, 23, 44, 20, 343, 35],⟨areaIndex (0,1,7),true,(139971/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 5, 360, 22, 19, 344, 310],⟨areaIndex (0,3,7),true,(35599/200000)⟩⟩, .regular ⟨.polynomial 46,[356, 50, 13, 46, 53, 345, 281],⟨areaIndex (1,7,9),true,(789/4000)⟩⟩,
   .regular ⟨.polynomial 51,[24, 333, 51, 9, 349, 29, 310],⟨areaIndex (2,4,8),true,(143481/1000000)⟩⟩, .regular ⟨.polynomial 14,[25, 363, 7, 5, 8, 15, 328],⟨areaIndex (5,7,9),true,(135489/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(135489/1000000)⟩, ⟨areaIndex (2,4,8),true,(143481/1000000)⟩, ⟨areaIndex (1,7,9),true,(789/4000)⟩,
   ⟨areaIndex (0,3,7),true,(35599/200000)⟩, ⟨areaIndex (0,1,7),true,(139971/1000000)⟩, ⟨areaIndex (0,4,7),true,(110189/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(138049/1000000)⟩, ⟨areaIndex (4,5,9),true,(196451/1000000)⟩, ⟨areaIndex (0,3,5),true,(12059/100000)⟩,
   ⟨areaIndex (0,2,5),true,(29463/250000)⟩, ⟨areaIndex (3,5,8),true,(18609/100000)⟩, ⟨areaIndex (3,4,8),true,(23413/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 15,[27, 335, 12, 344, 24, 337, 47],⟨areaIndex (0,8,9),true,(19699/125000)⟩⟩, .regular ⟨.polynomial 16,[23, 60, 361, 345, 50, 338, 285],⟨areaIndex (1,8,9),true,(43187/250000)⟩⟩,
   .regular ⟨.polynomial 17,[345, 346, 19, 339, 28, 337, 49],⟨areaIndex (5,8,9),true,(81133/500000)⟩⟩, .regular ⟨.polynomial 18,[7, 6, 362],⟨areaIndex (0,1,3),true,(205483/500000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 362, 356],⟨areaIndex (1,2,3),true,(196663/500000)⟩⟩, .regular ⟨.polynomial 23,[363, 3, 342],⟨areaIndex (1,3,9),true,(89687/250000)⟩⟩,
   .regular ⟨.polynomial 24,[358, 7, 17],⟨areaIndex (2,3,4),true,(330133/1000000)⟩⟩, .regular ⟨.polynomial 54,[291, 25, 355],⟨areaIndex (3,5,7),false,(99907/200000)⟩⟩,
   .regular ⟨.polynomial 48,[356, 14, 8],⟨areaIndex (2,5,9),true,(183269/500000)⟩⟩, .regular ⟨.polynomial 59,[20, 346, 344],⟨areaIndex (3,4,9),true,(69913/250000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 347, 7],⟨areaIndex (3,5,9),true,(110339/250000)⟩⟩, .support 49 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [271, 57] ⟨areaIndex (0,5,8),false,(128763/250000)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(128763/250000)⟩, ⟨areaIndex (3,5,9),true,(110339/250000)⟩, ⟨areaIndex (3,4,9),true,(69913/250000)⟩,
   ⟨areaIndex (2,5,9),true,(183269/500000)⟩, ⟨areaIndex (3,5,7),false,(99907/200000)⟩, ⟨areaIndex (2,3,4),true,(330133/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(89687/250000)⟩, ⟨areaIndex (1,2,3),true,(196663/500000)⟩, ⟨areaIndex (0,1,3),true,(205483/500000)⟩,
   ⟨areaIndex (5,8,9),true,(81133/500000)⟩, ⟨areaIndex (1,8,9),true,(43187/250000)⟩, ⟨areaIndex (0,8,9),true,(19699/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(196663/500000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(669867/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[31],⟨areaIndex (2,3,4),false,(335881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[346, 371, 43, 19, 347, 3],⟨areaIndex (0,5,7),false,(203751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[346, 18, 380, 20, 28, 37, 6],⟨areaIndex (3,4,7),true,(177641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[347, 19, 381, 21, 49, 37, 14],⟨areaIndex (5,7,8),true,(77547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[345, 24, 382, 33, 26, 44, 7],⟨areaIndex (3,5,7),true,(261873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[346, 25, 383, 34, 388, 36, 26],⟨areaIndex (4,5,7),true,(14289/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[344, 372, 378, 33, 16, 47],⟨areaIndex (0,3,8),true,(37993/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[345, 373, 379, 34, 8, 305],⟨areaIndex (2,5,8),false,(303827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,3,4, false⟩,[346, 374, 380, 35, 43, 15],⟨areaIndex (3,4,8),true,(93857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[346, 372, 380, 37, 404, 32, 392],⟨areaIndex (0,5,7),true,(12007/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(12007/125000)⟩, ⟨areaIndex (3,4,8),true,(93857/1000000)⟩, ⟨areaIndex (2,5,8),false,(303827/500000)⟩,
   ⟨areaIndex (0,3,8),true,(37993/250000)⟩, ⟨areaIndex (4,5,7),true,(14289/100000)⟩, ⟨areaIndex (3,5,7),true,(261873/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(77547/500000)⟩, ⟨areaIndex (3,4,7),true,(177641/1000000)⟩, ⟨areaIndex (0,5,7),false,(203751/500000)⟩,
   ⟨areaIndex (2,3,4),false,(335881/500000)⟩, ⟨areaIndex (2,4,5),false,(669867/1000000)⟩, ⟨areaIndex (1,2,5),true,(196663/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[347, 373, 381, 38, 22, 368, 359],⟨areaIndex (7,8,9),true,(102809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[309, 6, 373, 43, 52, 34],⟨areaIndex (0,2,7),true,(909/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[310, 7, 374, 44, 13, 386],⟨areaIndex (1,5,7),true,(88527/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[311, 8, 375, 45, 311],⟨areaIndex (2,3,7),false,(552127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[312, 38, 58, 380, 23, 15],⟨areaIndex (1,2,8),true,(208863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 368, 58, 381, 38, 37, 5],⟨areaIndex (0,5,8),true,(21087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 369, 59, 382, 47, 373, 10],⟨areaIndex (4,5,8),true,(70513/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[344, 366, 368, 8, 57, 48, 22],⟨areaIndex (2,5,8),true,(78067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[345, 367, 369, 9, 50, 381, 38],⟨areaIndex (2,7,8),true,(12877/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[345, 30, 370, 43, 36, 9, 397],⟨areaIndex (0,7,8),true,(55119/500000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 373],⟨areaIndex (0,2,3),true,(88761/125000)⟩⟩, .regular ⟨.polynomial 30,[374, 17],⟨areaIndex (2,3,5),true,(11796/15625)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(11796/15625)⟩, ⟨areaIndex (0,2,3),true,(88761/125000)⟩, ⟨areaIndex (0,7,8),true,(55119/500000)⟩,
   ⟨areaIndex (2,7,8),true,(12877/100000)⟩, ⟨areaIndex (2,5,8),true,(78067/200000)⟩, ⟨areaIndex (4,5,8),true,(70513/500000)⟩,
   ⟨areaIndex (0,5,8),true,(21087/200000)⟩, ⟨areaIndex (1,2,8),true,(208863/1000000)⟩, ⟨areaIndex (2,3,7),false,(552127/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(88527/500000)⟩, ⟨areaIndex (0,2,7),true,(909/8000)⟩, ⟨areaIndex (7,8,9),true,(102809/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 31,[40, 2, 392],⟨areaIndex (0,1,8),true,(343209/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 42, 386],⟨areaIndex (0,2,4),true,(158407/500000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 37, 375],⟨areaIndex (0,3,9),true,(100641/250000)⟩⟩, .regular ⟨.polynomial 2,[10, 397, 391],⟨areaIndex (1,2,3),true,(394863/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[399, 397, 23],⟨areaIndex (1,3,4),true,(363641/1000000)⟩⟩, .regular ⟨.polynomial 55,[14, 397, 23],⟨areaIndex (1,5,8),true,(106287/250000)⟩⟩,
   .regular ⟨.polynomial 60,[394, 43, 19],⟨areaIndex (2,3,4),true,(165169/500000)⟩⟩, .regular ⟨.polynomial 36,[395, 10, 382],⟨areaIndex (2,3,7),true,(31477/100000)⟩⟩,
   .regular ⟨.polynomial 37,[393, 392, 24],⟨areaIndex (2,4,5),true,(32889/100000)⟩⟩, .regular ⟨.polynomial 40,[384, 382, 20],⟨areaIndex (3,7,9),true,(288809/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 394, 55, 2, 330],⟨areaIndex (0,2,7),true,(113709/1000000)⟩⟩, .regular ⟨.polynomial 56,[7, 395, 34, 3, 331],⟨areaIndex (1,2,7),true,(176989/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(176989/1000000)⟩, ⟨areaIndex (0,2,7),true,(113709/1000000)⟩, ⟨areaIndex (3,7,9),true,(288809/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(32889/100000)⟩, ⟨areaIndex (2,3,7),true,(31477/100000)⟩, ⟨areaIndex (2,3,4),true,(165169/500000)⟩,
   ⟨areaIndex (1,5,8),true,(106287/250000)⟩, ⟨areaIndex (1,3,4),true,(363641/1000000)⟩, ⟨areaIndex (1,2,3),true,(394863/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(100641/250000)⟩, ⟨areaIndex (0,2,4),true,(158407/500000)⟩, ⟨areaIndex (0,1,8),true,(343209/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 42,[8, 16, 35, 400, 332],⟨areaIndex (1,2,8),true,(105131/500000)⟩⟩, .regular ⟨.polynomial 50,[14, 392, 57, 6, 333],⟨areaIndex (0,3,4),true,(116729/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 402, 408, 7, 374],⟨areaIndex (3,4,8),true,(94113/1000000)⟩⟩, .regular ⟨.polynomial 6,[411, 403, 409, 15, 375],⟨areaIndex (3,5,8),true,(46589/250000)⟩⟩,
   .regular ⟨.polynomial 43,[433, 16, 60, 39, 372],⟨areaIndex (0,2,5),true,(119027/1000000)⟩⟩, .regular ⟨.polynomial 44,[0, 396, 422, 17, 39],⟨areaIndex (0,3,5),true,(15167/125000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 43, 45, 397, 338],⟨areaIndex (4,5,9),true,(24703/125000)⟩⟩, .regular ⟨.polynomial 58,[11, 55, 403, 9, 47],⟨areaIndex (2,7,9),true,(139143/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 32, 399, 9, 11, 59, 340],⟨areaIndex (0,4,7),true,(111187/1000000)⟩⟩, .regular ⟨.polynomial 53,[413, 4, 23, 44, 20, 405, 35],⟨areaIndex (0,1,7),true,(142099/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 5, 422, 22, 19, 406, 372],⟨areaIndex (0,3,7),true,(89471/500000)⟩⟩, .regular ⟨.polynomial 46,[418, 50, 13, 46, 53, 407, 343],⟨areaIndex (1,7,9),true,(199611/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(199611/1000000)⟩, ⟨areaIndex (0,3,7),true,(89471/500000)⟩, ⟨areaIndex (0,1,7),true,(142099/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(111187/1000000)⟩, ⟨areaIndex (2,7,9),true,(139143/1000000)⟩, ⟨areaIndex (4,5,9),true,(24703/125000)⟩,
   ⟨areaIndex (0,3,5),true,(15167/125000)⟩, ⟨areaIndex (0,2,5),true,(119027/1000000)⟩, ⟨areaIndex (3,5,8),true,(46589/250000)⟩,
   ⟨areaIndex (3,4,8),true,(94113/1000000)⟩, ⟨areaIndex (0,3,4),true,(116729/1000000)⟩, ⟨areaIndex (1,2,8),true,(105131/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 51,[24, 395, 51, 9, 411, 29, 372],⟨areaIndex (2,4,8),true,(28859/200000)⟩⟩, .regular ⟨.polynomial 14,[25, 425, 7, 5, 8, 15, 390],⟨areaIndex (5,7,9),true,(136387/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[27, 397, 12, 406, 24, 399, 47],⟨areaIndex (0,8,9),true,(79163/500000)⟩⟩, .regular ⟨.polynomial 16,[23, 60, 423, 407, 50, 400, 347],⟨areaIndex (1,8,9),true,(2726/15625)⟩⟩,
   .regular ⟨.polynomial 17,[407, 408, 19, 401, 28, 399, 49],⟨areaIndex (5,8,9),true,(162923/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 6, 424],⟨areaIndex (0,1,3),true,(414041/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 424, 418],⟨areaIndex (1,2,3),true,(198131/500000)⟩⟩, .regular ⟨.polynomial 23,[425, 3, 404],⟨areaIndex (1,3,9),true,(22529/62500)⟩⟩,
   .regular ⟨.polynomial 24,[420, 7, 17],⟨areaIndex (2,3,4),true,(20713/62500)⟩⟩, .regular ⟨.polynomial 54,[353, 25, 417],⟨areaIndex (3,5,7),false,(49923/100000)⟩⟩,
   .regular ⟨.polynomial 48,[418, 14, 8],⟨areaIndex (2,5,9),true,(36853/100000)⟩⟩, .regular ⟨.polynomial 59,[20, 408, 406],⟨areaIndex (3,4,9),true,(280113/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(280113/1000000)⟩, ⟨areaIndex (2,5,9),true,(36853/100000)⟩, ⟨areaIndex (3,5,7),false,(49923/100000)⟩,
   ⟨areaIndex (2,3,4),true,(20713/62500)⟩, ⟨areaIndex (1,3,9),true,(22529/62500)⟩, ⟨areaIndex (1,2,3),true,(198131/500000)⟩,
   ⟨areaIndex (0,1,3),true,(414041/1000000)⟩, ⟨areaIndex (5,8,9),true,(162923/1000000)⟩, ⟨areaIndex (1,8,9),true,(2726/15625)⟩,
   ⟨areaIndex (0,8,9),true,(79163/500000)⟩, ⟨areaIndex (5,7,9),true,(136387/1000000)⟩, ⟨areaIndex (2,4,8),true,(28859/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 25,[20, 409, 7],⟨areaIndex (3,5,9),true,(442279/1000000)⟩⟩, .support 49 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [333, 57] ⟨areaIndex (0,5,8),false,(102101/200000)⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(198131/500000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(41787/62500)⟩⟩,
   .regular ⟨.polynomial 28,[31],⟨areaIndex (2,3,4),false,(67111/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[408, 433, 43, 19, 409, 3],⟨areaIndex (0,5,7),false,(2021/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[408, 18, 442, 20, 28, 37, 6],⟨areaIndex (3,4,7),true,(44707/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[409, 19, 443, 21, 49, 37, 14],⟨areaIndex (5,7,8),true,(156403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[407, 24, 444, 33, 26, 44, 7],⟨areaIndex (3,5,7),true,(131583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[408, 25, 445, 34, 450, 36, 26],⟨areaIndex (4,5,7),true,(143291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[406, 434, 440, 33, 16, 47],⟨areaIndex (0,3,8),true,(2382/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[407, 435, 441, 34, 8, 367],⟨areaIndex (2,5,8),false,(75907/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(75907/125000)⟩, ⟨areaIndex (0,3,8),true,(2382/15625)⟩, ⟨areaIndex (4,5,7),true,(143291/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(131583/500000)⟩, ⟨areaIndex (5,7,8),true,(156403/1000000)⟩, ⟨areaIndex (3,4,7),true,(44707/250000)⟩,
   ⟨areaIndex (0,5,7),false,(2021/5000)⟩, ⟨areaIndex (2,3,4),false,(67111/100000)⟩, ⟨areaIndex (2,4,5),false,(41787/62500)⟩,
   ⟨areaIndex (1,2,5),true,(198131/500000)⟩, ⟨areaIndex (0,5,8),false,(102101/200000)⟩, ⟨areaIndex (3,5,9),true,(442279/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,3,4, false⟩,[408, 436, 442, 35, 43, 15],⟨areaIndex (3,4,8),true,(47129/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[408, 434, 442, 37, 466, 32, 454],⟨areaIndex (0,5,7),true,(96201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[409, 435, 443, 38, 22, 430, 421],⟨areaIndex (7,8,9),true,(5151/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[371, 6, 435, 43, 52, 34],⟨areaIndex (0,2,7),true,(114117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[372, 7, 436, 44, 13, 448],⟨areaIndex (1,5,7),true,(178467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[373, 8, 437, 45, 373],⟨areaIndex (2,3,7),false,(275417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[374, 38, 58, 442, 23, 15],⟨areaIndex (1,2,8),true,(42233/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 430, 58, 443, 38, 37, 5],⟨areaIndex (0,5,8),true,(10593/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 431, 59, 444, 47, 435, 10],⟨areaIndex (4,5,8),true,(141317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[406, 428, 430, 8, 57, 48, 22],⟨areaIndex (2,5,8),true,(391367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[407, 429, 431, 9, 50, 443, 38],⟨areaIndex (2,7,8),true,(25797/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[407, 30, 432, 43, 36, 9, 459],⟨areaIndex (0,7,8),true,(6907/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(6907/62500)⟩, ⟨areaIndex (2,7,8),true,(25797/200000)⟩, ⟨areaIndex (2,5,8),true,(391367/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(141317/1000000)⟩, ⟨areaIndex (0,5,8),true,(10593/100000)⟩, ⟨areaIndex (1,2,8),true,(42233/200000)⟩,
   ⟨areaIndex (2,3,7),false,(275417/500000)⟩, ⟨areaIndex (1,5,7),true,(178467/1000000)⟩, ⟨areaIndex (0,2,7),true,(114117/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(5151/50000)⟩, ⟨areaIndex (0,5,7),true,(96201/1000000)⟩, ⟨areaIndex (3,4,8),true,(47129/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 29,[0, 435],⟨areaIndex (0,2,3),true,(355181/500000)⟩⟩, .regular ⟨.polynomial 30,[436, 17],⟨areaIndex (2,3,5),true,(756253/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[40, 2, 454],⟨areaIndex (0,1,8),true,(345611/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 42, 448],⟨areaIndex (0,2,4),true,(9947/31250)⟩⟩,
   .regular ⟨.polynomial 34,[17, 37, 437],⟨areaIndex (0,3,9),true,(201887/500000)⟩⟩, .regular ⟨.polynomial 2,[10, 459, 453],⟨areaIndex (1,2,3),true,(79433/200000)⟩⟩,
   .regular ⟨.polynomial 35,[461, 459, 23],⟨areaIndex (1,3,4),true,(91207/250000)⟩⟩, .regular ⟨.polynomial 55,[14, 459, 23],⟨areaIndex (1,5,8),true,(42787/100000)⟩⟩,
   .regular ⟨.polynomial 60,[456, 43, 19],⟨areaIndex (2,3,4),true,(331553/1000000)⟩⟩, .regular ⟨.polynomial 36,[457, 10, 444],⟨areaIndex (2,3,7),true,(62997/200000)⟩⟩,
   .regular ⟨.polynomial 37,[455, 454, 24],⟨areaIndex (2,4,5),true,(329291/1000000)⟩⟩, .regular ⟨.polynomial 40,[446, 444, 20],⟨areaIndex (3,7,9),true,(14451/50000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(14451/50000)⟩, ⟨areaIndex (2,4,5),true,(329291/1000000)⟩, ⟨areaIndex (2,3,7),true,(62997/200000)⟩,
   ⟨areaIndex (2,3,4),true,(331553/1000000)⟩, ⟨areaIndex (1,5,8),true,(42787/100000)⟩, ⟨areaIndex (1,3,4),true,(91207/250000)⟩,
   ⟨areaIndex (1,2,3),true,(79433/200000)⟩, ⟨areaIndex (0,3,9),true,(201887/500000)⟩, ⟨areaIndex (0,2,4),true,(9947/31250)⟩,
   ⟨areaIndex (0,1,8),true,(345611/1000000)⟩, ⟨areaIndex (2,3,5),true,(756253/1000000)⟩, ⟨areaIndex (0,2,3),true,(355181/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 4,[11, 456, 55, 2, 392],⟨areaIndex (0,2,7),true,(114173/1000000)⟩⟩, .regular ⟨.polynomial 56,[7, 457, 34, 3, 393],⟨areaIndex (1,2,7),true,(89169/500000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 16, 35, 462, 394],⟨areaIndex (1,2,8),true,(106003/500000)⟩⟩, .regular ⟨.polynomial 50,[14, 454, 57, 6, 395],⟨areaIndex (0,3,4),true,(117191/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 464, 470, 7, 436],⟨areaIndex (3,4,8),true,(94439/1000000)⟩⟩, .regular ⟨.polynomial 6,[473, 465, 471, 15, 437],⟨areaIndex (3,5,8),true,(186533/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[495, 16, 60, 39, 434],⟨areaIndex (0,2,5),true,(1872/15625)⟩⟩, .regular ⟨.polynomial 44,[0, 458, 484, 17, 39],⟨areaIndex (0,3,5),true,(60929/500000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 43, 45, 459, 400],⟨areaIndex (4,5,9),true,(198359/1000000)⟩⟩, .regular ⟨.polynomial 58,[11, 55, 465, 9, 47],⟨areaIndex (2,7,9),true,(34973/250000)⟩⟩,
   .regular ⟨.polynomial 53,[474, 3, 22, 43, 19, 466, 34],⟨areaIndex (0,1,7),true,(4481/31250)⟩⟩, .regular ⟨.polynomial 12,[11, 4, 483, 21, 18, 467, 433],⟨areaIndex (0,3,7),true,(179553/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(179553/1000000)⟩, ⟨areaIndex (0,1,7),true,(4481/31250)⟩, ⟨areaIndex (2,7,9),true,(34973/250000)⟩,
   ⟨areaIndex (4,5,9),true,(198359/1000000)⟩, ⟨areaIndex (0,3,5),true,(60929/500000)⟩, ⟨areaIndex (0,2,5),true,(1872/15625)⟩,
   ⟨areaIndex (3,5,8),true,(186533/1000000)⟩, ⟨areaIndex (3,4,8),true,(94439/1000000)⟩, ⟨areaIndex (0,3,4),true,(117191/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(106003/500000)⟩, ⟨areaIndex (1,2,7),true,(89169/500000)⟩, ⟨areaIndex (0,2,7),true,(114173/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 46,[479, 49, 12, 45, 52, 468, 404],⟨areaIndex (1,7,9),true,(100509/500000)⟩⟩, .regular ⟨.polynomial 51,[23, 456, 50, 8, 472, 28, 433],⟨areaIndex (2,4,8),true,(72427/500000)⟩⟩,
   .regular ⟨.polynomial 14,[24, 486, 6, 4, 7, 14, 451],⟨areaIndex (5,7,9),true,(136989/1000000)⟩⟩, .regular ⟨.polynomial 15,[26, 458, 11, 467, 23, 460, 46],⟨areaIndex (0,8,9),true,(39697/250000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 59, 484, 468, 49, 461, 408],⟨areaIndex (1,8,9),true,(21933/125000)⟩⟩, .regular ⟨.polynomial 17,[468, 469, 18, 462, 27, 460, 48],⟨areaIndex (5,8,9),true,(81659/500000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 6, 485],⟨areaIndex (0,1,3),true,(83189/200000)⟩⟩, .regular ⟨.polynomial 22,[16, 485, 479],⟨areaIndex (1,2,3),true,(199003/500000)⟩⟩,
   .regular ⟨.polynomial 23,[486, 3, 465],⟨areaIndex (1,3,9),true,(45183/125000)⟩⟩, .regular ⟨.polynomial 24,[481, 7, 16],⟨areaIndex (2,3,4),true,(332293/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[414, 24, 478],⟨areaIndex (3,5,7),false,(99803/200000)⟩⟩, .regular ⟨.polynomial 48,[479, 13, 8],⟨areaIndex (2,5,9),true,(369881/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(369881/1000000)⟩, ⟨areaIndex (3,5,7),false,(99803/200000)⟩, ⟨areaIndex (2,3,4),true,(332293/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(45183/125000)⟩, ⟨areaIndex (1,2,3),true,(199003/500000)⟩, ⟨areaIndex (0,1,3),true,(83189/200000)⟩,
   ⟨areaIndex (5,8,9),true,(81659/500000)⟩, ⟨areaIndex (1,8,9),true,(21933/125000)⟩, ⟨areaIndex (0,8,9),true,(39697/250000)⟩,
   ⟨areaIndex (5,7,9),true,(136989/1000000)⟩, ⟨areaIndex (2,4,8),true,(72427/500000)⟩, ⟨areaIndex (1,7,9),true,(100509/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 59,[19, 469, 467],⟨areaIndex (3,4,9),true,(280439/1000000)⟩⟩, .regular ⟨.polynomial 25,[19, 470, 7],⟨areaIndex (3,5,9),true,(442851/1000000)⟩⟩,
   .support 49 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [394, 56] ⟨areaIndex (0,5,8),false,(507781/1000000)⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(199003/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(667707/1000000)⟩⟩, .regular ⟨.polynomial 28,[30],⟨areaIndex (2,3,4),false,(670709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[469, 494, 42, 19, 470, 3],⟨areaIndex (0,5,7),false,(402221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[469, 18, 503, 20, 27, 36, 6],⟨areaIndex (3,4,7),true,(179639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[470, 19, 504, 21, 48, 36, 14],⟨areaIndex (5,7,8),true,(157257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[468, 23, 505, 32, 25, 43, 7],⟨areaIndex (3,5,7),true,(264027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[469, 24, 506, 33, 511, 35, 25],⟨areaIndex (4,5,7),true,(143543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[467, 495, 501, 32, 16, 46],⟨areaIndex (0,3,8),true,(152743/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(152743/1000000)⟩, ⟨areaIndex (4,5,7),true,(143543/1000000)⟩, ⟨areaIndex (3,5,7),true,(264027/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(157257/1000000)⟩, ⟨areaIndex (3,4,7),true,(179639/1000000)⟩, ⟨areaIndex (0,5,7),false,(402221/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(670709/1000000)⟩, ⟨areaIndex (2,4,5),false,(667707/1000000)⟩, ⟨areaIndex (1,2,5),true,(199003/500000)⟩,
   ⟨areaIndex (0,5,8),false,(507781/1000000)⟩, ⟨areaIndex (3,5,9),true,(442851/1000000)⟩, ⟨areaIndex (3,4,9),true,(280439/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[468, 496, 502, 33, 8, 428],⟨areaIndex (2,5,8),false,(30351/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,3,4, false⟩,[469, 497, 503, 34, 42, 15],⟨areaIndex (3,4,8),true,(94539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[469, 495, 503, 36, 527, 31, 515],⟨areaIndex (0,5,7),true,(96297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[470, 496, 504, 37, 22, 491, 482],⟨areaIndex (7,8,9),true,(103143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[432, 6, 496, 42, 12, 508],⟨areaIndex (1,5,7),true,(3587/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[433, 7, 497, 43, 433],⟨areaIndex (2,3,7),false,(549973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[434, 36, 56, 502, 22, 14],⟨areaIndex (1,2,8),true,(212547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 490, 56, 503, 36, 35, 4],⟨areaIndex (0,5,8),true,(106267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 491, 57, 504, 45, 495, 9],⟨areaIndex (4,5,8),true,(141503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[466, 488, 490, 7, 55, 46, 21],⟨areaIndex (2,5,8),true,(78407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[467, 489, 491, 8, 48, 503, 36],⟨areaIndex (2,7,8),true,(25827/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[467, 29, 492, 41, 35, 8, 519],⟨areaIndex (0,7,8),true,(110687/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(110687/1000000)⟩, ⟨areaIndex (2,7,8),true,(25827/200000)⟩, ⟨areaIndex (2,5,8),true,(78407/200000)⟩,
   ⟨areaIndex (4,5,8),true,(141503/1000000)⟩, ⟨areaIndex (0,5,8),true,(106267/1000000)⟩, ⟨areaIndex (1,2,8),true,(212547/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(549973/1000000)⟩, ⟨areaIndex (1,5,7),true,(3587/20000)⟩, ⟨areaIndex (7,8,9),true,(103143/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(96297/1000000)⟩, ⟨areaIndex (3,4,8),true,(94539/1000000)⟩, ⟨areaIndex (2,5,8),false,(30351/50000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 29,[0, 495],⟨areaIndex (0,2,3),true,(710537/1000000)⟩⟩, .regular ⟨.polynomial 30,[496, 16],⟨areaIndex (2,3,5),true,(757107/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[39, 2, 514],⟨areaIndex (0,1,8),true,(347079/1000000)⟩⟩, .regular ⟨.polynomial 34,[15, 35, 496],⟨areaIndex (0,3,9),true,(404531/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 518, 512],⟨areaIndex (1,2,3),true,(398547/1000000)⟩⟩, .regular ⟨.polynomial 35,[520, 518, 21],⟨areaIndex (1,3,4),true,(365639/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 518, 21],⟨areaIndex (1,5,8),true,(429607/1000000)⟩⟩, .regular ⟨.polynomial 60,[515, 41, 17],⟨areaIndex (2,3,4),true,(332393/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[516, 9, 503],⟨areaIndex (2,3,7),true,(63027/200000)⟩⟩, .regular ⟨.polynomial 37,[514, 513, 22],⟨areaIndex (2,4,5),true,(329543/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[505, 503, 18],⟨areaIndex (3,7,9),true,(289143/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 515, 52, 2, 451],⟨areaIndex (0,2,7),true,(57241/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(57241/500000)⟩, ⟨areaIndex (3,7,9),true,(289143/1000000)⟩, ⟨areaIndex (2,4,5),true,(329543/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(63027/200000)⟩, ⟨areaIndex (2,3,4),true,(332393/1000000)⟩, ⟨areaIndex (1,5,8),true,(429607/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(365639/1000000)⟩, ⟨areaIndex (1,2,3),true,(398547/1000000)⟩, ⟨areaIndex (0,3,9),true,(404531/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(347079/1000000)⟩, ⟨areaIndex (2,3,5),true,(757107/1000000)⟩, ⟨areaIndex (0,2,3),true,(710537/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 56,[7, 516, 32, 3, 452],⟨areaIndex (1,2,7),true,(179151/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 15, 33, 521, 453],⟨areaIndex (1,2,8),true,(106537/500000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 513, 54, 6, 454],⟨areaIndex (0,3,4),true,(117513/1000000)⟩⟩, .regular ⟨.polynomial 57,[9, 523, 529, 7, 495],⟨areaIndex (3,4,8),true,(94663/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[532, 524, 530, 14, 496],⟨areaIndex (3,5,8),true,(186649/1000000)⟩⟩, .regular ⟨.polynomial 43,[554, 15, 57, 37, 493],⟨areaIndex (0,2,5),true,(120313/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 517, 543, 16, 37],⟨areaIndex (0,3,5),true,(122209/1000000)⟩⟩, .regular ⟨.polynomial 7,[9, 41, 43, 518, 459],⟨areaIndex (4,5,9),true,(49707/250000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 53, 524, 9, 45],⟨areaIndex (2,7,9),true,(140397/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 30, 520, 9, 11, 57, 461],⟨areaIndex (0,4,7),true,(56133/500000)⟩⟩,
   .regular ⟨.polynomial 53,[534, 4, 22, 42, 19, 526, 33],⟨areaIndex (0,1,7),true,(72091/500000)⟩⟩, .regular ⟨.polynomial 12,[12, 5, 543, 21, 19, 527, 493],⟨areaIndex (0,3,7),true,(35989/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(35989/200000)⟩, ⟨areaIndex (0,1,7),true,(72091/500000)⟩, ⟨areaIndex (0,4,7),true,(56133/500000)⟩,
   ⟨areaIndex (2,7,9),true,(140397/1000000)⟩, ⟨areaIndex (4,5,9),true,(49707/250000)⟩, ⟨areaIndex (0,3,5),true,(122209/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(120313/1000000)⟩, ⟨areaIndex (3,5,8),true,(186649/1000000)⟩, ⟨areaIndex (3,4,8),true,(94663/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(117513/1000000)⟩, ⟨areaIndex (1,2,8),true,(106537/500000)⟩, ⟨areaIndex (1,2,7),true,(179151/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 46,[539, 48, 13, 44, 51, 528, 464],⟨areaIndex (1,7,9),true,(201869/1000000)⟩⟩, .regular ⟨.polynomial 51,[23, 516, 49, 9, 532, 28, 493],⟨areaIndex (2,4,8),true,(14523/100000)⟩⟩,
   .regular ⟨.polynomial 14,[24, 546, 7, 5, 8, 15, 511],⟨areaIndex (5,7,9),true,(137383/1000000)⟩⟩, .regular ⟨.polynomial 16,[22, 57, 543, 527, 47, 520, 467],⟨areaIndex (1,8,9),true,(35213/200000)⟩⟩,
   .regular ⟨.polynomial 17,[527, 528, 18, 521, 26, 519, 46],⟨areaIndex (5,8,9),true,(163569/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 5, 544],⟨areaIndex (0,1,3),true,(417127/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 544, 538],⟨areaIndex (1,2,3),true,(199537/500000)⟩⟩, .regular ⟨.polynomial 23,[545, 3, 524],⟨areaIndex (1,3,9),true,(72413/200000)⟩⟩,
   .regular ⟨.polynomial 24,[540, 6, 16],⟨areaIndex (2,3,4),true,(332893/1000000)⟩⟩, .regular ⟨.polynomial 54,[473, 24, 537],⟨areaIndex (3,5,7),false,(99773/200000)⟩⟩,
   .regular ⟨.polynomial 48,[538, 13, 7],⟨areaIndex (2,5,9),true,(18539/50000)⟩⟩, .regular ⟨.polynomial 59,[19, 528, 526],⟨areaIndex (3,4,9),true,(280663/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(280663/1000000)⟩, ⟨areaIndex (2,5,9),true,(18539/50000)⟩, ⟨areaIndex (3,5,7),false,(99773/200000)⟩,
   ⟨areaIndex (2,3,4),true,(332893/1000000)⟩, ⟨areaIndex (1,3,9),true,(72413/200000)⟩, ⟨areaIndex (1,2,3),true,(199537/500000)⟩,
   ⟨areaIndex (0,1,3),true,(417127/1000000)⟩, ⟨areaIndex (5,8,9),true,(163569/1000000)⟩, ⟨areaIndex (1,8,9),true,(35213/200000)⟩,
   ⟨areaIndex (5,7,9),true,(137383/1000000)⟩, ⟨areaIndex (2,4,8),true,(14523/100000)⟩, ⟨areaIndex (1,7,9),true,(201869/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 25,[19, 529, 7],⟨areaIndex (3,5,9),true,(221609/500000)⟩⟩, .support 49 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [453, 54] ⟨areaIndex (0,5,8),false,(253081/500000)⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(199537/500000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(667107/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[30],⟨areaIndex (2,3,4),false,(670457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[528, 553, 41, 18, 529, 3],⟨areaIndex (0,5,7),false,(200521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[528, 17, 562, 19, 27, 36, 6],⟨areaIndex (3,4,7),true,(11261/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[529, 18, 563, 20, 47, 36, 14],⟨areaIndex (5,7,8),true,(78907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[527, 23, 564, 32, 25, 42, 7],⟨areaIndex (3,5,7),true,(132299/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[528, 24, 565, 33, 570, 35, 25],⟨areaIndex (4,5,7),true,(71853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[526, 554, 560, 32, 7, 486],⟨areaIndex (2,5,8),false,(971/1600)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,3,4, false⟩,[527, 555, 561, 33, 41, 14],⟨areaIndex (3,4,8),true,(94731/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(94731/1000000)⟩, ⟨areaIndex (2,5,8),false,(971/1600)⟩, ⟨areaIndex (4,5,7),true,(71853/500000)⟩,
   ⟨areaIndex (3,5,7),true,(132299/500000)⟩, ⟨areaIndex (5,7,8),true,(78907/500000)⟩, ⟨areaIndex (3,4,7),true,(11261/62500)⟩,
   ⟨areaIndex (0,5,7),false,(200521/500000)⟩, ⟨areaIndex (2,3,4),false,(670457/1000000)⟩, ⟨areaIndex (2,4,5),false,(667107/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(199537/500000)⟩, ⟨areaIndex (0,5,8),false,(253081/500000)⟩, ⟨areaIndex (3,5,9),true,(221609/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[527, 553, 561, 35, 585, 30, 573],⟨areaIndex (0,5,7),true,(96359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[528, 554, 562, 36, 21, 549, 540],⟨areaIndex (7,8,9),true,(103217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[490, 5, 554, 41, 49, 32],⟨areaIndex (0,2,7),true,(114657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[491, 6, 555, 42, 12, 567],⟨areaIndex (1,5,7),true,(179913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[492, 7, 556, 43, 492],⟨areaIndex (2,3,7),false,(274701/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[493, 36, 55, 561, 22, 14],⟨areaIndex (1,2,8),true,(53353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 549, 55, 562, 36, 35, 5],⟨areaIndex (0,5,8),true,(106489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 550, 56, 563, 45, 554, 9],⟨areaIndex (4,5,8),true,(17703/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[525, 547, 549, 8, 54, 46, 21],⟨areaIndex (2,5,8),true,(392467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[526, 548, 550, 9, 48, 562, 36],⟨areaIndex (2,7,8),true,(129237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[526, 29, 551, 41, 34, 9, 578],⟨areaIndex (0,7,8),true,(110799/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 554],⟨areaIndex (0,2,3),true,(710649/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(710649/1000000)⟩, ⟨areaIndex (0,7,8),true,(110799/1000000)⟩, ⟨areaIndex (2,7,8),true,(129237/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(392467/1000000)⟩, ⟨areaIndex (4,5,8),true,(17703/125000)⟩, ⟨areaIndex (0,5,8),true,(106489/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(53353/250000)⟩, ⟨areaIndex (2,3,7),false,(274701/500000)⟩, ⟨areaIndex (1,5,7),true,(179913/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(114657/1000000)⟩, ⟨areaIndex (7,8,9),true,(103217/1000000)⟩, ⟨areaIndex (0,5,7),true,(96359/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 30,[555, 16],⟨areaIndex (2,3,5),true,(23677/31250)⟩⟩, .regular ⟨.polynomial 31,[38, 2, 573],⟨areaIndex (0,1,8),true,(347981/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 40, 567],⟨areaIndex (0,2,4),true,(319923/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 577, 571],⟨areaIndex (1,2,3),true,(99853/250000)⟩⟩,
   .regular ⟨.polynomial 35,[579, 577, 21],⟨areaIndex (1,3,4),true,(11443/31250)⟩⟩, .regular ⟨.polynomial 55,[13, 577, 21],⟨areaIndex (1,5,8),true,(430727/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[574, 40, 18],⟨areaIndex (2,3,4),true,(332961/1000000)⟩⟩, .regular ⟨.polynomial 61,[507, 575, 10],⟨areaIndex (3,5,8),false,(421533/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[576, 10, 563],⟨areaIndex (2,3,7),true,(315237/1000000)⟩⟩, .regular ⟨.polynomial 37,[574, 573, 23],⟨areaIndex (2,4,5),true,(164853/500000)⟩⟩,
   .regular ⟨.polynomial 40,[565, 563, 20],⟨areaIndex (3,7,9),true,(289217/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 575, 53, 2, 511],⟨areaIndex (0,2,7),true,(57341/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(57341/500000)⟩, ⟨areaIndex (3,7,9),true,(289217/1000000)⟩, ⟨areaIndex (2,4,5),true,(164853/500000)⟩,
   ⟨areaIndex (2,3,7),true,(315237/1000000)⟩, ⟨areaIndex (3,5,8),false,(421533/1000000)⟩, ⟨areaIndex (2,3,4),true,(332961/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(430727/1000000)⟩, ⟨areaIndex (1,3,4),true,(11443/31250)⟩, ⟨areaIndex (1,2,3),true,(99853/250000)⟩,
   ⟨areaIndex (0,2,4),true,(319923/1000000)⟩, ⟨areaIndex (0,1,8),true,(347981/1000000)⟩, ⟨areaIndex (2,3,5),true,(23677/31250)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 56,[8, 576, 33, 3, 512],⟨areaIndex (1,2,7),true,(22457/125000)⟩⟩, .regular ⟨.polynomial 42,[9, 16, 34, 581, 513],⟨areaIndex (1,2,8),true,(53437/250000)⟩⟩,
   .regular ⟨.polynomial 5,[44, 582, 14, 588, 554],⟨areaIndex (0,3,8),true,(152943/1000000)⟩⟩, .regular ⟨.polynomial 50,[15, 574, 56, 8, 515],⟨areaIndex (0,3,4),true,(11773/100000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 584, 590, 9, 556],⟨areaIndex (3,4,8),true,(94813/1000000)⟩⟩, .regular ⟨.polynomial 6,[593, 585, 591, 16, 557],⟨areaIndex (3,5,8),true,(7469/40000)⟩⟩,
   .regular ⟨.polynomial 43,[615, 17, 59, 39, 554],⟨areaIndex (0,2,5),true,(60319/500000)⟩⟩, .regular ⟨.polynomial 44,[0, 578, 604, 18, 39],⟨areaIndex (0,3,5),true,(61221/500000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 43, 45, 579, 520],⟨areaIndex (4,5,9),true,(199133/1000000)⟩⟩, .regular ⟨.polynomial 58,[12, 54, 585, 10, 47],⟨areaIndex (2,7,9),true,(14073/100000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 33, 581, 10, 12, 58, 522],⟨areaIndex (0,4,7),true,(3517/31250)⟩⟩, .regular ⟨.polynomial 53,[595, 4, 24, 44, 21, 587, 36],⟨areaIndex (0,1,7),true,(144673/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(144673/1000000)⟩, ⟨areaIndex (0,4,7),true,(3517/31250)⟩, ⟨areaIndex (2,7,9),true,(14073/100000)⟩,
   ⟨areaIndex (4,5,9),true,(199133/1000000)⟩, ⟨areaIndex (0,3,5),true,(61221/500000)⟩, ⟨areaIndex (0,2,5),true,(60319/500000)⟩,
   ⟨areaIndex (3,5,8),true,(7469/40000)⟩, ⟨areaIndex (3,4,8),true,(94813/1000000)⟩, ⟨areaIndex (0,3,4),true,(11773/100000)⟩,
   ⟨areaIndex (0,3,8),true,(152943/1000000)⟩, ⟨areaIndex (1,2,8),true,(53437/250000)⟩, ⟨areaIndex (1,2,7),true,(22457/125000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 62,[579, 5, 25, 23, 9, 588, 37],⟨areaIndex (0,3,7),true,(180253/1000000)⟩⟩, .regular ⟨.polynomial 46,[600, 50, 14, 46, 53, 589, 525],⟨areaIndex (1,7,9),true,(50599/250000)⟩⟩,
   .regular ⟨.polynomial 51,[25, 577, 51, 9, 593, 30, 554],⟨areaIndex (2,4,8),true,(3637/25000)⟩⟩, .regular ⟨.polynomial 14,[26, 607, 7, 5, 8, 16, 572],⟨areaIndex (5,7,9),true,(137639/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 579, 12, 588, 25, 581, 47],⟨areaIndex (0,8,9),true,(79641/500000)⟩⟩, .regular ⟨.polynomial 16,[25, 60, 605, 589, 50, 582, 529],⟨areaIndex (1,8,9),true,(176441/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[589, 590, 20, 583, 29, 581, 49],⟨areaIndex (5,8,9),true,(16373/100000)⟩⟩, .regular ⟨.polynomial 18,[7, 6, 606],⟨areaIndex (0,1,3),true,(208963/500000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 9, 597],⟨areaIndex (0,2,4),true,(160113/500000)⟩⟩, .regular ⟨.polynomial 21,[21, 613, 11],⟨areaIndex (0,2,9),true,(87103/250000)⟩⟩,
   .regular ⟨.polynomial 63,[19, 5, 587],⟨areaIndex (0,3,9),true,(16209/40000)⟩⟩, .regular ⟨.polynomial 22,[21, 609, 603],⟨areaIndex (1,2,3),true,(99937/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(99937/250000)⟩, ⟨areaIndex (0,3,9),true,(16209/40000)⟩, ⟨areaIndex (0,2,9),true,(87103/250000)⟩,
   ⟨areaIndex (0,2,4),true,(160113/500000)⟩, ⟨areaIndex (0,1,3),true,(208963/500000)⟩, ⟨areaIndex (5,8,9),true,(16373/100000)⟩,
   ⟨areaIndex (1,8,9),true,(176441/1000000)⟩, ⟨areaIndex (0,8,9),true,(79641/500000)⟩, ⟨areaIndex (5,7,9),true,(137639/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(3637/25000)⟩, ⟨areaIndex (1,7,9),true,(50599/250000)⟩, ⟨areaIndex (0,3,7),true,(180253/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 23,[610, 6, 589],⟨areaIndex (1,3,9),true,(362441/1000000)⟩⟩, .regular ⟨.polynomial 64,[45, 11, 9],⟨areaIndex (1,5,9),true,(129987/250000)⟩⟩,
   .regular ⟨.polynomial 24,[606, 11, 21],⟨areaIndex (2,3,4),true,(333293/1000000)⟩⟩, .regular ⟨.polynomial 54,[539, 30, 603],⟨areaIndex (3,5,7),false,(498763/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[604, 18, 12],⟨areaIndex (2,5,9),true,(371369/1000000)⟩⟩, .regular ⟨.polynomial 25,[23, 594, 10],⟨areaIndex (3,5,9),true,(88691/200000)⟩⟩,
   .support 49 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [518, 60] ⟨areaIndex (0,5,8),false,(505203/1000000)⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(99937/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,5),false,(666707/1000000)⟩⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (2,3,4),false,(335147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,2, true⟩,[592, 20, 626, 22, 646, 589],⟨areaIndex (0,2,7),false,(78779/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[593, 21, 627, 23, 52, 41, 16],⟨areaIndex (5,7,8),true,(79087/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(79087/500000)⟩, ⟨areaIndex (0,2,7),false,(78779/200000)⟩, ⟨areaIndex (2,3,4),false,(335147/500000)⟩,
   ⟨areaIndex (2,4,5),false,(666707/1000000)⟩, ⟨areaIndex (1,2,5),true,(99937/250000)⟩, ⟨areaIndex (0,5,8),false,(505203/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(88691/200000)⟩, ⟨areaIndex (2,5,9),true,(371369/1000000)⟩, ⟨areaIndex (3,5,7),false,(498763/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(333293/1000000)⟩, ⟨areaIndex (1,5,9),true,(129987/250000)⟩, ⟨areaIndex (1,3,9),true,(362441/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,1,2, true⟩,[592, 50, 49, 36, 598, 573],⟨areaIndex (1,2,7),false,(58129/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[592, 27, 629, 37, 29, 48, 7],⟨areaIndex (3,5,7),true,(66243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[593, 28, 630, 38, 592, 581],⟨areaIndex (3,7,9),false,(18709/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[594, 29, 631, 39, 636, 41, 30],⟨areaIndex (4,5,7),true,(35953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[592, 620, 626, 38, 20, 52],⟨areaIndex (0,3,8),true,(153051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[593, 621, 627, 39, 9, 553],⟨areaIndex (2,5,8),false,(606783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,9, true⟩,[594, 622, 628, 40, 592, 585],⟨areaIndex (2,8,9),false,(364913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,3,4, false⟩,[595, 623, 629, 41, 50, 16],⟨areaIndex (3,4,8),true,(47429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[595, 621, 629, 43, 653, 37, 641],⟨areaIndex (0,5,7),true,(96399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[557, 7, 621, 48, 57, 38],⟨areaIndex (0,2,7),true,(22959/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[558, 8, 622, 49, 603, 38],⟨areaIndex (0,3,7),false,(447199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[559, 9, 623, 50, 23, 15],⟨areaIndex (1,2,7),true,(44981/250000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(44981/250000)⟩, ⟨areaIndex (0,3,7),false,(447199/1000000)⟩, ⟨areaIndex (0,2,7),true,(22959/200000)⟩,
   ⟨areaIndex (0,5,7),true,(96399/1000000)⟩, ⟨areaIndex (3,4,8),true,(47429/500000)⟩, ⟨areaIndex (2,8,9),false,(364913/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(606783/1000000)⟩, ⟨areaIndex (0,3,8),true,(153051/1000000)⟩, ⟨areaIndex (4,5,7),true,(35953/250000)⟩,
   ⟨areaIndex (3,7,9),false,(18709/31250)⟩, ⟨areaIndex (3,5,7),true,(66243/250000)⟩, ⟨areaIndex (1,2,7),false,(58129/125000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[560, 10, 624, 51, 560],⟨areaIndex (2,3,7),false,(137257/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[561, 43, 64, 629, 25, 17],⟨areaIndex (1,2,8),true,(213963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 617, 64, 630, 43, 42, 5],⟨areaIndex (0,5,8),true,(21327/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,7, true⟩,[2, 618, 65, 631, 5, 4],⟨areaIndex (0,7,8),false,(69063/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,5,9, true⟩,[3, 619, 66, 632, 23, 592, 36],⟨areaIndex (5,8,9),false,(453683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[594, 616, 618, 9, 65, 32, 31],⟨areaIndex (0,2,8),true,(376397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[595, 617, 619, 10, 65, 56, 25],⟨areaIndex (2,5,8),true,(392749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[596, 618, 620, 11, 58, 632, 45],⟨areaIndex (2,7,8),true,(16163/125000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(16163/125000)⟩, ⟨areaIndex (2,5,8),true,(392749/1000000)⟩, ⟨areaIndex (0,2,8),true,(376397/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(453683/1000000)⟩, ⟨areaIndex (0,7,8),false,(69063/250000)⟩, ⟨areaIndex (0,5,8),true,(21327/200000)⟩,
   ⟨areaIndex (1,2,8),true,(213963/1000000)⟩, ⟨areaIndex (2,3,7),false,(137257/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(5813506809/10000000000)⟩, ⟨areaIndex (0,1,3),true,(208963/500000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(710649/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(4453091509/5000000000)⟩, ⟨areaIndex (0,2,5),true,(60319/500000)⟩, ⟨areaIndex (0,2,7),true,(22959/200000)⟩,
   ⟨areaIndex (0,2,7),false,(78779/200000)⟩, ⟨areaIndex (0,2,8),true,(376397/1000000)⟩, ⟨areaIndex (0,3,5),true,(61221/500000)⟩,
   ⟨areaIndex (0,3,7),true,(180253/1000000)⟩, ⟨areaIndex (0,3,7),false,(447199/1000000)⟩, ⟨areaIndex (0,3,8),true,(153051/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(16209/40000)⟩, ⟨areaIndex (0,3,9),false,(392001/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(21327/200000)⟩, ⟨areaIndex (0,5,8),false,(505203/1000000)⟩, ⟨areaIndex (0,7,8),false,(69063/250000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(99937/250000)⟩, ⟨areaIndex (1,2,3),false,(685765467/1000000000)⟩,
   ⟨areaIndex (1,2,5),true,(99937/250000)⟩, ⟨areaIndex (1,2,7),true,(44981/250000)⟩, ⟨areaIndex (1,2,7),false,(58129/125000)⟩,
   ⟨areaIndex (1,2,8),true,(213963/1000000)⟩, ⟨areaIndex (1,2,8),false,(249883/500000)⟩, ⟨areaIndex (1,3,5),true,(61921439553/100000000000)⟩,
   ⟨areaIndex (1,3,5),false,(988347379/1000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(362441/1000000)⟩, ⟨areaIndex (1,3,9),false,(342884450703/500000000000)⟩, ⟨areaIndex (1,5,9),true,(129987/250000)⟩,
   ⟨areaIndex (1,5,9),false,(945781356863/1000000000000)⟩, ⟨areaIndex (1,7,9),true,(50599/250000)⟩, ⟨areaIndex (2,3,4),false,(335147/500000)⟩,
   ⟨areaIndex (2,3,5),true,(23677/31250)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(315237/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(137257/250000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(164853/500000)⟩, ⟨areaIndex (2,4,5),false,(666707/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(392749/1000000)⟩, ⟨areaIndex (2,5,8),false,(606783/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(371369/1000000)⟩, ⟨areaIndex (2,5,9),false,(793686848899/1000000000000)⟩, ⟨areaIndex (2,7,8),true,(16163/125000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),false,(364913/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(66243/250000)⟩, ⟨areaIndex (3,5,7),false,(498763/1000000)⟩, ⟨areaIndex (3,5,8),false,(421533/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(88691/200000)⟩, ⟨areaIndex (3,5,9),false,(81652689/100000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(289217/1000000)⟩, ⟨areaIndex (3,7,9),false,(18709/31250)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(35953/250000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(79087/500000)⟩,
   ⟨areaIndex (5,7,9),true,(137639/1000000)⟩, ⟨areaIndex (5,8,9),true,(16373/100000)⟩, ⟨areaIndex (5,8,9),false,(453683/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmmmStage0
