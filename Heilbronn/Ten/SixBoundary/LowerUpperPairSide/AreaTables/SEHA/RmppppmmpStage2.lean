module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppppmmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppppmmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7783/15625)), ((21139/200000),(254611/500000)), ((128241/200000),(881577/1000000)), ((5389/10000),(907/1000)), ((128241/200000),(881577/1000000)), ((621751/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((206627/500000),(788577/1000000)), ((173001/500000),(11368/15625)), ((21311/125000),(50217/100000)), ((79113/200000),(39423/50000)), ((197789/250000),(1)), ((119863/1000000),(12579/25000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(3407118539/5000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(188073587/200000000)⟩,
   ⟨areaIndex (1,4,9),false,(83011716487/100000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(605718661/1000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(62820275087/125000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(107322282047/125000000000)⟩,
   ⟨areaIndex (0,1,8),false,(100163976061/250000000000)⟩, ⟨areaIndex (0,1,4),false,(2170926543/3125000000)⟩, ⟨areaIndex (0,1,3),false,(44145422821/62500000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(1592881461/5000000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(43864887801/100000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(358419849003/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(17677717953/125000000000)⟩, ⟨areaIndex (0,2,4),true,(128241/200000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(16988283513/100000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (3407118539/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (188073587/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (83011716487/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (605718661/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (62820275087/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (107322282047/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (100163976061/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (2170926543/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (44145422821/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (1592881461/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (43864887801/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (358419849003/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (17677717953/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (128241/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (16988283513/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 1 2 3 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 2 4 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 4 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 4 2 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 7 1 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 1 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 3 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 5 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,5,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,5,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (4,5,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,4,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,5,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,5,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,8,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,5,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 4 3 5 7 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 0 1 3 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 0 3 4 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 5 0 3 8 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 5 1 3 8 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 3 8 2 4 5 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 5 9 1 2 4 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 5 9 2 3 4 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 7 9 0 2 4 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,5,8,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,5,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (0,3,5) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,5,9) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (1,5,9) 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (2,4,8) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 4 7 2 3 5 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 9 2 4 7 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 3 7 0 2 4 5

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (1,3,5,7)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,2,3) 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 4 8 0 1 3 5

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 7 9 0 2 3 5

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,2,3,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,3,7,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (1,4,5) 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (1,5,7) 8

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 1 7 2 3 5 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 2 5 0 3 4 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 2 5 0 4 7 8

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (0,3,5,8)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (0,4,7,9)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (0,5,7,8)

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (1,4,5,8)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (1,4,7,9)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (1,5,8,9)

def clause92 : Clause := [(relation92.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 39, 38],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[67, 58, 64, 62, 20],⟨areaIndex (0,2,5),true,(123189/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[63, 40, 0, 41, 3],⟨areaIndex (0,2,7),true,(215923/1000000)⟩⟩, .regular ⟨.polynomial 3,[46, 41, 45, 42, 4],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 40, 45, 44, 6],⟨areaIndex (2,4,9),true,(10377/100000)⟩⟩, .regular ⟨.polynomial 5,[64, 53, 63, 54, 25],⟨areaIndex (3,5,7),true,(8007/62500)⟩⟩,
   .regular ⟨.polynomial 6,[70, 45, 67, 52, 14],⟨areaIndex (0,4,7),true,(97219/1000000)⟩⟩, .regular ⟨.polynomial 7,[49, 29, 44, 38, 7],⟨areaIndex (3,5,8),true,(66397/500000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 30, 45, 35, 8],⟨areaIndex (4,5,8),true,(27639/200000)⟩⟩, .regular ⟨.polynomial 9,[55, 47, 54, 48, 8],⟨areaIndex (1,2,7),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 76, 48, 75, 6, 73, 12],⟨areaIndex (0,1,7),true,(53197/500000)⟩⟩, .regular ⟨.polynomial 11,[51, 69, 49, 71, 50, 70, 28],⟨areaIndex (4,5,7),true,(151349/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(151349/1000000)⟩, ⟨areaIndex (0,1,7),true,(53197/500000)⟩, ⟨areaIndex (1,2,7),true,(101837/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(27639/200000)⟩, ⟨areaIndex (3,5,8),true,(66397/500000)⟩, ⟨areaIndex (0,4,7),true,(97219/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(8007/62500)⟩, ⟨areaIndex (2,4,9),true,(10377/100000)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩,
   ⟨areaIndex (0,2,7),true,(215923/1000000)⟩, ⟨areaIndex (0,2,5),true,(123189/1000000)⟩, ⟨areaIndex (4,5,7),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 68, 36, 73, 49, 5, 23],⟨areaIndex (2,7,8),true,(121947/1000000)⟩⟩, .regular ⟨.polynomial 13,[50, 68, 35, 74, 49, 69, 24],⟨areaIndex (2,8,9),true,(30651/200000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 68, 49, 3, 61, 72, 19],⟨areaIndex (0,4,7),true,(25961/200000)⟩⟩, .regular ⟨.polynomial 15,[65, 68, 50, 77, 64, 71, 19],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 55, 70, 59, 74, 56, 32],⟨areaIndex (3,5,7),true,(70061/500000)⟩⟩, .regular ⟨.polynomial 17,[71, 12, 40, 78, 69, 56, 18],⟨areaIndex (0,7,9),true,(25983/200000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 76, 66],⟨areaIndex (0,1,3),true,(146197/500000)⟩⟩, .regular ⟨.polynomial 19,[75, 72, 10],⟨areaIndex (0,4,5),true,(64839/200000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 66, 59],⟨areaIndex (1,2,4),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 8, 51],⟨areaIndex (2,3,8),true,(325637/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[61, 9, 48],⟨areaIndex (2,4,8),true,(307947/1000000)⟩⟩, .regular ⟨.polynomial 23,[60, 10, 47],⟨areaIndex (2,5,7),true,(307947/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(307947/1000000)⟩, ⟨areaIndex (2,4,8),true,(307947/1000000)⟩, ⟨areaIndex (2,3,8),true,(325637/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(287837/1000000)⟩, ⟨areaIndex (0,4,5),true,(64839/200000)⟩, ⟨areaIndex (0,1,3),true,(146197/500000)⟩,
   ⟨areaIndex (0,7,9),true,(25983/200000)⟩, ⟨areaIndex (3,5,7),true,(70061/500000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩,
   ⟨areaIndex (0,4,7),true,(25961/200000)⟩, ⟨areaIndex (2,8,9),true,(30651/200000)⟩, ⟨areaIndex (2,7,8),true,(121947/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[61, 10, 46],⟨areaIndex (2,5,9),true,(67851/200000)⟩⟩, .regular ⟨.polynomial 25,[8, 54, 48],⟨areaIndex (3,5,9),true,(163061/500000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 51, 49],⟨areaIndex (4,5,9),true,(337349/1000000)⟩⟩, .regular ⟨.polynomial 27,[67],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(662651/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (4,5,9),false,(132149/200000)⟩⟩,
   .support 29 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [9, 36] ⟨areaIndex (1,2,3),true,(3669/31250)⟩, .regular ⟨.polynomial 30,[0],⟨areaIndex (1,2,5),true,(3669/31250)⟩⟩,
   .regular ⟨.polynomial 31,[12],⟨areaIndex (0,2,5),true,(64839/200000)⟩⟩, .regular ⟨.polynomial 32,[68],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 33,[74],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[55, 83, 93, 24, 98, 40],⟨areaIndex (1,5,7),false,(35859/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(35859/50000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(64839/200000)⟩, ⟨areaIndex (1,2,5),true,(3669/31250)⟩, ⟨areaIndex (1,2,3),true,(3669/31250)⟩,
   ⟨areaIndex (4,5,9),false,(132149/200000)⟩, ⟨areaIndex (2,5,9),false,(662651/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (4,5,9),true,(337349/1000000)⟩, ⟨areaIndex (3,5,9),true,(163061/500000)⟩, ⟨areaIndex (2,5,9),true,(67851/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[53, 32, 94, 33, 16, 76, 71],⟨areaIndex (4,5,7),true,(37581/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[54, 33, 95, 34, 93, 14, 70],⟨areaIndex (4,7,8),true,(58141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[49, 29, 91, 94, 104, 17, 6],⟨areaIndex (1,2,8),true,(59639/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[50, 30, 92, 95, 20, 89, 88],⟨areaIndex (1,3,8),true,(331127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[51, 31, 93, 96, 29, 86, 85],⟨areaIndex (1,7,8),true,(117679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[52, 32, 94, 97, 99, 75, 24],⟨areaIndex (3,7,8),true,(12331/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[48, 76, 88, 90, 104, 26, 98],⟨areaIndex (0,7,8),true,(95987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[48, 26, 88, 91, 94, 84, 18],⟨areaIndex (2,7,9),true,(116129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[49, 36, 88, 4, 95, 85, 19],⟨areaIndex (2,8,9),true,(175351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[9, 69, 4, 89, 95, 80, 79],⟨areaIndex (3,4,8),true,(117119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 29, 22, 42, 112, 27, 109],⟨areaIndex (0,1,7),true,(80349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 39, 84, 25, 90, 48],⟨areaIndex (2,4,8),false,(64997/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(64997/100000)⟩, ⟨areaIndex (0,1,7),true,(80349/500000)⟩, ⟨areaIndex (3,4,8),true,(117119/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(175351/1000000)⟩, ⟨areaIndex (2,7,9),true,(116129/1000000)⟩, ⟨areaIndex (0,7,8),true,(95987/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(12331/125000)⟩, ⟨areaIndex (1,7,8),true,(117679/1000000)⟩, ⟨areaIndex (1,3,8),true,(331127/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(59639/500000)⟩, ⟨areaIndex (4,7,8),true,(58141/500000)⟩, ⟨areaIndex (4,5,7),true,(37581/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[49, 11, 24, 87, 109, 15],⟨areaIndex (0,2,7),true,(258181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[50, 12, 25, 88, 50],⟨areaIndex (2,5,7),false,(18771/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 12, 37, 89, 91, 82, 78],⟨areaIndex (3,7,9),true,(119613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 75, 38, 88, 18, 105],⟨areaIndex (0,5,8),true,(9339/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[23, 74, 7, 89, 18, 93],⟨areaIndex (2,3,8),false,(319681/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[24, 75, 8, 90, 54, 48],⟨areaIndex (2,4,8),false,(619563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[25, 76, 9, 91, 96, 28],⟨areaIndex (3,5,8),true,(143169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[26, 77, 10, 92, 95, 28],⟨areaIndex (4,5,8),true,(28949/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[27, 78, 11, 93, 28, 26],⟨areaIndex (4,8,9),false,(259113/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 78, 82, 19, 36, 18, 108],⟨areaIndex (1,2,7),true,(3317/25000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 82],⟨areaIndex (1,3,5),true,(349249/500000)⟩⟩, .regular ⟨.polynomial 35,[17, 83],⟨areaIndex (2,3,5),true,(349249/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(349249/500000)⟩, ⟨areaIndex (1,3,5),true,(349249/500000)⟩, ⟨areaIndex (1,2,7),true,(3317/25000)⟩,
   ⟨areaIndex (4,8,9),false,(259113/500000)⟩, ⟨areaIndex (4,5,8),true,(28949/200000)⟩, ⟨areaIndex (3,5,8),true,(143169/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(619563/1000000)⟩, ⟨areaIndex (2,3,8),false,(319681/500000)⟩, ⟨areaIndex (0,5,8),true,(9339/100000)⟩,
   ⟨areaIndex (3,7,9),true,(119613/1000000)⟩, ⟨areaIndex (2,5,7),false,(18771/31250)⟩, ⟨areaIndex (0,2,7),true,(258181/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[22, 84],⟨areaIndex (2,4,5),true,(179033/250000)⟩⟩, .regular ⟨.polynomial 37,[14, 119, 109],⟨areaIndex (0,1,3),true,(173349/500000)⟩⟩,
   .regular ⟨.polynomial 38,[120, 44, 11],⟨areaIndex (0,3,9),true,(5352/15625)⟩⟩, .regular ⟨.polynomial 39,[119, 11, 7],⟨areaIndex (0,4,5),true,(66227/200000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 21, 88],⟨areaIndex (0,5,7),true,(282377/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 111, 104],⟨areaIndex (1,2,4),true,(7967/25000)⟩⟩,
   .regular ⟨.polynomial 42,[103, 21, 88],⟨areaIndex (2,5,9),true,(361351/1000000)⟩⟩, .regular ⟨.polynomial 43,[50, 16, 90],⟨areaIndex (3,5,9),true,(70547/200000)⟩⟩,
   .regular ⟨.polynomial 44,[26, 17, 89],⟨areaIndex (3,8,9),true,(311261/1000000)⟩⟩, .regular ⟨.polynomial 45,[32, 94, 92],⟨areaIndex (4,5,9),true,(74781/200000)⟩⟩,
   .regular ⟨.polynomial 46,[136, 9, 37, 4, 86],⟨areaIndex (1,2,5),true,(192739/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 112, 122, 114, 43],⟨areaIndex (1,2,3),true,(26569/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(26569/200000)⟩, ⟨areaIndex (1,2,5),true,(192739/1000000)⟩, ⟨areaIndex (4,5,9),true,(74781/200000)⟩,
   ⟨areaIndex (3,8,9),true,(311261/1000000)⟩, ⟨areaIndex (3,5,9),true,(70547/200000)⟩, ⟨areaIndex (2,5,9),true,(361351/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(7967/25000)⟩, ⟨areaIndex (0,5,7),true,(282377/1000000)⟩, ⟨areaIndex (0,4,5),true,(66227/200000)⟩,
   ⟨areaIndex (0,3,9),true,(5352/15625)⟩, ⟨areaIndex (0,1,3),true,(173349/500000)⟩, ⟨areaIndex (2,4,5),true,(179033/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 4,[115, 5, 113, 11, 38],⟨areaIndex (2,4,9),true,(120609/1000000)⟩⟩, .regular ⟨.polynomial 48,[1, 105, 123, 114, 38],⟨areaIndex (1,3,9),true,(7823/62500)⟩⟩,
   .regular ⟨.polynomial 49,[41, 98, 9, 111, 24],⟨areaIndex (0,5,8),true,(93913/1000000)⟩⟩, .regular ⟨.polynomial 50,[4, 20, 16, 112, 41],⟨areaIndex (1,5,8),true,(25511/250000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 8, 17, 9, 42],⟨areaIndex (1,5,9),true,(8831/25000)⟩⟩, .regular ⟨.polynomial 7,[17, 99, 114, 9, 48],⟨areaIndex (3,5,8),true,(29507/200000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 100, 115, 8, 49],⟨areaIndex (4,5,8),true,(152981/1000000)⟩⟩, .regular ⟨.polynomial 12,[55, 135, 103, 140, 116, 64, 90],⟨areaIndex (2,7,8),true,(129323/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[104, 123, 38, 19, 2, 119, 26],⟨areaIndex (3,5,7),true,(30789/200000)⟩⟩, .regular ⟨.polynomial 53,[19, 57, 129, 48, 139, 10, 47],⟨areaIndex (0,1,7),true,(42679/250000)⟩⟩,
   .regular ⟨.polynomial 54,[142, 119, 36, 49, 138, 22, 83],⟨areaIndex (0,3,8),true,(5267/40000)⟩⟩, .regular ⟨.polynomial 55,[0, 16, 14, 50, 20, 120, 49],⟨areaIndex (0,8,9),true,(198837/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(198837/1000000)⟩, ⟨areaIndex (0,3,8),true,(5267/40000)⟩, ⟨areaIndex (0,1,7),true,(42679/250000)⟩,
   ⟨areaIndex (3,5,7),true,(30789/200000)⟩, ⟨areaIndex (2,7,8),true,(129323/1000000)⟩, ⟨areaIndex (4,5,8),true,(152981/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(29507/200000)⟩, ⟨areaIndex (1,5,9),true,(8831/25000)⟩, ⟨areaIndex (1,5,8),true,(25511/250000)⟩,
   ⟨areaIndex (0,5,8),true,(93913/1000000)⟩, ⟨areaIndex (1,3,9),true,(7823/62500)⟩, ⟨areaIndex (2,4,9),true,(120609/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[44, 17, 15, 13, 10, 121, 50],⟨areaIndex (1,8,9),true,(210899/1000000)⟩⟩, .regular ⟨.polynomial 57,[24, 43, 61, 39, 124, 7, 32],⟨areaIndex (4,5,7),true,(188363/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 109, 125, 9, 132, 19, 56],⟨areaIndex (1,2,7),true,(145433/1000000)⟩⟩, .regular ⟨.polynomial 59,[130, 110, 121, 20, 126, 19, 57],⟨areaIndex (2,3,7),true,(4687/40000)⟩⟩,
   .regular ⟨.polynomial 60,[149, 111, 24, 44, 55, 113, 89],⟨areaIndex (0,7,9),true,(72731/500000)⟩⟩, .regular ⟨.polynomial 18,[7, 147, 137],⟨areaIndex (0,1,3),true,(89179/250000)⟩⟩,
   .regular ⟨.polynomial 19,[146, 15, 11],⟨areaIndex (0,4,5),true,(169947/500000)⟩⟩, .regular ⟨.polynomial 61,[16, 7, 113],⟨areaIndex (0,5,9),true,(1543/4000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 138, 131],⟨areaIndex (1,2,4),true,(331433/1000000)⟩⟩, .regular ⟨.polynomial 62,[17, 52, 117],⟨areaIndex (1,5,7),true,(312723/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 14, 52],⟨areaIndex (2,3,8),true,(172573/500000)⟩⟩, .regular ⟨.polynomial 22,[134, 15, 57],⟨areaIndex (2,4,8),true,(67721/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(67721/200000)⟩, ⟨areaIndex (2,3,8),true,(172573/500000)⟩, ⟨areaIndex (1,5,7),true,(312723/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(331433/1000000)⟩, ⟨areaIndex (0,5,9),true,(1543/4000)⟩, ⟨areaIndex (0,4,5),true,(169947/500000)⟩,
   ⟨areaIndex (0,1,3),true,(89179/250000)⟩, ⟨areaIndex (0,7,9),true,(72731/500000)⟩, ⟨areaIndex (2,3,7),true,(4687/40000)⟩,
   ⟨areaIndex (1,2,7),true,(145433/1000000)⟩, ⟨areaIndex (4,5,7),true,(188363/1000000)⟩, ⟨areaIndex (1,8,9),true,(210899/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[133, 16, 120],⟨areaIndex (2,5,7),true,(315323/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 46, 120],⟨areaIndex (3,5,9),true,(183279/500000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 123, 121],⟨areaIndex (4,5,9),true,(374363/1000000)⟩⟩, .regular ⟨.polynomial 27,[38],⟨areaIndex (2,4,9),false,(70967/250000)⟩⟩,
   .regular ⟨.polynomial 27,[27],⟨areaIndex (2,4,5),false,(879391/1000000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,5,9),false,(625637/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[35],⟨areaIndex (4,5,9),false,(638649/1000000)⟩⟩, .regular ⟨.polynomial 31,[12],⟨areaIndex (0,2,5),true,(169947/500000)⟩⟩,
   .regular ⟨.polynomial 33,[43],⟨areaIndex (2,3,4),false,(70967/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[122, 17, 163, 56, 161, 9, 59],⟨areaIndex (4,7,8),true,(15857/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[117, 27, 31, 162, 172, 13, 35],⟨areaIndex (1,2,8),true,(133813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[118, 28, 32, 163, 17, 157, 48],⟨areaIndex (1,3,8),true,(344603/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(344603/1000000)⟩, ⟨areaIndex (1,2,8),true,(133813/1000000)⟩, ⟨areaIndex (4,7,8),true,(15857/125000)⟩,
   ⟨areaIndex (2,3,4),false,(70967/250000)⟩, ⟨areaIndex (0,2,5),true,(169947/500000)⟩, ⟨areaIndex (4,5,9),false,(638649/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(625637/1000000)⟩, ⟨areaIndex (2,4,5),false,(879391/1000000)⟩, ⟨areaIndex (2,4,9),false,(70967/250000)⟩,
   ⟨areaIndex (4,5,9),true,(374363/1000000)⟩, ⟨areaIndex (3,5,9),true,(183279/500000)⟩, ⟨areaIndex (2,5,7),true,(315323/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[119, 29, 33, 164, 26, 154, 14],⟨areaIndex (1,7,8),true,(67329/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[120, 30, 34, 165, 167, 143, 28],⟨areaIndex (3,7,8),true,(6269/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[115, 29, 16, 158, 161, 151, 43],⟨areaIndex (2,7,9),true,(29551/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[116, 33, 35, 3, 162, 152, 44],⟨areaIndex (2,8,9),true,(23299/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[78, 31, 15, 24, 178, 22, 175],⟨areaIndex (0,1,7),true,(92341/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[79, 35, 150, 18, 42, 54],⟨areaIndex (1,5,8),true,(25743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[61, 4, 34, 26, 53, 149, 35],⟨areaIndex (4,5,7),true,(807/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[14, 0, 18, 154, 176, 11],⟨areaIndex (0,2,7),true,(132931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[62, 10, 36, 155, 157, 148, 47],⟨areaIndex (3,7,9),true,(62881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 139, 5, 154, 13, 25],⟨areaIndex (0,5,8),true,(21573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 140, 6, 155, 84, 159],⟨areaIndex (2,3,8),false,(77941/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 141, 7, 156, 18, 46],⟨areaIndex (2,4,8),false,(600023/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(600023/1000000)⟩, ⟨areaIndex (2,3,8),false,(77941/125000)⟩, ⟨areaIndex (0,5,8),true,(21573/200000)⟩,
   ⟨areaIndex (3,7,9),true,(62881/500000)⟩, ⟨areaIndex (0,2,7),true,(132931/500000)⟩, ⟨areaIndex (4,5,7),true,(807/4000)⟩,
   ⟨areaIndex (1,5,8),true,(25743/250000)⟩, ⟨areaIndex (0,1,7),true,(92341/500000)⟩, ⟨areaIndex (2,8,9),true,(23299/125000)⟩,
   ⟨areaIndex (2,7,9),true,(29551/250000)⟩, ⟨areaIndex (3,7,8),true,(6269/62500)⟩, ⟨areaIndex (1,7,8),true,(67329/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 142, 8, 157, 60, 22],⟨areaIndex (3,5,8),true,(79159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 143, 9, 158, 60, 22],⟨areaIndex (4,5,8),true,(1621/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[20, 144, 10, 159, 22, 19],⟨areaIndex (4,8,9),false,(245489/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 144, 148, 17, 30, 16, 174],⟨areaIndex (1,2,7),true,(72947/500000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 148],⟨areaIndex (1,3,5),true,(350077/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 149],⟨areaIndex (2,3,5),true,(350077/500000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 150],⟨areaIndex (2,4,5),true,(363353/500000)⟩⟩, .regular ⟨.polynomial 37,[14, 185, 175],⟨areaIndex (0,1,3),true,(185341/500000)⟩⟩,
   .regular ⟨.polynomial 63,[45, 10, 7],⟨areaIndex (0,3,5),true,(198929/500000)⟩⟩, .regular ⟨.polynomial 38,[187, 40, 12],⟨areaIndex (0,3,9),true,(5691/15625)⟩⟩,
   .regular ⟨.polynomial 39,[186, 12, 8],⟨areaIndex (0,4,5),true,(72593/200000)⟩⟩, .regular ⟨.polynomial 64,[13, 47, 153],⟨areaIndex (0,5,9),true,(199851/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(199851/500000)⟩, ⟨areaIndex (0,4,5),true,(72593/200000)⟩, ⟨areaIndex (0,3,9),true,(5691/15625)⟩,
   ⟨areaIndex (0,3,5),true,(198929/500000)⟩, ⟨areaIndex (0,1,3),true,(185341/500000)⟩, ⟨areaIndex (2,4,5),true,(363353/500000)⟩,
   ⟨areaIndex (2,3,5),true,(350077/500000)⟩, ⟨areaIndex (1,3,5),true,(350077/500000)⟩, ⟨areaIndex (1,2,7),true,(72947/500000)⟩,
   ⟨areaIndex (4,8,9),false,(245489/500000)⟩, ⟨areaIndex (4,5,8),true,(1621/10000)⟩, ⟨areaIndex (3,5,8),true,(79159/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 41,[8, 178, 171],⟨areaIndex (1,2,4),true,(165947/500000)⟩⟩, .regular ⟨.polynomial 65,[19, 48, 155],⟨areaIndex (1,5,9),true,(406871/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[173, 54, 28],⟨areaIndex (2,4,8),true,(349179/1000000)⟩⟩, .regular ⟨.polynomial 42,[172, 23, 157],⟨areaIndex (2,5,9),true,(46549/125000)⟩⟩,
   .regular ⟨.polynomial 43,[55, 19, 159],⟨areaIndex (3,5,9),true,(372707/1000000)⟩⟩, .regular ⟨.polynomial 44,[27, 20, 158],⟨areaIndex (3,8,9),true,(159533/500000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 163, 161],⟨areaIndex (4,5,9),true,(1551/4000)⟩⟩, .regular ⟨.polynomial 46,[205, 12, 35, 6, 155],⟨areaIndex (1,2,5),true,(12789/62500)⟩⟩,
   .regular ⟨.polynomial 47,[7, 181, 191, 183, 40],⟨areaIndex (1,2,3),true,(147531/1000000)⟩⟩, .regular ⟨.polynomial 4,[184, 5, 182, 14, 107],⟨areaIndex (2,4,9),true,(61567/500000)⟩⟩,
   .regular ⟨.polynomial 67,[14, 177, 13, 192, 147],⟨areaIndex (0,3,4),true,(146919/1000000)⟩⟩, .regular ⟨.polynomial 48,[2, 175, 193, 184, 38],⟨areaIndex (1,3,9),true,(69869/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(69869/500000)⟩, ⟨areaIndex (0,3,4),true,(146919/1000000)⟩, ⟨areaIndex (2,4,9),true,(61567/500000)⟩,
   ⟨areaIndex (1,2,3),true,(147531/1000000)⟩, ⟨areaIndex (1,2,5),true,(12789/62500)⟩, ⟨areaIndex (4,5,9),true,(1551/4000)⟩,
   ⟨areaIndex (3,8,9),true,(159533/500000)⟩, ⟨areaIndex (3,5,9),true,(372707/1000000)⟩, ⟨areaIndex (2,5,9),true,(46549/125000)⟩,
   ⟨areaIndex (2,4,8),true,(349179/1000000)⟩, ⟨areaIndex (1,5,9),true,(406871/1000000)⟩, ⟨areaIndex (1,2,4),true,(165947/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 68,[17, 176, 2, 179, 41],⟨areaIndex (2,3,4),true,(123753/1000000)⟩⟩, .regular ⟨.polynomial 69,[41, 167, 13, 182, 43],⟨areaIndex (0,5,8),true,(109939/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 25, 21, 183, 112],⟨areaIndex (1,5,8),true,(26877/250000)⟩⟩, .regular ⟨.polynomial 7,[21, 169, 184, 10, 45],⟨areaIndex (3,5,8),true,(159479/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 170, 185, 9, 46],⟨areaIndex (4,5,8),true,(82831/500000)⟩⟩, .regular ⟨.polynomial 52,[173, 4, 39, 22, 1, 188, 29],⟨areaIndex (3,5,7),true,(8269/50000)⟩⟩,
   .regular ⟨.polynomial 53,[22, 53, 198, 46, 208, 10, 116],⟨areaIndex (0,1,7),true,(92351/500000)⟩⟩, .regular ⟨.polynomial 54,[8, 188, 105, 47, 207, 25, 50],⟨areaIndex (0,3,8),true,(134849/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 16, 14, 48, 22, 189, 118],⟨areaIndex (0,8,9),true,(5307/25000)⟩⟩, .regular ⟨.polynomial 56,[45, 17, 15, 13, 9, 190, 119],⟨areaIndex (1,8,9),true,(56949/250000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 193, 18, 188, 195, 39, 120],⟨areaIndex (4,7,9),true,(19417/200000)⟩⟩, .regular ⟨.polynomial 58,[22, 178, 194, 21, 201, 19, 52],⟨areaIndex (1,2,7),true,(80903/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(80903/500000)⟩, ⟨areaIndex (4,7,9),true,(19417/200000)⟩, ⟨areaIndex (1,8,9),true,(56949/250000)⟩,
   ⟨areaIndex (0,8,9),true,(5307/25000)⟩, ⟨areaIndex (0,3,8),true,(134849/1000000)⟩, ⟨areaIndex (0,1,7),true,(92351/500000)⟩,
   ⟨areaIndex (3,5,7),true,(8269/50000)⟩, ⟨areaIndex (4,5,8),true,(82831/500000)⟩, ⟨areaIndex (3,5,8),true,(159479/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(26877/250000)⟩, ⟨areaIndex (0,5,8),true,(109939/1000000)⟩, ⟨areaIndex (2,3,4),true,(123753/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 59,[11, 179, 190, 20, 195, 19, 53],⟨areaIndex (2,3,7),true,(63261/500000)⟩⟩, .regular ⟨.polynomial 71,[196, 179, 51, 21, 22, 180, 54],⟨areaIndex (2,7,8),true,(69179/500000)⟩⟩,
   .regular ⟨.polynomial 60,[219, 181, 27, 47, 54, 3, 57],⟨areaIndex (0,7,9),true,(154123/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 217, 207],⟨areaIndex (0,1,3),true,(185351/500000)⟩⟩,
   .regular ⟨.polynomial 19,[216, 14, 11],⟨areaIndex (0,4,5),true,(368601/1000000)⟩⟩, .regular ⟨.polynomial 61,[15, 8, 183],⟨areaIndex (0,5,9),true,(415219/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 208, 201],⟨areaIndex (1,2,4),true,(173903/500000)⟩⟩, .regular ⟨.polynomial 62,[16, 54, 187],⟨areaIndex (1,5,7),true,(167583/500000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 6, 54],⟨areaIndex (2,3,8),true,(5706/15625)⟩⟩, .regular ⟨.polynomial 22,[204, 7, 59],⟨areaIndex (2,4,8),true,(179107/500000)⟩⟩,
   .regular ⟨.polynomial 23,[203, 8, 190],⟨areaIndex (2,5,7),true,(162179/500000)⟩⟩, .regular ⟨.polynomial 25,[17, 50, 190],⟨areaIndex (3,5,9),true,(192071/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(192071/500000)⟩, ⟨areaIndex (2,5,7),true,(162179/500000)⟩, ⟨areaIndex (2,4,8),true,(179107/500000)⟩,
   ⟨areaIndex (2,3,8),true,(5706/15625)⟩, ⟨areaIndex (1,5,7),true,(167583/500000)⟩, ⟨areaIndex (1,2,4),true,(173903/500000)⟩,
   ⟨areaIndex (0,5,9),true,(415219/1000000)⟩, ⟨areaIndex (0,4,5),true,(368601/1000000)⟩, ⟨areaIndex (0,1,3),true,(185351/500000)⟩,
   ⟨areaIndex (0,7,9),true,(154123/1000000)⟩, ⟨areaIndex (2,7,8),true,(69179/500000)⟩, ⟨areaIndex (2,3,7),true,(63261/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 26,[53, 13, 191],⟨areaIndex (4,5,9),true,(78367/200000)⟩⟩, .regular ⟨.polynomial 27,[42],⟨areaIndex (2,4,9),false,(136647/500000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(121633/200000)⟩⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (4,5,9),false,(78451/125000)⟩⟩,
   .regular ⟨.polynomial 31,[11],⟨areaIndex (0,2,5),true,(368601/1000000)⟩⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (2,4,5),false,(876247/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[47],⟨areaIndex (2,3,4),false,(136647/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[192, 18, 233, 59, 231, 9, 129],⟨areaIndex (4,7,8),true,(32299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[187, 27, 30, 232, 16, 226, 51],⟨areaIndex (1,3,8),true,(174529/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[188, 28, 31, 233, 26, 223, 13],⟨areaIndex (1,7,8),true,(35401/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[189, 29, 32, 234, 236, 212, 28],⟨areaIndex (3,7,8),true,(4067/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[184, 29, 15, 227, 230, 220, 43],⟨areaIndex (2,7,9),true,(119241/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(119241/1000000)⟩, ⟨areaIndex (3,7,8),true,(4067/40000)⟩, ⟨areaIndex (1,7,8),true,(35401/250000)⟩,
   ⟨areaIndex (1,3,8),true,(174529/500000)⟩, ⟨areaIndex (4,7,8),true,(32299/250000)⟩, ⟨areaIndex (2,3,4),false,(136647/500000)⟩,
   ⟨areaIndex (2,4,5),false,(876247/1000000)⟩, ⟨areaIndex (0,2,5),true,(368601/1000000)⟩, ⟨areaIndex (4,5,9),false,(78451/125000)⟩,
   ⟨areaIndex (2,5,9),false,(121633/200000)⟩, ⟨areaIndex (2,4,9),false,(136647/500000)⟩, ⟨areaIndex (4,5,9),true,(78367/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[185, 32, 33, 3, 231, 221, 44],⟨areaIndex (2,8,9),true,(47873/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[147, 31, 14, 24, 247, 21, 244],⟨areaIndex (0,1,7),true,(19231/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[148, 34, 219, 17, 42, 57],⟨areaIndex (1,5,8),true,(10777/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[64, 4, 25, 26, 56, 218, 34],⟨areaIndex (4,5,7),true,(105539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 0, 17, 223, 245, 11],⟨areaIndex (0,2,7),true,(138237/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[65, 9, 27, 224, 226, 217, 47],⟨areaIndex (3,7,9),true,(64019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 208, 5, 223, 13, 24],⟨areaIndex (0,5,8),true,(5993/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 209, 6, 224, 153, 228],⟨areaIndex (2,3,8),false,(76923/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 210, 7, 225, 14, 46],⟨areaIndex (2,4,8),false,(147357/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 211, 8, 226, 63, 21],⟨areaIndex (3,5,8),true,(165809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 212, 9, 227, 63, 21],⟨areaIndex (4,5,8),true,(85523/500000)⟩⟩, .regular ⟨.polynomial 34,[12, 215],⟨areaIndex (1,3,5),true,(28061/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(28061/40000)⟩, ⟨areaIndex (4,5,8),true,(85523/500000)⟩, ⟨areaIndex (3,5,8),true,(165809/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(147357/250000)⟩, ⟨areaIndex (2,3,8),false,(76923/125000)⟩, ⟨areaIndex (0,5,8),true,(5993/50000)⟩,
   ⟨areaIndex (3,7,9),true,(64019/500000)⟩, ⟨areaIndex (0,2,7),true,(138237/500000)⟩, ⟨areaIndex (4,5,7),true,(105539/500000)⟩,
   ⟨areaIndex (1,5,8),true,(10777/100000)⟩, ⟨areaIndex (0,1,7),true,(19231/100000)⟩, ⟨areaIndex (2,8,9),true,(47873/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[13, 216],⟨areaIndex (2,3,5),true,(28061/40000)⟩⟩, .regular ⟨.polynomial 36,[17, 217],⟨areaIndex (2,4,5),true,(364523/500000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 252, 242],⟨areaIndex (0,1,3),true,(37831/100000)⟩⟩, .regular ⟨.polynomial 63,[43, 8, 5],⟨areaIndex (0,3,5),true,(210259/500000)⟩⟩,
   .regular ⟨.polynomial 38,[254, 37, 10],⟨areaIndex (0,3,9),true,(375161/1000000)⟩⟩, .regular ⟨.polynomial 39,[253, 10, 6],⟨areaIndex (0,4,5),true,(191953/500000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 45, 220],⟨areaIndex (0,5,9),true,(21257/50000)⟩⟩, .regular ⟨.polynomial 65,[16, 45, 221],⟨areaIndex (1,5,9),true,(214283/500000)⟩⟩,
   .regular ⟨.polynomial 66,[239, 42, 24],⟨areaIndex (2,4,8),true,(180277/500000)⟩⟩, .regular ⟨.polynomial 42,[238, 20, 223],⟨areaIndex (2,5,9),true,(94373/250000)⟩⟩,
   .regular ⟨.polynomial 43,[52, 16, 225],⟨areaIndex (3,5,9),true,(193209/500000)⟩⟩, .regular ⟨.polynomial 44,[24, 17, 224],⟨areaIndex (3,8,9),true,(322713/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(322713/1000000)⟩, ⟨areaIndex (3,5,9),true,(193209/500000)⟩, ⟨areaIndex (2,5,9),true,(94373/250000)⟩,
   ⟨areaIndex (2,4,8),true,(180277/500000)⟩, ⟨areaIndex (1,5,9),true,(214283/500000)⟩, ⟨areaIndex (0,5,9),true,(21257/50000)⟩,
   ⟨areaIndex (0,4,5),true,(191953/500000)⟩, ⟨areaIndex (0,3,9),true,(375161/1000000)⟩, ⟨areaIndex (0,3,5),true,(210259/500000)⟩,
   ⟨areaIndex (0,1,3),true,(37831/100000)⟩, ⟨areaIndex (2,4,5),true,(364523/500000)⟩, ⟨areaIndex (2,3,5),true,(28061/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 45,[20, 49, 227],⟨areaIndex (4,5,9),true,(401163/1000000)⟩⟩, .regular ⟨.polynomial 46,[271, 11, 32, 42, 221],⟨areaIndex (1,2,5),true,(55583/250000)⟩⟩,
   .regular ⟨.polynomial 47,[43, 247, 257, 61, 36],⟨areaIndex (1,2,3),true,(40117/250000)⟩⟩, .regular ⟨.polynomial 4,[62, 5, 248, 13, 173],⟨areaIndex (2,4,9),true,(126259/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 243, 12, 258, 213],⟨areaIndex (0,3,4),true,(154021/1000000)⟩⟩, .regular ⟨.polynomial 48,[2, 241, 259, 250, 34],⟨areaIndex (1,3,9),true,(149547/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 242, 2, 245, 38],⟨areaIndex (2,3,4),true,(6337/50000)⟩⟩, .regular ⟨.polynomial 69,[38, 233, 12, 248, 40],⟨areaIndex (0,5,8),true,(60689/500000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 22, 20, 249, 178],⟨areaIndex (1,5,8),true,(1759/15625)⟩⟩, .regular ⟨.polynomial 7,[20, 235, 250, 10, 42],⟨areaIndex (3,5,8),true,(166367/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 236, 251, 9, 43],⟨areaIndex (4,5,8),true,(17283/100000)⟩⟩, .regular ⟨.polynomial 52,[239, 4, 36, 21, 1, 254, 26],⟨areaIndex (3,5,7),true,(34401/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(34401/200000)⟩, ⟨areaIndex (4,5,8),true,(17283/100000)⟩, ⟨areaIndex (3,5,8),true,(166367/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(1759/15625)⟩, ⟨areaIndex (0,5,8),true,(60689/500000)⟩, ⟨areaIndex (2,3,4),true,(6337/50000)⟩,
   ⟨areaIndex (1,3,9),true,(149547/1000000)⟩, ⟨areaIndex (0,3,4),true,(154021/1000000)⟩, ⟨areaIndex (2,4,9),true,(126259/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(40117/250000)⟩, ⟨areaIndex (1,2,5),true,(55583/250000)⟩, ⟨areaIndex (4,5,9),true,(401163/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[21, 49, 264, 43, 274, 10, 182],⟨areaIndex (0,1,7),true,(195881/1000000)⟩⟩, .regular ⟨.polynomial 54,[8, 254, 171, 44, 273, 24, 43],⟨areaIndex (0,3,8),true,(14007/100000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 16, 14, 45, 21, 255, 184],⟨areaIndex (0,8,9),true,(227913/1000000)⟩⟩, .regular ⟨.polynomial 56,[42, 17, 15, 13, 9, 256, 185],⟨areaIndex (1,8,9),true,(239717/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 259, 18, 254, 261, 36, 186],⟨areaIndex (4,7,9),true,(99971/1000000)⟩⟩, .regular ⟨.polynomial 58,[58, 244, 260, 21, 267, 19, 49],⟨areaIndex (1,2,7),true,(170981/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 245, 256, 20, 261, 19, 50],⟨areaIndex (2,3,7),true,(65989/500000)⟩⟩, .regular ⟨.polynomial 71,[262, 245, 47, 21, 22, 246, 51],⟨areaIndex (2,7,8),true,(36229/250000)⟩⟩,
   .regular ⟨.polynomial 60,[285, 247, 26, 44, 51, 3, 50],⟨areaIndex (0,7,9),true,(3247/20000)⟩⟩, .regular ⟨.polynomial 18,[8, 283, 273],⟨areaIndex (0,1,3),true,(381881/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[282, 14, 11],⟨areaIndex (0,4,5),true,(48401/125000)⟩⟩, .regular ⟨.polynomial 61,[15, 8, 249],⟨areaIndex (0,5,9),true,(442291/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(442291/1000000)⟩, ⟨areaIndex (0,4,5),true,(48401/125000)⟩, ⟨areaIndex (0,1,3),true,(381881/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(3247/20000)⟩, ⟨areaIndex (2,7,8),true,(36229/250000)⟩, ⟨areaIndex (2,3,7),true,(65989/500000)⟩,
   ⟨areaIndex (1,2,7),true,(170981/1000000)⟩, ⟨areaIndex (4,7,9),true,(99971/1000000)⟩, ⟨areaIndex (1,8,9),true,(239717/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(227913/1000000)⟩, ⟨areaIndex (0,3,8),true,(14007/100000)⟩, ⟨areaIndex (0,1,7),true,(195881/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 20,[6, 274, 267],⟨areaIndex (1,2,4),true,(356981/1000000)⟩⟩, .regular ⟨.polynomial 62,[16, 51, 253],⟨areaIndex (1,5,7),true,(17359/50000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 6, 51],⟨areaIndex (2,3,8),true,(378569/1000000)⟩⟩, .regular ⟨.polynomial 22,[270, 7, 55],⟨areaIndex (2,4,8),true,(45889/125000)⟩⟩,
   .regular ⟨.polynomial 23,[269, 8, 256],⟨areaIndex (2,5,7),true,(82729/250000)⟩⟩, .regular ⟨.polynomial 25,[17, 47, 256],⟨areaIndex (3,5,9),true,(393043/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[50, 13, 257],⟨areaIndex (4,5,9),true,(404049/1000000)⟩⟩, .regular ⟨.polynomial 27,[41],⟨areaIndex (2,4,9),false,(135477/500000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(595951/1000000)⟩⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (4,5,9),false,(155627/250000)⟩⟩,
   .regular ⟨.polynomial 31,[11],⟨areaIndex (0,2,5),true,(48401/125000)⟩⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (2,4,5),false,(43663/50000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(43663/50000)⟩, ⟨areaIndex (0,2,5),true,(48401/125000)⟩, ⟨areaIndex (4,5,9),false,(155627/250000)⟩,
   ⟨areaIndex (2,5,9),false,(595951/1000000)⟩, ⟨areaIndex (2,4,9),false,(135477/500000)⟩, ⟨areaIndex (4,5,9),true,(404049/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(393043/1000000)⟩, ⟨areaIndex (2,5,7),true,(82729/250000)⟩, ⟨areaIndex (2,4,8),true,(45889/125000)⟩,
   ⟨areaIndex (2,3,8),true,(378569/1000000)⟩, ⟨areaIndex (1,5,7),true,(17359/50000)⟩, ⟨areaIndex (1,2,4),true,(356981/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 33,[46],⟨areaIndex (2,3,4),false,(135477/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[258, 18, 299, 56, 297, 9, 195],⟨areaIndex (4,7,8),true,(65229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[253, 27, 30, 298, 16, 292, 50],⟨areaIndex (1,3,8),true,(352559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[254, 28, 31, 299, 26, 289, 13],⟨areaIndex (1,7,8),true,(73191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[255, 29, 32, 300, 302, 278, 28],⟨areaIndex (3,7,8),true,(102469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[250, 29, 15, 293, 296, 286, 43],⟨areaIndex (2,7,9),true,(2993/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[251, 32, 33, 3, 297, 287, 44],⟨areaIndex (2,8,9),true,(38859/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[213, 31, 14, 24, 313, 21, 310],⟨areaIndex (0,1,7),true,(198397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[214, 34, 285, 17, 42, 56],⟨areaIndex (1,5,8),true,(14089/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[61, 4, 25, 26, 55, 284, 34],⟨areaIndex (4,5,7),true,(21603/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 0, 17, 289, 311, 11],⟨areaIndex (0,2,7),true,(284217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[62, 9, 27, 290, 292, 283, 47],⟨areaIndex (3,7,9),true,(32311/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(32311/250000)⟩, ⟨areaIndex (0,2,7),true,(284217/1000000)⟩, ⟨areaIndex (4,5,7),true,(21603/100000)⟩,
   ⟨areaIndex (1,5,8),true,(14089/125000)⟩, ⟨areaIndex (0,1,7),true,(198397/1000000)⟩, ⟨areaIndex (2,8,9),true,(38859/200000)⟩,
   ⟨areaIndex (2,7,9),true,(2993/25000)⟩, ⟨areaIndex (3,7,8),true,(102469/1000000)⟩, ⟨areaIndex (1,7,8),true,(73191/500000)⟩,
   ⟨areaIndex (1,3,8),true,(352559/1000000)⟩, ⟨areaIndex (4,7,8),true,(65229/500000)⟩, ⟨areaIndex (2,3,4),false,(135477/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 274, 5, 289, 13, 24],⟨areaIndex (0,5,8),true,(25889/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 275, 6, 290, 219, 294],⟨areaIndex (2,3,8),false,(609407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 276, 7, 291, 14, 46],⟨areaIndex (2,4,8),false,(36313/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 277, 8, 292, 62, 21],⟨areaIndex (3,5,8),true,(17081/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 278, 9, 293, 62, 21],⟨areaIndex (4,5,8),true,(88411/500000)⟩⟩, .regular ⟨.polynomial 34,[12, 281],⟨areaIndex (1,3,5),true,(702319/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 282],⟨areaIndex (2,3,5),true,(702319/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 283],⟨areaIndex (2,4,5),true,(182577/250000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 318, 308],⟨areaIndex (0,1,3),true,(384397/1000000)⟩⟩, .regular ⟨.polynomial 63,[43, 8, 5],⟨areaIndex (0,3,5),true,(17613/40000)⟩⟩,
   .regular ⟨.polynomial 38,[320, 37, 10],⟨areaIndex (0,3,9),true,(192297/500000)⟩⟩, .regular ⟨.polynomial 39,[319, 10, 6],⟨areaIndex (0,4,5),true,(399267/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(399267/1000000)⟩, ⟨areaIndex (0,3,9),true,(192297/500000)⟩, ⟨areaIndex (0,3,5),true,(17613/40000)⟩,
   ⟨areaIndex (0,1,3),true,(384397/1000000)⟩, ⟨areaIndex (2,4,5),true,(182577/250000)⟩, ⟨areaIndex (2,3,5),true,(702319/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(702319/1000000)⟩, ⟨areaIndex (4,5,8),true,(88411/500000)⟩, ⟨areaIndex (3,5,8),true,(17081/100000)⟩,
   ⟨areaIndex (2,4,8),false,(36313/62500)⟩, ⟨areaIndex (2,3,8),false,(609407/1000000)⟩, ⟨areaIndex (0,5,8),true,(25889/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 64,[11, 45, 286],⟨areaIndex (0,5,9),true,(225179/500000)⟩⟩, .regular ⟨.polynomial 65,[16, 45, 287],⟨areaIndex (1,5,9),true,(445429/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[305, 42, 24],⟨areaIndex (2,4,8),true,(184187/500000)⟩⟩, .regular ⟨.polynomial 42,[304, 20, 289],⟨areaIndex (2,5,9),true,(76059/200000)⟩⟩,
   .regular ⟨.polynomial 43,[52, 16, 291],⟨areaIndex (3,5,9),true,(394249/1000000)⟩⟩, .regular ⟨.polynomial 44,[24, 17, 290],⟨areaIndex (3,8,9),true,(324713/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 49, 293],⟨areaIndex (4,5,9),true,(409001/1000000)⟩⟩, .regular ⟨.polynomial 46,[337, 11, 32, 42, 287],⟨areaIndex (1,2,5),true,(58459/250000)⟩⟩,
   .regular ⟨.polynomial 47,[43, 313, 323, 61, 36],⟨areaIndex (1,2,3),true,(41507/250000)⟩⟩, .regular ⟨.polynomial 4,[62, 5, 314, 13, 239],⟨areaIndex (2,4,9),true,(128023/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 309, 12, 324, 279],⟨areaIndex (0,3,4),true,(80087/500000)⟩⟩, .regular ⟨.polynomial 48,[2, 307, 325, 316, 34],⟨areaIndex (1,3,9),true,(152747/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(152747/1000000)⟩, ⟨areaIndex (0,3,4),true,(80087/500000)⟩, ⟨areaIndex (2,4,9),true,(128023/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(41507/250000)⟩, ⟨areaIndex (1,2,5),true,(58459/250000)⟩, ⟨areaIndex (4,5,9),true,(409001/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(324713/1000000)⟩, ⟨areaIndex (3,5,9),true,(394249/1000000)⟩, ⟨areaIndex (2,5,9),true,(76059/200000)⟩,
   ⟨areaIndex (2,4,8),true,(184187/500000)⟩, ⟨areaIndex (1,5,9),true,(445429/1000000)⟩, ⟨areaIndex (0,5,9),true,(225179/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 68,[16, 308, 2, 311, 38],⟨areaIndex (2,3,4),true,(12823/100000)⟩⟩, .regular ⟨.polynomial 69,[38, 299, 12, 314, 40],⟨areaIndex (0,5,8),true,(8169/62500)⟩⟩,
   .regular ⟨.polynomial 50,[6, 22, 20, 315, 244],⟨areaIndex (1,5,8),true,(116049/1000000)⟩⟩, .regular ⟨.polynomial 7,[20, 301, 316, 10, 42],⟨areaIndex (3,5,8),true,(85561/500000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 302, 317, 9, 43],⟨areaIndex (4,5,8),true,(2778/15625)⟩⟩, .regular ⟨.polynomial 53,[20, 48, 329, 42, 339, 9, 247],⟨areaIndex (0,1,7),true,(8157/40000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 319, 236, 43, 338, 23, 42],⟨areaIndex (0,3,8),true,(17973/125000)⟩⟩, .regular ⟨.polynomial 55,[0, 15, 13, 44, 20, 320, 249],⟨areaIndex (0,8,9),true,(47669/200000)⟩⟩,
   .regular ⟨.polynomial 56,[41, 16, 14, 12, 8, 321, 250],⟨areaIndex (1,8,9),true,(247201/1000000)⟩⟩, .regular ⟨.polynomial 72,[25, 343, 21, 62, 46, 319, 301],⟨areaIndex (3,5,7),true,(88831/500000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 325, 18, 320, 327, 36, 252],⟨areaIndex (4,7,9),true,(101569/1000000)⟩⟩, .regular ⟨.polynomial 58,[58, 310, 326, 21, 333, 19, 49],⟨areaIndex (1,2,7),true,(176691/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(176691/1000000)⟩, ⟨areaIndex (4,7,9),true,(101569/1000000)⟩, ⟨areaIndex (3,5,7),true,(88831/500000)⟩,
   ⟨areaIndex (1,8,9),true,(247201/1000000)⟩, ⟨areaIndex (0,8,9),true,(47669/200000)⟩, ⟨areaIndex (0,3,8),true,(17973/125000)⟩,
   ⟨areaIndex (0,1,7),true,(8157/40000)⟩, ⟨areaIndex (4,5,8),true,(2778/15625)⟩, ⟨areaIndex (3,5,8),true,(85561/500000)⟩,
   ⟨areaIndex (1,5,8),true,(116049/1000000)⟩, ⟨areaIndex (0,5,8),true,(8169/62500)⟩, ⟨areaIndex (2,3,4),true,(12823/100000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 59,[11, 311, 322, 20, 327, 19, 50],⟨areaIndex (2,3,7),true,(13487/100000)⟩⟩, .regular ⟨.polynomial 71,[328, 311, 47, 21, 22, 312, 51],⟨areaIndex (2,7,8),true,(1189/8000)⟩⟩,
   .regular ⟨.polynomial 60,[351, 313, 26, 44, 51, 3, 50],⟨areaIndex (0,7,9),true,(8403/50000)⟩⟩, .regular ⟨.polynomial 18,[9, 349, 339],⟨areaIndex (0,1,3),true,(15597/40000)⟩⟩,
   .regular ⟨.polynomial 19,[348, 14, 11],⟨areaIndex (0,4,5),true,(50187/125000)⟩⟩, .regular ⟨.polynomial 61,[15, 9, 315],⟨areaIndex (0,5,9),true,(462049/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 340, 333],⟨areaIndex (1,2,4),true,(362691/1000000)⟩⟩, .regular ⟨.polynomial 62,[16, 51, 319],⟨areaIndex (1,5,7),true,(355431/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 6, 51],⟨areaIndex (2,3,8),true,(96491/250000)⟩⟩, .regular ⟨.polynomial 22,[336, 7, 55],⟨areaIndex (2,4,8),true,(372083/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[335, 8, 322],⟨areaIndex (2,5,7),true,(2677/8000)⟩⟩, .regular ⟨.polynomial 25,[13, 47, 322],⟨areaIndex (3,5,9),true,(199953/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(199953/500000)⟩, ⟨areaIndex (2,5,7),true,(2677/8000)⟩, ⟨areaIndex (2,4,8),true,(372083/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(96491/250000)⟩, ⟨areaIndex (1,5,7),true,(355431/1000000)⟩, ⟨areaIndex (1,2,4),true,(362691/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(462049/1000000)⟩, ⟨areaIndex (0,4,5),true,(50187/125000)⟩, ⟨areaIndex (0,1,3),true,(15597/40000)⟩,
   ⟨areaIndex (0,7,9),true,(8403/50000)⟩, ⟨areaIndex (2,7,8),true,(1189/8000)⟩, ⟨areaIndex (2,3,7),true,(13487/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 26,[50, 13, 323],⟨areaIndex (4,5,9),true,(410599/1000000)⟩⟩, .regular ⟨.polynomial 27,[41],⟨areaIndex (2,4,9),false,(67423/250000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(589401/1000000)⟩⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (4,5,9),false,(123941/200000)⟩⟩,
   .regular ⟨.polynomial 31,[11],⟨areaIndex (0,2,5),true,(50187/125000)⟩⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (2,4,5),false,(87177/100000)⟩⟩,
   .regular ⟨.polynomial 33,[46],⟨areaIndex (2,3,4),false,(67423/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[324, 18, 365, 56, 363, 9, 261],⟨areaIndex (4,7,8),true,(65607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[319, 27, 30, 364, 16, 358, 50],⟨areaIndex (1,3,8),true,(88789/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[320, 28, 31, 365, 27, 355, 13],⟨areaIndex (1,7,8),true,(9367/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[321, 29, 32, 366, 368, 344, 24],⟨areaIndex (3,7,8),true,(103147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[316, 25, 15, 359, 362, 352, 43],⟨areaIndex (2,7,9),true,(119983/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(119983/1000000)⟩, ⟨areaIndex (3,7,8),true,(103147/1000000)⟩, ⟨areaIndex (1,7,8),true,(9367/62500)⟩,
   ⟨areaIndex (1,3,8),true,(88789/250000)⟩, ⟨areaIndex (4,7,8),true,(65607/500000)⟩, ⟨areaIndex (2,3,4),false,(67423/250000)⟩,
   ⟨areaIndex (2,4,5),false,(87177/100000)⟩, ⟨areaIndex (0,2,5),true,(50187/125000)⟩, ⟨areaIndex (4,5,9),false,(123941/200000)⟩,
   ⟨areaIndex (2,5,9),false,(589401/1000000)⟩, ⟨areaIndex (2,4,9),false,(67423/250000)⟩, ⟨areaIndex (4,5,9),true,(410599/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[317, 32, 33, 3, 363, 353, 44],⟨areaIndex (2,8,9),true,(196047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[279, 33, 350, 16, 41, 55],⟨areaIndex (1,5,8),true,(11613/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[60, 3, 24, 25, 54, 349, 33],⟨areaIndex (4,5,7),true,(43927/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[9, 0, 16, 354, 376, 10],⟨areaIndex (0,2,7),true,(57791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[61, 8, 26, 355, 357, 348, 46],⟨areaIndex (3,7,9),true,(130089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 339, 4, 354, 12, 23],⟨areaIndex (0,5,8),true,(2129/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[15, 340, 5, 355, 284, 359],⟨areaIndex (2,3,8),false,(6061/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[16, 341, 6, 356, 13, 45],⟨areaIndex (2,4,8),false,(288231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 342, 7, 357, 61, 20],⟨areaIndex (3,5,8),true,(173917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 343, 8, 358, 61, 20],⟨areaIndex (4,5,8),true,(9001/50000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 346],⟨areaIndex (1,3,5),true,(702997/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 347],⟨areaIndex (2,3,5),true,(702997/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(702997/1000000)⟩, ⟨areaIndex (1,3,5),true,(702997/1000000)⟩, ⟨areaIndex (4,5,8),true,(9001/50000)⟩,
   ⟨areaIndex (3,5,8),true,(173917/1000000)⟩, ⟨areaIndex (2,4,8),false,(288231/500000)⟩, ⟨areaIndex (2,3,8),false,(6061/10000)⟩,
   ⟨areaIndex (0,5,8),true,(2129/15625)⟩, ⟨areaIndex (3,7,9),true,(130089/1000000)⟩, ⟨areaIndex (0,2,7),true,(57791/200000)⟩,
   ⟨areaIndex (4,5,7),true,(43927/200000)⟩, ⟨areaIndex (1,5,8),true,(11613/100000)⟩, ⟨areaIndex (2,8,9),true,(196047/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 36,[16, 348],⟨areaIndex (2,4,5),true,(91383/125000)⟩⟩, .regular ⟨.polynomial 63,[42, 7, 4],⟨areaIndex (0,3,5),true,(453957/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[384, 35, 9],⟨areaIndex (0,3,9),true,(391149/1000000)⟩⟩, .regular ⟨.polynomial 39,[383, 9, 5],⟨areaIndex (0,4,5),true,(102319/250000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 44, 350],⟨areaIndex (0,5,9),true,(467601/1000000)⟩⟩, .regular ⟨.polynomial 65,[15, 44, 351],⟨areaIndex (1,5,9),true,(456331/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[369, 40, 22],⟨areaIndex (2,4,8),true,(372839/1000000)⟩⟩, .regular ⟨.polynomial 42,[368, 18, 353],⟨areaIndex (2,5,9),true,(382047/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[46, 15, 355],⟨areaIndex (3,5,9),true,(400751/1000000)⟩⟩, .regular ⟨.polynomial 44,[22, 16, 354],⟨areaIndex (3,8,9),true,(81559/250000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 47, 357],⟨areaIndex (4,5,9),true,(103551/250000)⟩⟩, .regular ⟨.polynomial 46,[401, 10, 30, 40, 351],⟨areaIndex (1,2,5),true,(121151/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(121151/500000)⟩, ⟨areaIndex (4,5,9),true,(103551/250000)⟩, ⟨areaIndex (3,8,9),true,(81559/250000)⟩,
   ⟨areaIndex (3,5,9),true,(400751/1000000)⟩, ⟨areaIndex (2,5,9),true,(382047/1000000)⟩, ⟨areaIndex (2,4,8),true,(372839/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(456331/1000000)⟩, ⟨areaIndex (0,5,9),true,(467601/1000000)⟩, ⟨areaIndex (0,4,5),true,(102319/250000)⟩,
   ⟨areaIndex (0,3,9),true,(391149/1000000)⟩, ⟨areaIndex (0,3,5),true,(453957/1000000)⟩, ⟨areaIndex (2,4,5),true,(91383/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 47,[41, 377, 387, 59, 34],⟨areaIndex (1,2,3),true,(21161/125000)⟩⟩, .regular ⟨.polynomial 4,[60, 5, 378, 12, 303],⟨areaIndex (2,4,9),true,(128973/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[46, 373, 12, 388, 343],⟨areaIndex (0,3,4),true,(82267/500000)⟩⟩, .regular ⟨.polynomial 48,[2, 371, 389, 380, 32],⟨areaIndex (1,3,9),true,(77293/500000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 372, 2, 375, 36],⟨areaIndex (2,3,4),true,(64533/500000)⟩⟩, .regular ⟨.polynomial 69,[36, 363, 12, 378, 38],⟨areaIndex (0,5,8),true,(34283/250000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 21, 19, 379, 308],⟨areaIndex (1,5,8),true,(118543/1000000)⟩⟩, .regular ⟨.polynomial 7,[19, 365, 380, 10, 40],⟨areaIndex (3,5,8),true,(174157/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 366, 381, 9, 41],⟨areaIndex (4,5,8),true,(45177/250000)⟩⟩, .regular ⟨.polynomial 53,[53, 46, 393, 40, 403, 9, 311],⟨areaIndex (0,1,7),true,(209869/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 383, 300, 41, 402, 22, 40],⟨areaIndex (0,3,8),true,(146487/1000000)⟩⟩, .regular ⟨.polynomial 55,[0, 15, 13, 42, 20, 384, 313],⟨areaIndex (0,8,9),true,(123111/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(123111/500000)⟩, ⟨areaIndex (0,3,8),true,(146487/1000000)⟩, ⟨areaIndex (0,1,7),true,(209869/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(45177/250000)⟩, ⟨areaIndex (3,5,8),true,(174157/1000000)⟩, ⟨areaIndex (1,5,8),true,(118543/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(34283/250000)⟩, ⟨areaIndex (2,3,4),true,(64533/500000)⟩, ⟨areaIndex (1,3,9),true,(77293/500000)⟩,
   ⟨areaIndex (0,3,4),true,(82267/500000)⟩, ⟨areaIndex (2,4,9),true,(128973/1000000)⟩, ⟨areaIndex (1,2,3),true,(21161/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 56,[39, 16, 14, 12, 8, 385, 314],⟨areaIndex (1,8,9),true,(126301/500000)⟩⟩, .regular ⟨.polynomial 72,[24, 407, 21, 60, 44, 383, 365],⟨areaIndex (3,5,7),true,(18209/100000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 389, 18, 384, 391, 35, 316],⟨areaIndex (4,7,9),true,(20557/200000)⟩⟩, .regular ⟨.polynomial 58,[56, 374, 390, 21, 397, 19, 47],⟨areaIndex (1,2,7),true,(90123/500000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 375, 386, 20, 391, 19, 48],⟨areaIndex (2,3,7),true,(34211/250000)⟩⟩, .regular ⟨.polynomial 71,[392, 375, 45, 21, 22, 376, 49],⟨areaIndex (2,7,8),true,(75401/500000)⟩⟩,
   .regular ⟨.polynomial 60,[415, 377, 26, 42, 49, 3, 48],⟨areaIndex (0,7,9),true,(17207/100000)⟩⟩, .regular ⟨.polynomial 18,[9, 413, 403],⟨areaIndex (0,1,3),true,(395869/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[412, 14, 11],⟨areaIndex (0,4,5),true,(10271/25000)⟩⟩, .regular ⟨.polynomial 61,[15, 9, 379],⟨areaIndex (0,5,9),true,(238177/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 404, 397],⟨areaIndex (1,2,4),true,(183123/500000)⟩⟩, .regular ⟨.polynomial 73,[364, 407, 9],⟨areaIndex (1,5,7),false,(715081/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(715081/1000000)⟩, ⟨areaIndex (1,2,4),true,(183123/500000)⟩, ⟨areaIndex (0,5,9),true,(238177/500000)⟩,
   ⟨areaIndex (0,4,5),true,(10271/25000)⟩, ⟨areaIndex (0,1,3),true,(395869/1000000)⟩, ⟨areaIndex (0,7,9),true,(17207/100000)⟩,
   ⟨areaIndex (2,7,8),true,(75401/500000)⟩, ⟨areaIndex (2,3,7),true,(34211/250000)⟩, ⟨areaIndex (1,2,7),true,(90123/500000)⟩,
   ⟨areaIndex (4,7,9),true,(20557/200000)⟩, ⟨areaIndex (3,5,7),true,(18209/100000)⟩, ⟨areaIndex (1,8,9),true,(126301/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 62,[17, 50, 384],⟨areaIndex (1,5,7),true,(72283/200000)⟩⟩, .regular ⟨.polynomial 21,[8, 7, 50],⟨areaIndex (2,3,8),true,(390793/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[401, 8, 54],⟨areaIndex (2,4,8),true,(46877/125000)⟩⟩, .regular ⟨.polynomial 23,[400, 9, 387],⟨areaIndex (2,5,7),true,(168401/500000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 47, 387],⟨areaIndex (3,5,9),true,(405179/1000000)⟩⟩, .regular ⟨.polynomial 26,[50, 14, 388],⟨areaIndex (4,5,9),true,(20771/50000)⟩⟩,
   .regular ⟨.polynomial 27,[41],⟨areaIndex (2,4,9),false,(33617/125000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(29229/50000)⟩⟩,
   .regular ⟨.polynomial 28,[36],⟨areaIndex (4,5,9),false,(617953/1000000)⟩⟩, .regular ⟨.polynomial 31,[12],⟨areaIndex (0,2,5),true,(10271/25000)⟩⟩,
   .regular ⟨.polynomial 33,[29],⟨areaIndex (2,4,5),false,(435467/500000)⟩⟩, .regular ⟨.polynomial 33,[46],⟨areaIndex (2,3,4),false,(33617/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(33617/125000)⟩, ⟨areaIndex (2,4,5),false,(435467/500000)⟩, ⟨areaIndex (0,2,5),true,(10271/25000)⟩,
   ⟨areaIndex (4,5,9),false,(617953/1000000)⟩, ⟨areaIndex (2,5,9),false,(29229/50000)⟩, ⟨areaIndex (2,4,9),false,(33617/125000)⟩,
   ⟨areaIndex (4,5,9),true,(20771/50000)⟩, ⟨areaIndex (3,5,9),true,(405179/1000000)⟩, ⟨areaIndex (2,5,7),true,(168401/500000)⟩,
   ⟨areaIndex (2,4,8),true,(46877/125000)⟩, ⟨areaIndex (2,3,8),true,(390793/1000000)⟩, ⟨areaIndex (1,5,7),true,(72283/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[389, 19, 430, 56, 428, 9, 326],⟨areaIndex (4,7,8),true,(8229/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[384, 28, 31, 429, 17, 423, 50],⟨areaIndex (1,3,8),true,(178519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[385, 29, 32, 430, 28, 420, 13],⟨areaIndex (1,7,8),true,(15239/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[386, 30, 33, 431, 433, 409, 25],⟨areaIndex (3,7,8),true,(51839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[381, 26, 15, 424, 427, 417, 44],⟨areaIndex (2,7,9),true,(30037/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[382, 33, 34, 3, 428, 418, 45],⟨areaIndex (2,8,9),true,(7889/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[18, 402, 3, 35, 428, 413, 412],⟨areaIndex (3,4,8),true,(11719/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[345, 35, 416, 17, 43, 56],⟨areaIndex (1,5,8),true,(118607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[61, 4, 26, 27, 55, 415, 35],⟨areaIndex (4,5,7),true,(55487/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 0, 17, 420, 442, 11],⟨areaIndex (0,2,7),true,(36479/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[62, 9, 28, 421, 423, 414, 48],⟨areaIndex (3,7,9),true,(130627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 405, 5, 420, 13, 25],⟨areaIndex (0,5,8),true,(70571/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(70571/500000)⟩, ⟨areaIndex (3,7,9),true,(130627/1000000)⟩, ⟨areaIndex (0,2,7),true,(36479/125000)⟩,
   ⟨areaIndex (4,5,7),true,(55487/250000)⟩, ⟨areaIndex (1,5,8),true,(118607/1000000)⟩, ⟨areaIndex (3,4,8),true,(11719/100000)⟩,
   ⟨areaIndex (2,8,9),true,(7889/40000)⟩, ⟨areaIndex (2,7,9),true,(30037/250000)⟩, ⟨areaIndex (3,7,8),true,(51839/500000)⟩,
   ⟨areaIndex (1,7,8),true,(15239/100000)⟩, ⟨areaIndex (1,3,8),true,(178519/500000)⟩, ⟨areaIndex (4,7,8),true,(8229/62500)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 406, 6, 421, 350, 425],⟨areaIndex (2,3,8),false,(603619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 407, 7, 422, 14, 47],⟨areaIndex (2,4,8),false,(114661/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 408, 8, 423, 62, 21],⟨areaIndex (3,5,8),true,(88149/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 409, 9, 424, 62, 21],⟨areaIndex (4,5,8),true,(22799/125000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 412],⟨areaIndex (1,3,5),true,(87941/125000)⟩⟩, .regular ⟨.polynomial 35,[13, 413],⟨areaIndex (2,3,5),true,(87941/125000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 414],⟨areaIndex (2,4,5),true,(365757/500000)⟩⟩, .regular ⟨.polynomial 63,[44, 7, 4],⟨areaIndex (0,3,5),true,(463927/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[450, 37, 9],⟨areaIndex (0,3,9),true,(395697/1000000)⟩⟩, .regular ⟨.polynomial 39,[449, 9, 5],⟨areaIndex (0,4,5),true,(208267/500000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 46, 416],⟨areaIndex (0,5,9),true,(120091/250000)⟩⟩, .regular ⟨.polynomial 65,[15, 46, 417],⟨areaIndex (1,5,9),true,(464209/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(464209/1000000)⟩, ⟨areaIndex (0,5,9),true,(120091/250000)⟩, ⟨areaIndex (0,4,5),true,(208267/500000)⟩,
   ⟨areaIndex (0,3,9),true,(395697/1000000)⟩, ⟨areaIndex (0,3,5),true,(463927/1000000)⟩, ⟨areaIndex (2,4,5),true,(365757/500000)⟩,
   ⟨areaIndex (2,3,5),true,(87941/125000)⟩, ⟨areaIndex (1,3,5),true,(87941/125000)⟩, ⟨areaIndex (4,5,8),true,(22799/125000)⟩,
   ⟨areaIndex (3,5,8),true,(88149/500000)⟩, ⟨areaIndex (2,4,8),false,(114661/200000)⟩, ⟨areaIndex (2,3,8),false,(603619/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 66,[435, 42, 23],⟨areaIndex (2,4,8),true,(187733/500000)⟩⟩, .regular ⟨.polynomial 42,[434, 19, 419],⟨areaIndex (2,5,9),true,(15329/40000)⟩⟩,
   .regular ⟨.polynomial 43,[48, 15, 421],⟨areaIndex (3,5,9),true,(405717/1000000)⟩⟩, .regular ⟨.polynomial 44,[23, 16, 420],⟨areaIndex (3,8,9),true,(65461/200000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 49, 423],⟨areaIndex (4,5,9),true,(417733/1000000)⟩⟩, .regular ⟨.polynomial 46,[467, 10, 31, 42, 417],⟨areaIndex (1,2,5),true,(4957/20000)⟩⟩,
   .regular ⟨.polynomial 47,[43, 443, 453, 61, 35],⟨areaIndex (1,2,3),true,(85641/500000)⟩⟩, .regular ⟨.polynomial 4,[62, 5, 444, 12, 369],⟨areaIndex (2,4,9),true,(129539/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[48, 439, 12, 454, 409],⟨areaIndex (0,3,4),true,(167901/1000000)⟩⟩, .regular ⟨.polynomial 48,[2, 437, 455, 446, 33],⟨areaIndex (1,3,9),true,(15571/100000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 438, 2, 441, 37],⟨areaIndex (2,3,4),true,(25917/200000)⟩⟩, .regular ⟨.polynomial 69,[37, 429, 12, 444, 39],⟨areaIndex (0,5,8),true,(7089/50000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(7089/50000)⟩, ⟨areaIndex (2,3,4),true,(25917/200000)⟩, ⟨areaIndex (1,3,9),true,(15571/100000)⟩,
   ⟨areaIndex (0,3,4),true,(167901/1000000)⟩, ⟨areaIndex (2,4,9),true,(129539/1000000)⟩, ⟨areaIndex (1,2,3),true,(85641/500000)⟩,
   ⟨areaIndex (1,2,5),true,(4957/20000)⟩, ⟨areaIndex (4,5,9),true,(417733/1000000)⟩, ⟨areaIndex (3,8,9),true,(65461/200000)⟩,
   ⟨areaIndex (3,5,9),true,(405717/1000000)⟩, ⟨areaIndex (2,5,9),true,(15329/40000)⟩, ⟨areaIndex (2,4,8),true,(187733/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 50,[6, 21, 19, 445, 374],⟨areaIndex (1,5,8),true,(15039/125000)⟩⟩, .regular ⟨.polynomial 7,[19, 431, 446, 10, 41],⟨areaIndex (3,5,8),true,(44117/250000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 432, 447, 9, 42],⟨areaIndex (4,5,8),true,(11427/62500)⟩⟩, .regular ⟨.polynomial 53,[55, 47, 459, 41, 469, 9, 377],⟨areaIndex (0,1,7),true,(214539/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 449, 33, 42, 468, 22, 41],⟨areaIndex (0,3,8),true,(74167/500000)⟩⟩, .regular ⟨.polynomial 55,[0, 15, 13, 43, 20, 450, 379],⟨areaIndex (0,8,9),true,(50301/200000)⟩⟩,
   .regular ⟨.polynomial 56,[40, 16, 14, 12, 8, 451, 380],⟨areaIndex (1,8,9),true,(256261/1000000)⟩⟩, .regular ⟨.polynomial 72,[24, 473, 21, 62, 45, 449, 431],⟨areaIndex (3,5,7),true,(185167/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 455, 18, 450, 457, 35, 382],⟨areaIndex (4,7,9),true,(25913/250000)⟩⟩, .regular ⟨.polynomial 58,[58, 440, 456, 21, 463, 19, 48],⟨areaIndex (1,2,7),true,(36531/200000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 441, 452, 20, 457, 19, 49],⟨areaIndex (2,3,7),true,(27647/200000)⟩⟩, .regular ⟨.polynomial 71,[458, 441, 46, 21, 22, 442, 50],⟨areaIndex (2,7,8),true,(76077/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(76077/500000)⟩, ⟨areaIndex (2,3,7),true,(27647/200000)⟩, ⟨areaIndex (1,2,7),true,(36531/200000)⟩,
   ⟨areaIndex (4,7,9),true,(25913/250000)⟩, ⟨areaIndex (3,5,7),true,(185167/1000000)⟩, ⟨areaIndex (1,8,9),true,(256261/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(50301/200000)⟩, ⟨areaIndex (0,3,8),true,(74167/500000)⟩, ⟨areaIndex (0,1,7),true,(214539/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(11427/62500)⟩, ⟨areaIndex (3,5,8),true,(44117/250000)⟩, ⟨areaIndex (1,5,8),true,(15039/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 60,[481, 443, 26, 43, 50, 3, 49],⟨areaIndex (0,7,9),true,(87413/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 479, 469],⟨areaIndex (0,1,3),true,(400539/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[478, 14, 11],⟨areaIndex (0,4,5),true,(104403/250000)⟩⟩, .regular ⟨.polynomial 61,[15, 9, 445],⟨areaIndex (0,5,9),true,(97257/200000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 470, 463],⟨areaIndex (1,2,4),true,(73731/200000)⟩⟩, .regular ⟨.polynomial 73,[430, 473, 9],⟨areaIndex (1,5,7),false,(178001/250000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 51, 450],⟨areaIndex (1,5,7),true,(182851/500000)⟩⟩, .regular ⟨.polynomial 21,[8, 7, 51],⟨areaIndex (2,3,8),true,(394067/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[467, 8, 55],⟨areaIndex (2,4,8),true,(188409/500000)⟩⟩, .regular ⟨.polynomial 23,[466, 9, 453],⟨areaIndex (2,5,7),true,(169077/500000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 47, 453],⟨areaIndex (3,5,9),true,(204397/500000)⟩⟩, .regular ⟨.polynomial 26,[50, 14, 454],⟨areaIndex (4,5,9),true,(2093/5000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(2093/5000)⟩, ⟨areaIndex (3,5,9),true,(204397/500000)⟩, ⟨areaIndex (2,5,7),true,(169077/500000)⟩,
   ⟨areaIndex (2,4,8),true,(188409/500000)⟩, ⟨areaIndex (2,3,8),true,(394067/1000000)⟩, ⟨areaIndex (1,5,7),true,(182851/500000)⟩,
   ⟨areaIndex (1,5,7),false,(178001/250000)⟩, ⟨areaIndex (1,2,4),true,(73731/200000)⟩, ⟨areaIndex (0,5,9),true,(97257/200000)⟩,
   ⟨areaIndex (0,4,5),true,(104403/250000)⟩, ⟨areaIndex (0,1,3),true,(400539/1000000)⟩, ⟨areaIndex (0,7,9),true,(87413/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 27,[41],⟨areaIndex (2,4,9),false,(134243/500000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(2907/5000)⟩⟩,
   .regular ⟨.polynomial 28,[36],⟨areaIndex (4,5,9),false,(24671/40000)⟩⟩, .regular ⟨.polynomial 31,[12],⟨areaIndex (0,2,5),true,(104403/250000)⟩⟩,
   .regular ⟨.polynomial 33,[29],⟨areaIndex (2,4,5),false,(174083/200000)⟩⟩, .regular ⟨.polynomial 33,[46],⟨areaIndex (2,3,4),false,(134243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[455, 19, 496, 56, 494, 9, 59],⟨areaIndex (4,7,8),true,(32991/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[450, 28, 31, 495, 17, 489, 50],⟨areaIndex (1,3,8),true,(179261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[451, 29, 32, 496, 28, 486, 13],⟨areaIndex (1,7,8),true,(38581/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[452, 30, 33, 497, 499, 475, 25],⟨areaIndex (3,7,8),true,(104047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[447, 26, 15, 490, 493, 483, 44],⟨areaIndex (2,7,9),true,(60129/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[448, 33, 34, 3, 494, 484, 45],⟨areaIndex (2,8,9),true,(49521/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(49521/250000)⟩, ⟨areaIndex (2,7,9),true,(60129/500000)⟩, ⟨areaIndex (3,7,8),true,(104047/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(38581/250000)⟩, ⟨areaIndex (1,3,8),true,(179261/500000)⟩, ⟨areaIndex (4,7,8),true,(32991/250000)⟩,
   ⟨areaIndex (2,3,4),false,(134243/500000)⟩, ⟨areaIndex (2,4,5),false,(174083/200000)⟩, ⟨areaIndex (0,2,5),true,(104403/250000)⟩,
   ⟨areaIndex (4,5,9),false,(24671/40000)⟩, ⟨areaIndex (2,5,9),false,(2907/5000)⟩, ⟨areaIndex (2,4,9),false,(134243/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[18, 468, 3, 35, 494, 479, 478],⟨areaIndex (3,4,8),true,(58647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[411, 35, 482, 17, 43, 56],⟨areaIndex (1,5,8),true,(120359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[61, 4, 26, 27, 55, 481, 35],⟨areaIndex (4,5,7),true,(111817/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 0, 17, 486, 508, 11],⟨areaIndex (0,2,7),true,(146863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[62, 9, 28, 487, 489, 480, 48],⟨areaIndex (3,7,9),true,(2047/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 471, 5, 486, 13, 25],⟨areaIndex (0,5,8),true,(72293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 472, 6, 487, 416, 491],⟨areaIndex (2,3,8),false,(601959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 473, 7, 488, 14, 47],⟨areaIndex (2,4,8),false,(285617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 474, 8, 489, 62, 21],⟨areaIndex (3,5,8),true,(7117/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 475, 9, 490, 62, 21],⟨areaIndex (4,5,8),true,(18397/100000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 478],⟨areaIndex (1,3,5),true,(703897/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 479],⟨areaIndex (2,3,5),true,(703897/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(703897/1000000)⟩, ⟨areaIndex (1,3,5),true,(703897/1000000)⟩, ⟨areaIndex (4,5,8),true,(18397/100000)⟩,
   ⟨areaIndex (3,5,8),true,(7117/40000)⟩, ⟨areaIndex (2,4,8),false,(285617/500000)⟩, ⟨areaIndex (2,3,8),false,(601959/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(72293/500000)⟩, ⟨areaIndex (3,7,9),true,(2047/15625)⟩, ⟨areaIndex (0,2,7),true,(146863/500000)⟩,
   ⟨areaIndex (4,5,7),true,(111817/500000)⟩, ⟨areaIndex (1,5,8),true,(120359/1000000)⟩, ⟨areaIndex (3,4,8),true,(58647/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 36,[17, 480],⟨areaIndex (2,4,5),true,(365907/500000)⟩⟩, .regular ⟨.polynomial 63,[44, 7, 4],⟨areaIndex (0,3,5),true,(94169/200000)⟩⟩,
   .regular ⟨.polynomial 38,[516, 37, 9],⟨areaIndex (0,3,9),true,(199417/500000)⟩⟩, .regular ⟨.polynomial 39,[515, 9, 5],⟨areaIndex (0,4,5),true,(105389/250000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 46, 482],⟨areaIndex (0,5,9),true,(489091/1000000)⟩⟩, .regular ⟨.polynomial 65,[15, 46, 483],⟨areaIndex (1,5,9),true,(23481/50000)⟩⟩,
   .regular ⟨.polynomial 66,[501, 42, 23],⟨areaIndex (2,4,8),true,(188559/500000)⟩⟩, .regular ⟨.polynomial 42,[500, 19, 485],⟨areaIndex (2,5,9),true,(96021/250000)⟩⟩,
   .regular ⟨.polynomial 43,[48, 15, 487],⟨areaIndex (3,5,9),true,(16367/40000)⟩⟩, .regular ⟨.polynomial 44,[23, 16, 486],⟨areaIndex (3,8,9),true,(65611/200000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 49, 489],⟨areaIndex (4,5,9),true,(210143/500000)⟩⟩, .regular ⟨.polynomial 46,[533, 10, 31, 42, 483],⟨areaIndex (1,2,5),true,(62959/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(62959/250000)⟩, ⟨areaIndex (4,5,9),true,(210143/500000)⟩, ⟨areaIndex (3,8,9),true,(65611/200000)⟩,
   ⟨areaIndex (3,5,9),true,(16367/40000)⟩, ⟨areaIndex (2,5,9),true,(96021/250000)⟩, ⟨areaIndex (2,4,8),true,(188559/500000)⟩,
   ⟨areaIndex (1,5,9),true,(23481/50000)⟩, ⟨areaIndex (0,5,9),true,(489091/1000000)⟩, ⟨areaIndex (0,4,5),true,(105389/250000)⟩,
   ⟨areaIndex (0,3,9),true,(199417/500000)⟩, ⟨areaIndex (0,3,5),true,(94169/200000)⟩, ⟨areaIndex (2,4,5),true,(365907/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 47,[43, 509, 519, 61, 35],⟨areaIndex (1,2,3),true,(172583/1000000)⟩⟩, .regular ⟨.polynomial 4,[62, 5, 510, 12, 435],⟨areaIndex (2,4,9),true,(16239/125000)⟩⟩,
   .regular ⟨.polynomial 67,[48, 505, 12, 520, 475],⟨areaIndex (0,3,4),true,(170289/1000000)⟩⟩, .regular ⟨.polynomial 48,[2, 503, 521, 512, 33],⟨areaIndex (1,3,9),true,(78211/500000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 504, 2, 507, 37],⟨areaIndex (2,3,4),true,(64967/500000)⟩⟩, .regular ⟨.polynomial 69,[37, 495, 12, 510, 39],⟨areaIndex (0,5,8),true,(29007/200000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 21, 19, 511, 440],⟨areaIndex (1,5,8),true,(121577/1000000)⟩⟩, .regular ⟨.polynomial 7,[19, 497, 512, 10, 41],⟨areaIndex (3,5,8),true,(35609/200000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 498, 513, 9, 42],⟨areaIndex (4,5,8),true,(5759/31250)⟩⟩, .regular ⟨.polynomial 53,[55, 47, 525, 41, 535, 9, 443],⟨areaIndex (0,1,7),true,(108987/500000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 515, 33, 42, 534, 22, 41],⟨areaIndex (0,3,8),true,(74839/500000)⟩⟩, .regular ⟨.polynomial 55,[0, 15, 13, 43, 20, 516, 445],⟨areaIndex (0,8,9),true,(10213/40000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(10213/40000)⟩, ⟨areaIndex (0,3,8),true,(74839/500000)⟩, ⟨areaIndex (0,1,7),true,(108987/500000)⟩,
   ⟨areaIndex (4,5,8),true,(5759/31250)⟩, ⟨areaIndex (3,5,8),true,(35609/200000)⟩, ⟨areaIndex (1,5,8),true,(121577/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(29007/200000)⟩, ⟨areaIndex (2,3,4),true,(64967/500000)⟩, ⟨areaIndex (1,3,9),true,(78211/500000)⟩,
   ⟨areaIndex (0,3,4),true,(170289/1000000)⟩, ⟨areaIndex (2,4,9),true,(16239/125000)⟩, ⟨areaIndex (1,2,3),true,(172583/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 56,[40, 16, 14, 12, 8, 517, 446],⟨areaIndex (1,8,9),true,(64737/250000)⟩⟩, .regular ⟨.polynomial 72,[24, 539, 21, 62, 45, 515, 497],⟨areaIndex (3,5,7),true,(187357/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 521, 18, 516, 523, 35, 448],⟨areaIndex (4,7,9),true,(104267/1000000)⟩⟩, .regular ⟨.polynomial 58,[58, 506, 522, 21, 529, 19, 48],⟨areaIndex (1,2,7),true,(23039/125000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 507, 518, 20, 523, 19, 49],⟨areaIndex (2,3,7),true,(139203/1000000)⟩⟩, .regular ⟨.polynomial 71,[524, 507, 46, 21, 22, 508, 50],⟨areaIndex (2,7,8),true,(19133/125000)⟩⟩,
   .regular ⟨.polynomial 60,[547, 509, 26, 43, 50, 3, 49],⟨areaIndex (0,7,9),true,(88389/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 545, 535],⟨areaIndex (0,1,3),true,(201987/500000)⟩⟩,
   .regular ⟨.polynomial 19,[544, 14, 11],⟨areaIndex (0,4,5),true,(422323/1000000)⟩⟩, .regular ⟨.polynomial 61,[15, 9, 511],⟨areaIndex (0,5,9),true,(6167/12500)⟩⟩,
   .regular ⟨.polynomial 20,[6, 536, 529],⟨areaIndex (1,2,4),true,(46289/125000)⟩⟩, .regular ⟨.polynomial 73,[496, 539, 9],⟨areaIndex (1,5,7),false,(354907/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(354907/500000)⟩, ⟨areaIndex (1,2,4),true,(46289/125000)⟩, ⟨areaIndex (0,5,9),true,(6167/12500)⟩,
   ⟨areaIndex (0,4,5),true,(422323/1000000)⟩, ⟨areaIndex (0,1,3),true,(201987/500000)⟩, ⟨areaIndex (0,7,9),true,(88389/500000)⟩,
   ⟨areaIndex (2,7,8),true,(19133/125000)⟩, ⟨areaIndex (2,3,7),true,(139203/1000000)⟩, ⟨areaIndex (1,2,7),true,(23039/125000)⟩,
   ⟨areaIndex (4,7,9),true,(104267/1000000)⟩, ⟨areaIndex (3,5,7),true,(187357/1000000)⟩, ⟨areaIndex (1,8,9),true,(64737/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 62,[17, 51, 516],⟨areaIndex (1,5,7),true,(368901/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 7, 51],⟨areaIndex (2,3,8),true,(198157/500000)⟩⟩,
   .regular ⟨.polynomial 22,[533, 8, 55],⟨areaIndex (2,4,8),true,(94507/250000)⟩⟩, .regular ⟨.polynomial 23,[532, 9, 519],⟨areaIndex (2,5,7),true,(42383/125000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 47, 519],⟨areaIndex (3,5,9),true,(82273/200000)⟩⟩, .regular ⟨.polynomial 26,[50, 14, 520],⟨areaIndex (4,5,9),true,(420901/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[41],⟨areaIndex (2,4,9),false,(134093/500000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(579099/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[36],⟨areaIndex (4,5,9),false,(153979/250000)⟩⟩, .regular ⟨.polynomial 31,[12],⟨areaIndex (0,2,5),true,(422323/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[29],⟨areaIndex (2,4,5),false,(435033/500000)⟩⟩, .regular ⟨.polynomial 33,[46],⟨areaIndex (2,3,4),false,(134093/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(134093/500000)⟩, ⟨areaIndex (2,4,5),false,(435033/500000)⟩, ⟨areaIndex (0,2,5),true,(422323/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(153979/250000)⟩, ⟨areaIndex (2,5,9),false,(579099/1000000)⟩, ⟨areaIndex (2,4,9),false,(134093/500000)⟩,
   ⟨areaIndex (4,5,9),true,(420901/1000000)⟩, ⟨areaIndex (3,5,9),true,(82273/200000)⟩, ⟨areaIndex (2,5,7),true,(42383/125000)⟩,
   ⟨areaIndex (2,4,8),true,(94507/250000)⟩, ⟨areaIndex (2,3,8),true,(198157/500000)⟩, ⟨areaIndex (1,5,7),true,(368901/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[521, 19, 562, 56, 560, 9, 59],⟨areaIndex (4,7,8),true,(16523/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[516, 28, 31, 561, 17, 555, 50],⟨areaIndex (1,3,8),true,(35961/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[517, 29, 32, 562, 28, 552, 13],⟨areaIndex (1,7,8),true,(19469/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[518, 30, 33, 563, 565, 541, 25],⟨areaIndex (3,7,8),true,(104309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[513, 26, 15, 556, 559, 549, 44],⟨areaIndex (2,7,9),true,(120339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[514, 33, 34, 3, 560, 550, 45],⟨areaIndex (2,8,9),true,(39743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[18, 534, 3, 35, 560, 545, 544],⟨areaIndex (3,4,8),true,(117369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[477, 35, 548, 17, 43, 56],⟨areaIndex (1,5,8),true,(12161/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[61, 4, 26, 27, 55, 547, 35],⟨areaIndex (4,5,7),true,(44961/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 0, 17, 552, 574, 11],⟨areaIndex (0,2,7),true,(147509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[62, 9, 28, 553, 555, 546, 48],⟨areaIndex (3,7,9),true,(32817/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 537, 5, 552, 13, 25],⟨areaIndex (0,5,8),true,(147053/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(147053/1000000)⟩, ⟨areaIndex (3,7,9),true,(32817/250000)⟩, ⟨areaIndex (0,2,7),true,(147509/500000)⟩,
   ⟨areaIndex (4,5,7),true,(44961/200000)⟩, ⟨areaIndex (1,5,8),true,(12161/100000)⟩, ⟨areaIndex (3,4,8),true,(117369/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(39743/200000)⟩, ⟨areaIndex (2,7,9),true,(120339/1000000)⟩, ⟨areaIndex (3,7,8),true,(104309/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(19469/125000)⟩, ⟨areaIndex (1,3,8),true,(35961/100000)⟩, ⟨areaIndex (4,7,8),true,(16523/125000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 538, 6, 553, 482, 557],⟨areaIndex (2,3,8),false,(600747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 539, 7, 554, 14, 47],⟨areaIndex (2,4,8),false,(142437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 540, 8, 555, 62, 21],⟨areaIndex (3,5,8),true,(5597/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 541, 9, 556, 62, 21],⟨areaIndex (4,5,8),true,(185119/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 544],⟨areaIndex (1,3,5),true,(704159/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 545],⟨areaIndex (2,3,5),true,(704159/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 546],⟨areaIndex (2,4,5),true,(366017/500000)⟩⟩, .regular ⟨.polynomial 74,[9, 581, 38],⟨areaIndex (0,2,3),true,(527221/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[45, 8, 5],⟨areaIndex (0,3,5),true,(95167/200000)⟩⟩, .regular ⟨.polynomial 38,[583, 38, 10],⟨areaIndex (0,3,9),true,(200523/500000)⟩⟩,
   .regular ⟨.polynomial 39,[582, 10, 6],⟨areaIndex (0,4,5),true,(106293/250000)⟩⟩, .regular ⟨.polynomial 64,[11, 47, 549],⟨areaIndex (0,5,9),true,(247689/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(247689/500000)⟩, ⟨areaIndex (0,4,5),true,(106293/250000)⟩, ⟨areaIndex (0,3,9),true,(200523/500000)⟩,
   ⟨areaIndex (0,3,5),true,(95167/200000)⟩, ⟨areaIndex (0,2,3),true,(527221/1000000)⟩, ⟨areaIndex (2,4,5),true,(366017/500000)⟩,
   ⟨areaIndex (2,3,5),true,(704159/1000000)⟩, ⟨areaIndex (1,3,5),true,(704159/1000000)⟩, ⟨areaIndex (4,5,8),true,(185119/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(5597/31250)⟩, ⟨areaIndex (2,4,8),false,(142437/250000)⟩, ⟨areaIndex (2,3,8),false,(600747/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 65,[16, 47, 550],⟨areaIndex (1,5,9),true,(236779/500000)⟩⟩, .regular ⟨.polynomial 66,[568, 43, 24],⟨areaIndex (2,4,8),true,(47281/125000)⟩⟩,
   .regular ⟨.polynomial 42,[567, 20, 552],⟨areaIndex (2,5,9),true,(76943/200000)⟩⟩, .regular ⟨.polynomial 43,[49, 16, 554],⟨areaIndex (3,5,9),true,(3293/8000)⟩⟩,
   .regular ⟨.polynomial 44,[24, 17, 553],⟨areaIndex (3,8,9),true,(328577/1000000)⟩⟩, .regular ⟨.polynomial 45,[20, 50, 556],⟨areaIndex (4,5,9),true,(52759/125000)⟩⟩,
   .regular ⟨.polynomial 46,[600, 11, 32, 43, 550],⟨areaIndex (1,2,5),true,(254623/1000000)⟩⟩, .regular ⟨.polynomial 47,[44, 576, 586, 62, 36],⟨areaIndex (1,2,3),true,(5421/31250)⟩⟩,
   .regular ⟨.polynomial 4,[63, 5, 577, 13, 502],⟨areaIndex (2,4,9),true,(32543/250000)⟩⟩, .regular ⟨.polynomial 67,[49, 572, 12, 587, 542],⟨areaIndex (0,3,4),true,(86009/500000)⟩⟩,
   .regular ⟨.polynomial 48,[2, 570, 588, 579, 34],⟨areaIndex (1,3,9),true,(31381/200000)⟩⟩, .regular ⟨.polynomial 68,[16, 571, 2, 574, 38],⟨areaIndex (2,3,4),true,(32547/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(32547/250000)⟩, ⟨areaIndex (1,3,9),true,(31381/200000)⟩, ⟨areaIndex (0,3,4),true,(86009/500000)⟩,
   ⟨areaIndex (2,4,9),true,(32543/250000)⟩, ⟨areaIndex (1,2,3),true,(5421/31250)⟩, ⟨areaIndex (1,2,5),true,(254623/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(52759/125000)⟩, ⟨areaIndex (3,8,9),true,(328577/1000000)⟩, ⟨areaIndex (3,5,9),true,(3293/8000)⟩,
   ⟨areaIndex (2,5,9),true,(76943/200000)⟩, ⟨areaIndex (2,4,8),true,(47281/125000)⟩, ⟨areaIndex (1,5,9),true,(236779/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 69,[38, 562, 12, 577, 40],⟨areaIndex (0,5,8),true,(147377/1000000)⟩⟩, .regular ⟨.polynomial 50,[6, 22, 20, 578, 507],⟨areaIndex (1,5,8),true,(122481/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 564, 579, 10, 42],⟨areaIndex (3,5,8),true,(44797/250000)⟩⟩, .regular ⟨.polynomial 8,[20, 565, 580, 9, 43],⟨areaIndex (4,5,8),true,(92671/500000)⟩⟩,
   .regular ⟨.polynomial 53,[56, 48, 592, 42, 602, 9, 510],⟨areaIndex (0,1,7),true,(55107/250000)⟩⟩, .regular ⟨.polynomial 54,[7, 582, 34, 43, 601, 23, 42],⟨areaIndex (0,3,8),true,(150623/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 15, 13, 44, 20, 583, 512],⟨areaIndex (0,8,9),true,(64501/250000)⟩⟩, .regular ⟨.polynomial 56,[41, 16, 14, 12, 8, 584, 513],⟨areaIndex (1,8,9),true,(260863/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[25, 606, 21, 63, 46, 582, 564],⟨areaIndex (3,5,7),true,(188911/1000000)⟩⟩, .regular ⟨.polynomial 70,[17, 588, 18, 583, 590, 36, 515],⟨areaIndex (4,7,9),true,(104703/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[62, 6, 29, 606, 613, 39, 563],⟨areaIndex (1,4,8),true,(171877/1000000)⟩⟩, .regular ⟨.polynomial 58,[60, 574, 590, 22, 597, 20, 50],⟨areaIndex (1,2,7),true,(185509/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(185509/1000000)⟩, ⟨areaIndex (1,4,8),true,(171877/1000000)⟩, ⟨areaIndex (4,7,9),true,(104703/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(188911/1000000)⟩, ⟨areaIndex (1,8,9),true,(260863/1000000)⟩, ⟨areaIndex (0,8,9),true,(64501/250000)⟩,
   ⟨areaIndex (0,3,8),true,(150623/1000000)⟩, ⟨areaIndex (0,1,7),true,(55107/250000)⟩, ⟨areaIndex (4,5,8),true,(92671/500000)⟩,
   ⟨areaIndex (3,5,8),true,(44797/250000)⟩, ⟨areaIndex (1,5,8),true,(122481/1000000)⟩, ⟨areaIndex (0,5,8),true,(147377/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 59,[12, 575, 586, 21, 591, 20, 51],⟨areaIndex (2,3,7),true,(1399/10000)⟩⟩, .regular ⟨.polynomial 71,[592, 575, 48, 22, 23, 576, 52],⟨areaIndex (2,7,8),true,(153721/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[30, 577, 29, 45, 52, 39, 520],⟨areaIndex (0,7,9),true,(178313/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 613, 603],⟨areaIndex (0,1,3),true,(101607/250000)⟩⟩,
   .regular ⟨.polynomial 77,[42, 614, 3],⟨areaIndex (0,2,3),true,(263959/500000)⟩⟩, .regular ⟨.polynomial 78,[615, 2, 42],⟨areaIndex (0,3,9),true,(402581/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[614, 17, 14],⟨areaIndex (0,4,5),true,(425719/1000000)⟩⟩, .regular ⟨.polynomial 61,[18, 12, 581],⟨areaIndex (0,5,9),true,(498381/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 606, 599],⟨areaIndex (1,2,4),true,(371509/1000000)⟩⟩, .regular ⟨.polynomial 73,[566, 609, 12],⟨areaIndex (1,5,7),false,(35413/50000)⟩⟩,
   .regular ⟨.polynomial 62,[20, 55, 586],⟨areaIndex (1,5,7),true,(371233/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 9, 55],⟨areaIndex (2,3,8),true,(39793/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(39793/100000)⟩, ⟨areaIndex (1,5,7),true,(371233/1000000)⟩, ⟨areaIndex (1,5,7),false,(35413/50000)⟩,
   ⟨areaIndex (1,2,4),true,(371509/1000000)⟩, ⟨areaIndex (0,5,9),true,(498381/1000000)⟩, ⟨areaIndex (0,4,5),true,(425719/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(402581/1000000)⟩, ⟨areaIndex (0,2,3),true,(263959/500000)⟩, ⟨areaIndex (0,1,3),true,(101607/250000)⟩,
   ⟨areaIndex (0,7,9),true,(178313/1000000)⟩, ⟨areaIndex (2,7,8),true,(153721/1000000)⟩, ⟨areaIndex (2,3,7),true,(1399/10000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 22,[603, 10, 59],⟨areaIndex (2,4,8),true,(75781/200000)⟩⟩, .regular ⟨.polynomial 23,[602, 11, 589],⟨areaIndex (2,5,7),true,(339721/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[17, 51, 589],⟨areaIndex (3,5,9),true,(413179/1000000)⟩⟩, .regular ⟨.polynomial 26,[54, 17, 590],⟨areaIndex (4,5,9),true,(105627/250000)⟩⟩,
   .regular ⟨.polynomial 27,[45],⟨areaIndex (2,4,9),false,(133983/500000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(144373/250000)⟩⟩,
   .regular ⟨.polynomial 28,[39],⟨areaIndex (4,5,9),false,(123057/200000)⟩⟩, .regular ⟨.polynomial 31,[12],⟨areaIndex (0,2,5),true,(425719/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[32],⟨areaIndex (2,4,5),false,(217453/250000)⟩⟩, .regular ⟨.polynomial 33,[50],⟨areaIndex (2,3,4),false,(133983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[591, 21, 632, 60, 630, 9, 63],⟨areaIndex (4,7,8),true,(66171/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[586, 31, 34, 631, 19, 625, 54],⟨areaIndex (1,3,8),true,(180199/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(180199/500000)⟩, ⟨areaIndex (4,7,8),true,(66171/500000)⟩, ⟨areaIndex (2,3,4),false,(133983/500000)⟩,
   ⟨areaIndex (2,4,5),false,(217453/250000)⟩, ⟨areaIndex (0,2,5),true,(425719/1000000)⟩, ⟨areaIndex (4,5,9),false,(123057/200000)⟩,
   ⟨areaIndex (2,5,9),false,(144373/250000)⟩, ⟨areaIndex (2,4,9),false,(133983/500000)⟩, ⟨areaIndex (4,5,9),true,(105627/250000)⟩,
   ⟨areaIndex (3,5,9),true,(413179/1000000)⟩, ⟨areaIndex (2,5,7),true,(339721/1000000)⟩, ⟨areaIndex (2,4,8),true,(75781/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[587, 32, 35, 632, 31, 622, 13],⟨areaIndex (1,7,8),true,(156787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[588, 33, 36, 633, 635, 611, 28],⟨areaIndex (3,7,8),true,(20899/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[583, 29, 15, 626, 629, 619, 47],⟨areaIndex (2,7,9),true,(60199/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[584, 36, 37, 3, 630, 620, 48],⟨areaIndex (2,8,9),true,(199177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[18, 604, 3, 38, 630, 615, 614],⟨areaIndex (3,4,8),true,(117423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[547, 38, 618, 17, 46, 60],⟨areaIndex (1,5,8),true,(24501/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[65, 4, 28, 29, 59, 617, 38],⟨areaIndex (4,5,7),true,(225659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 0, 17, 622, 644, 11],⟨areaIndex (0,2,7),true,(18497/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[66, 9, 30, 623, 625, 616, 51],⟨areaIndex (3,7,9),true,(131453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[15, 607, 5, 622, 28, 598, 27],⟨areaIndex (0,3,8),false,(111703/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 608, 6, 623, 14, 26],⟨areaIndex (0,5,8),true,(74409/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[17, 609, 7, 624, 51, 592, 48],⟨areaIndex (1,3,8),false,(12361/20000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(12361/20000)⟩, ⟨areaIndex (0,5,8),true,(74409/500000)⟩, ⟨areaIndex (0,3,8),false,(111703/250000)⟩,
   ⟨areaIndex (3,7,9),true,(131453/1000000)⟩, ⟨areaIndex (0,2,7),true,(18497/62500)⟩, ⟨areaIndex (4,5,7),true,(225659/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(24501/200000)⟩, ⟨areaIndex (3,4,8),true,(117423/1000000)⟩, ⟨areaIndex (2,8,9),true,(199177/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(60199/500000)⟩, ⟨areaIndex (3,7,8),true,(20899/200000)⟩, ⟨areaIndex (1,7,8),true,(156787/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[18, 610, 8, 625, 554, 629],⟨areaIndex (2,3,8),false,(119979/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[19, 611, 9, 626, 16, 52],⟨areaIndex (2,4,8),false,(284349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[20, 612, 10, 627, 68, 23],⟨areaIndex (3,5,8),true,(179937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[21, 613, 11, 628, 68, 23],⟨areaIndex (4,5,8),true,(23241/125000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 616],⟨areaIndex (1,3,5),true,(140869/200000)⟩⟩, .regular ⟨.polynomial 35,[15, 617],⟨areaIndex (2,3,5),true,(140869/200000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 618],⟨areaIndex (2,4,5),true,(22881/31250)⟩⟩, .regular ⟨.polynomial 74,[11, 653, 42],⟨areaIndex (0,2,3),true,(132213/250000)⟩⟩,
   .regular ⟨.polynomial 63,[50, 9, 5],⟨areaIndex (0,3,5),true,(239689/500000)⟩⟩, .regular ⟨.polynomial 39,[653, 10, 5],⟨areaIndex (0,4,5),true,(213873/500000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 51, 620],⟨areaIndex (0,5,9),true,(249911/500000)⟩⟩, .regular ⟨.polynomial 79,[48, 17, 7],⟨areaIndex (1,4,5),true,(48031/100000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(48031/100000)⟩, ⟨areaIndex (0,5,9),true,(249911/500000)⟩, ⟨areaIndex (0,4,5),true,(213873/500000)⟩,
   ⟨areaIndex (0,3,5),true,(239689/500000)⟩, ⟨areaIndex (0,2,3),true,(132213/250000)⟩, ⟨areaIndex (2,4,5),true,(22881/31250)⟩,
   ⟨areaIndex (2,3,5),true,(140869/200000)⟩, ⟨areaIndex (1,3,5),true,(140869/200000)⟩, ⟨areaIndex (4,5,8),true,(23241/125000)⟩,
   ⟨areaIndex (3,5,8),true,(179937/1000000)⟩, ⟨areaIndex (2,4,8),false,(284349/500000)⟩, ⟨areaIndex (2,3,8),false,(119979/200000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 80,[18, 23, 624],⟨areaIndex (1,5,7),true,(93073/250000)⟩⟩, .regular ⟨.polynomial 65,[19, 53, 623],⟨areaIndex (1,5,9),true,(29773/62500)⟩⟩,
   .regular ⟨.polynomial 66,[641, 48, 27],⟨areaIndex (2,4,8),true,(379063/1000000)⟩⟩, .regular ⟨.polynomial 42,[640, 23, 625],⟨areaIndex (2,5,9),true,(385177/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[55, 19, 627],⟨areaIndex (3,5,9),true,(103341/250000)⟩⟩, .regular ⟨.polynomial 44,[27, 20, 626],⟨areaIndex (3,8,9),true,(82237/250000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 56, 629],⟨areaIndex (4,5,9),true,(211681/500000)⟩⟩, .regular ⟨.polynomial 81,[51, 7, 670, 657, 612],⟨areaIndex (0,1,4),true,(223353/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[674, 13, 36, 47, 624],⟨areaIndex (1,2,5),true,(64161/250000)⟩⟩, .regular ⟨.polynomial 82,[675, 5, 37, 660, 616],⟨areaIndex (0,2,9),true,(24299/250000)⟩⟩,
   .regular ⟨.polynomial 47,[49, 651, 661, 70, 41],⟨areaIndex (1,2,3),true,(87059/500000)⟩⟩, .regular ⟨.polynomial 4,[71, 7, 652, 16, 577],⟨areaIndex (2,4,9),true,(130363/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(130363/1000000)⟩, ⟨areaIndex (1,2,3),true,(87059/500000)⟩, ⟨areaIndex (0,2,9),true,(24299/250000)⟩,
   ⟨areaIndex (1,2,5),true,(64161/250000)⟩, ⟨areaIndex (0,1,4),true,(223353/1000000)⟩, ⟨areaIndex (4,5,9),true,(211681/500000)⟩,
   ⟨areaIndex (3,8,9),true,(82237/250000)⟩, ⟨areaIndex (3,5,9),true,(103341/250000)⟩, ⟨areaIndex (2,5,9),true,(385177/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(379063/1000000)⟩, ⟨areaIndex (1,5,9),true,(29773/62500)⟩, ⟨areaIndex (1,5,7),true,(93073/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 4,[578, 43, 72, 8, 17],⟨areaIndex (2,3,9),false,(8233/31250)⟩⟩, .regular ⟨.polynomial 67,[57, 648, 16, 663, 618],⟨areaIndex (0,3,4),true,(173247/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[3, 646, 664, 655, 40],⟨areaIndex (1,3,9),true,(78629/500000)⟩⟩, .regular ⟨.polynomial 68,[20, 647, 3, 650, 44],⟨areaIndex (2,3,4),true,(65187/500000)⟩⟩,
   .regular ⟨.polynomial 68,[42, 45, 4, 651, 21],⟨areaIndex (3,4,9),false,(208623/1000000)⟩⟩, .regular ⟨.polynomial 69,[45, 639, 18, 654, 47],⟨areaIndex (0,5,8),true,(2981/20000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 27, 25, 655, 584],⟨areaIndex (1,5,8),true,(24627/200000)⟩⟩, .regular ⟨.polynomial 83,[585, 48, 15, 654, 24],⟨areaIndex (3,5,9),false,(713259/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[26, 642, 657, 15, 50],⟨areaIndex (3,5,8),true,(179997/1000000)⟩⟩, .regular ⟨.polynomial 8,[26, 643, 658, 14, 51],⟨areaIndex (4,5,8),true,(186091/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[17, 70, 18, 670, 663, 21, 588],⟨areaIndex (1,7,9),true,(162213/1000000)⟩⟩, .regular ⟨.polynomial 53,[67, 57, 671, 51, 681, 14, 589],⟨areaIndex (0,1,7),true,(55549/250000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(55549/250000)⟩, ⟨areaIndex (1,7,9),true,(162213/1000000)⟩, ⟨areaIndex (4,5,8),true,(186091/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(179997/1000000)⟩, ⟨areaIndex (3,5,9),false,(713259/1000000)⟩, ⟨areaIndex (1,5,8),true,(24627/200000)⟩,
   ⟨areaIndex (0,5,8),true,(2981/20000)⟩, ⟨areaIndex (3,4,9),false,(208623/1000000)⟩, ⟨areaIndex (2,3,4),true,(65187/500000)⟩,
   ⟨areaIndex (1,3,9),true,(78629/500000)⟩, ⟨areaIndex (0,3,4),true,(173247/1000000)⟩, ⟨areaIndex (2,3,9),false,(8233/31250)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 85,[10, 58, 658, 52, 682, 29, 590],⟨areaIndex (0,4,7),true,(183617/1000000)⟩⟩, .regular ⟨.polynomial 54,[11, 662, 44, 53, 681, 31, 52],⟨areaIndex (0,3,8),true,(151303/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[1, 663, 51, 54, 682, 60, 53],⟨areaIndex (0,7,8),true,(15091/125000)⟩⟩, .regular ⟨.polynomial 56,[51, 23, 21, 18, 12, 664, 593],⟨areaIndex (1,8,9),true,(131127/500000)⟩⟩,
   .regular ⟨.polynomial 72,[33, 686, 30, 75, 56, 662, 644],⟨areaIndex (3,5,7),true,(190031/1000000)⟩⟩, .regular ⟨.polynomial 70,[24, 668, 25, 663, 670, 46, 595],⟨areaIndex (4,7,9),true,(105017/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[74, 8, 37, 686, 693, 49, 643],⟨areaIndex (1,4,8),true,(34553/200000)⟩⟩, .regular ⟨.polynomial 58,[70, 654, 670, 29, 677, 27, 60],⟨areaIndex (1,2,7),true,(1491/8000)⟩⟩,
   .regular ⟨.polynomial 59,[16, 655, 666, 28, 671, 27, 61],⟨areaIndex (2,3,7),true,(28081/200000)⟩⟩, .regular ⟨.polynomial 71,[672, 655, 58, 29, 30, 656, 62],⟨areaIndex (2,7,8),true,(771/5000)⟩⟩,
   .regular ⟨.polynomial 76,[38, 657, 37, 55, 62, 49, 600],⟨areaIndex (0,7,9),true,(4489/25000)⟩⟩, .regular ⟨.polynomial 18,[11, 693, 683],⟨areaIndex (0,1,3),true,(102049/250000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(102049/250000)⟩, ⟨areaIndex (0,7,9),true,(4489/25000)⟩, ⟨areaIndex (2,7,8),true,(771/5000)⟩,
   ⟨areaIndex (2,3,7),true,(28081/200000)⟩, ⟨areaIndex (1,2,7),true,(1491/8000)⟩, ⟨areaIndex (1,4,8),true,(34553/200000)⟩,
   ⟨areaIndex (4,7,9),true,(105017/1000000)⟩, ⟨areaIndex (3,5,7),true,(190031/1000000)⟩, ⟨areaIndex (1,8,9),true,(131127/500000)⟩,
   ⟨areaIndex (0,7,8),true,(15091/125000)⟩, ⟨areaIndex (0,3,8),true,(151303/1000000)⟩, ⟨areaIndex (0,4,7),true,(183617/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 77,[52, 694, 3],⟨areaIndex (0,2,3),true,(529357/1000000)⟩⟩, .regular ⟨.polynomial 87,[11, 19, 16],⟨areaIndex (0,3,5),true,(9607/20000)⟩⟩,
   .regular ⟨.polynomial 78,[696, 3, 53],⟨areaIndex (0,3,9),true,(404013/1000000)⟩⟩, .regular ⟨.polynomial 19,[695, 21, 17],⟨areaIndex (0,4,5),true,(428141/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[15, 5, 10],⟨areaIndex (0,4,9),true,(234097/500000)⟩⟩, .regular ⟨.polynomial 89,[23, 14, 665],⟨areaIndex (0,5,7),true,(181389/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 688, 681],⟨areaIndex (1,2,4),true,(2979/8000)⟩⟩, .regular ⟨.polynomial 73,[648, 691, 14],⟨areaIndex (1,5,7),false,(35357/50000)⟩⟩,
   .regular ⟨.polynomial 90,[13, 25, 22],⟨areaIndex (1,4,5),true,(481991/1000000)⟩⟩, .regular ⟨.polynomial 91,[691, 22, 15],⟨areaIndex (1,4,9),true,(36023/100000)⟩⟩,
   .regular ⟨.polynomial 62,[27, 69, 670],⟨areaIndex (1,5,7),true,(186461/500000)⟩⟩, .regular ⟨.polynomial 92,[28, 19, 669],⟨areaIndex (1,5,9),true,(478389/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(478389/1000000)⟩, ⟨areaIndex (1,5,7),true,(186461/500000)⟩, ⟨areaIndex (1,4,9),true,(36023/100000)⟩,
   ⟨areaIndex (1,4,5),true,(481991/1000000)⟩, ⟨areaIndex (1,5,7),false,(35357/50000)⟩, ⟨areaIndex (1,2,4),true,(2979/8000)⟩,
   ⟨areaIndex (0,5,7),true,(181389/500000)⟩, ⟨areaIndex (0,4,9),true,(234097/500000)⟩, ⟨areaIndex (0,4,5),true,(428141/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(404013/1000000)⟩, ⟨areaIndex (0,3,5),true,(9607/20000)⟩, ⟨areaIndex (0,2,3),true,(529357/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 21,[15, 14, 70],⟨areaIndex (2,3,8),true,(3991/10000)⟩⟩, .regular ⟨.polynomial 22,[688, 15, 74],⟨areaIndex (2,4,8),true,(189771/500000)⟩⟩,
   .regular ⟨.polynomial 23,[687, 16, 674],⟨areaIndex (2,5,7),true,(1701/5000)⟩⟩, .regular ⟨.polynomial 25,[22, 66, 674],⟨areaIndex (3,5,9),true,(103621/250000)⟩⟩,
   .regular ⟨.polynomial 26,[69, 22, 675],⟨areaIndex (4,5,9),true,(105919/250000)⟩⟩, .regular ⟨.polynomial 27,[58],⟨areaIndex (2,4,9),false,(8369/31250)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(144081/250000)⟩⟩, .regular ⟨.polynomial 28,[51],⟨areaIndex (4,5,9),false,(614823/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16],⟨areaIndex (0,2,5),true,(428141/1000000)⟩⟩, .regular ⟨.polynomial 32,[63],⟨areaIndex (3,4,5),false,(59131/200000)⟩⟩,
   .regular ⟨.polynomial 33,[42],⟨areaIndex (2,4,5),false,(434813/500000)⟩⟩, .regular ⟨.polynomial 33,[64],⟨areaIndex (2,3,4),false,(8369/31250)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(8369/31250)⟩, ⟨areaIndex (2,4,5),false,(434813/500000)⟩, ⟨areaIndex (3,4,5),false,(59131/200000)⟩,
   ⟨areaIndex (0,2,5),true,(428141/1000000)⟩, ⟨areaIndex (4,5,9),false,(614823/1000000)⟩, ⟨areaIndex (2,5,9),false,(144081/250000)⟩,
   ⟨areaIndex (2,4,9),false,(8369/31250)⟩, ⟨areaIndex (4,5,9),true,(105919/250000)⟩, ⟨areaIndex (3,5,9),true,(103621/250000)⟩,
   ⟨areaIndex (2,5,7),true,(1701/5000)⟩, ⟨areaIndex (2,4,8),true,(189771/500000)⟩, ⟨areaIndex (2,3,8),true,(3991/10000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[677, 27, 718, 76, 716, 10, 79],⟨areaIndex (4,7,8),true,(16557/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[672, 39, 43, 717, 25, 711, 68],⟨areaIndex (1,3,8),true,(360967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[673, 40, 44, 718, 38, 708, 15],⟨areaIndex (1,7,8),true,(157537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[674, 41, 45, 719, 721, 697, 34],⟨areaIndex (3,7,8),true,(10463/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[669, 43, 45, 2, 715, 705, 60],⟨areaIndex (2,8,9),true,(199513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,8, false⟩,[77, 1, 2, 713, 683, 79],⟨areaIndex (0,7,8),false,(74353/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[22, 690, 3, 47, 716, 701, 700],⟨areaIndex (3,4,8),true,(117461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[78, 3, 33, 34, 72, 702, 45],⟨areaIndex (4,5,7),true,(226271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[9, 0, 17, 707, 684, 28],⟨areaIndex (0,4,7),false,(198319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[10, 1, 18, 708, 684, 680],⟨areaIndex (0,5,7),false,(692931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[11, 2, 19, 709, 81, 3, 49],⟨areaIndex (3,7,8),false,(11793/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[12, 49, 708, 21, 732, 14],⟨areaIndex (0,2,8),true,(255431/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(255431/1000000)⟩, ⟨areaIndex (3,7,8),false,(11793/50000)⟩, ⟨areaIndex (0,5,7),false,(692931/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(198319/500000)⟩, ⟨areaIndex (4,5,7),true,(226271/1000000)⟩, ⟨areaIndex (3,4,8),true,(117461/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(74353/200000)⟩, ⟨areaIndex (2,8,9),true,(199513/1000000)⟩, ⟨areaIndex (3,7,8),true,(10463/100000)⟩,
   ⟨areaIndex (1,7,8),true,(157537/1000000)⟩, ⟨areaIndex (1,3,8),true,(360967/1000000)⟩, ⟨areaIndex (4,7,8),true,(16557/125000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[13, 50, 709, 22, 13],⟨areaIndex (4,5,8),false,(99271/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,8, false⟩,[83, 12, 39, 712, 83],⟨areaIndex (2,7,8),false,(171621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[84, 13, 40, 713, 715, 706, 68],⟨areaIndex (3,7,9),true,(2056/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,8, true⟩,[85, 14, 41, 714, 712, 2],⟨areaIndex (5,7,8),false,(218003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,5,9, true⟩,[86, 15, 42, 715, 72, 20, 698],⟨areaIndex (5,7,9),false,(266161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[22, 699, 12, 714, 40, 690, 38],⟨areaIndex (0,3,8),false,(445471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[23, 700, 13, 715, 67, 683, 63],⟨areaIndex (1,3,8),false,(123427/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[24, 701, 14, 716, 36, 683, 33],⟨areaIndex (1,4,8),false,(478843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[25, 702, 15, 717, 646, 721],⟨areaIndex (2,3,8),false,(599273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[26, 703, 16, 718, 22, 69],⟨areaIndex (2,4,8),false,(567931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[27, 704, 17, 719, 27],⟨areaIndex (2,8,9),false,(97581/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[28, 705, 18, 720, 70, 63],⟨areaIndex (3,8,9),false,(525579/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(525579/1000000)⟩, ⟨areaIndex (2,8,9),false,(97581/250000)⟩, ⟨areaIndex (2,4,8),false,(567931/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(599273/1000000)⟩, ⟨areaIndex (1,4,8),false,(478843/1000000)⟩, ⟨areaIndex (1,3,8),false,(123427/200000)⟩,
   ⟨areaIndex (0,3,8),false,(445471/1000000)⟩, ⟨areaIndex (5,7,9),false,(266161/1000000)⟩, ⟨areaIndex (5,7,8),false,(218003/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(2056/15625)⟩, ⟨areaIndex (2,7,8),false,(171621/500000)⟩, ⟨areaIndex (4,5,8),false,(99271/250000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[29, 706, 19, 721, 89, 31],⟨areaIndex (4,5,8),true,(186519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[30, 707, 20, 722, 31, 29],⟨areaIndex (4,8,9),false,(229807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[30, 709, 56, 18, 30],⟨areaIndex (4,5,7),false,(208403/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,3, true⟩,[1, 708, 57, 26, 27, 6, 728],⟨areaIndex (2,3,7),false,(166349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,4,9, false⟩,[2, 709, 58, 27, 2],⟨areaIndex (4,7,9),false,(117079/500000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(117079/500000)⟩, ⟨areaIndex (2,3,7),false,(166349/500000)⟩, ⟨areaIndex (4,5,7),false,(208403/500000)⟩,
   ⟨areaIndex (4,8,9),false,(229807/500000)⟩, ⟨areaIndex (4,5,8),true,(186519/1000000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(102049/250000)⟩, ⟨areaIndex (0,1,3),false,(44145422821/62500000000)⟩, ⟨areaIndex (0,1,4),true,(223353/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(55549/250000)⟩, ⟨areaIndex (0,1,8),false,(100163976061/250000000000)⟩, ⟨areaIndex (0,2,3),true,(529357/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(107322282047/125000000000)⟩, ⟨areaIndex (0,2,4),true,(128241/200000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(428141/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(255431/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(24299/250000)⟩, ⟨areaIndex (0,2,9),false,(62820275087/125000000000)⟩, ⟨areaIndex (0,3,4),true,(173247/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(9607/20000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(151303/1000000)⟩, ⟨areaIndex (0,3,8),false,(445471/1000000)⟩, ⟨areaIndex (0,3,9),true,(404013/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,4,5),true,(428141/1000000)⟩, ⟨areaIndex (0,4,7),true,(183617/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(198319/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(234097/500000)⟩,
   ⟨areaIndex (0,5,7),true,(181389/500000)⟩, ⟨areaIndex (0,5,7),false,(692931/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(15091/125000)⟩, ⟨areaIndex (0,7,8),false,(74353/200000)⟩, ⟨areaIndex (1,2,3),true,(87059/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,5),true,(64161/250000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(140869/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(360967/1000000)⟩, ⟨areaIndex (1,3,8),false,(123427/200000)⟩, ⟨areaIndex (1,3,9),true,(78629/500000)⟩,
   ⟨areaIndex (1,4,5),true,(481991/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(34553/200000)⟩, ⟨areaIndex (1,4,8),false,(478843/1000000)⟩, ⟨areaIndex (1,4,9),false,(83011716487/100000000000)⟩,
   ⟨areaIndex (1,5,9),true,(478389/1000000)⟩, ⟨areaIndex (2,3,4),true,(65187/500000)⟩, ⟨areaIndex (2,3,5),true,(140869/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(28081/200000)⟩, ⟨areaIndex (2,3,7),false,(166349/500000)⟩,
   ⟨areaIndex (2,3,8),true,(3991/10000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(22881/31250)⟩,
   ⟨areaIndex (2,4,5),false,(434813/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(189771/500000)⟩,
   ⟨areaIndex (2,4,8),false,(567931/1000000)⟩, ⟨areaIndex (2,4,9),true,(130363/1000000)⟩, ⟨areaIndex (2,4,9),false,(8369/31250)⟩,
   ⟨areaIndex (2,5,7),true,(1701/5000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(385177/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(144081/250000)⟩, ⟨areaIndex (2,7,8),true,(771/5000)⟩, ⟨areaIndex (2,7,8),false,(171621/500000)⟩,
   ⟨areaIndex (2,8,9),true,(199513/1000000)⟩, ⟨areaIndex (2,8,9),false,(97581/250000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(59131/200000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),false,(208623/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(103621/250000)⟩, ⟨areaIndex (3,5,9),false,(713259/1000000)⟩, ⟨areaIndex (3,7,8),true,(10463/100000)⟩,
   ⟨areaIndex (3,7,8),false,(11793/50000)⟩, ⟨areaIndex (3,7,9),true,(2056/15625)⟩, ⟨areaIndex (3,8,9),true,(82237/250000)⟩,
   ⟨areaIndex (3,8,9),false,(525579/1000000)⟩, ⟨areaIndex (4,5,7),true,(226271/1000000)⟩, ⟨areaIndex (4,5,7),false,(208403/500000)⟩,
   ⟨areaIndex (4,5,8),true,(186519/1000000)⟩, ⟨areaIndex (4,5,9),false,(614823/1000000)⟩, ⟨areaIndex (4,7,8),true,(16557/125000)⟩,
   ⟨areaIndex (4,7,9),true,(105017/1000000)⟩, ⟨areaIndex (4,7,9),false,(117079/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),false,(218003/1000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),false,(266161/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hsub : exported.all (state57.contains) = true := by decide +kernel
  intro e he
  exact hb58 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppppmmpStage2
