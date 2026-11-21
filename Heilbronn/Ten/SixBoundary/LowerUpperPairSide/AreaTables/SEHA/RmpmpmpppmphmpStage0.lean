module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmpmpppmpHmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((123171/1000000),(661487/1000000)), ((6629/62500),(201211/500000)), ((135501/250000),(860833/1000000)), ((606311/1000000),(907/1000)), ((123409/250000),(199193/250000)), ((641551/1000000),(1)), ((330041/1000000),(132353/200000)), ((7701/62500),(137657/500000)), ((149259/250000),(881351/1000000)), ((188021/500000),(784871/1000000)), ((6629/62500),(610409/1000000)), ((378567/1000000),(852991/1000000)), ((838527/1000000),(1)), ((123177/1000000),(61693/125000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (1,3,6) false,
   Bracket.fact (0,2,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,6) false,
   Bracket.fact (1,4,6) false, Bracket.fact (1,5,6) false, Bracket.fact (3,5,6) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,6,7) true,
   Bracket.fact (2,6,7) false, Bracket.fact (4,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (6,7,9) false,
   Bracket.fact (6,8,9) false, Bracket.fact (1,4,7) false, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (4,6,8) false, Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) true,
   Bracket.fact (1,6,8) true, Bracket.fact (3,6,7) false, Bracket.fact (3,6,8) false,
   Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(88704094413/125000000000)⟩, ⟨areaIndex (3,4,9),false,(102979184643/250000000000)⟩, ⟨areaIndex (3,4,6),false,(508377405331/1000000000000)⟩,
   ⟨areaIndex (2,5,9),false,(22671838193/31250000000)⟩, ⟨areaIndex (2,4,9),false,(3764591689/7812500000)⟩, ⟨areaIndex (2,3,9),false,(89746949677/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩, ⟨areaIndex (2,3,4),false,(31366611/62500000)⟩, ⟨areaIndex (1,5,9),false,(7392837897/7812500000)⟩,
   ⟨areaIndex (1,3,5),false,(61883503/62500000)⟩, ⟨areaIndex (1,3,4),false,(164736708277/250000000000)⟩, ⟨areaIndex (1,2,3),false,(684575483/1000000000)⟩,
   ⟨areaIndex (0,4,9),false,(109603254773/125000000000)⟩, ⟨areaIndex (0,4,6),false,(652895316657/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(783823/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(876829/1000000)⟩, ⟨areaIndex (0,3,4),false,(7979171287/12500000000)⟩, ⟨areaIndex (0,2,9),false,(142615305557/250000000000)⟩,
   ⟨areaIndex (0,2,6),false,(228441633863/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(754803338557/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(852942542569/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(872832692329/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(176427639919/500000000000)⟩, ⟨areaIndex (0,1,4),false,(13265587969/20000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(24953398531/250000000000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,8),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(347/500)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(123409/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(279/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,6),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,6,9) true false
      [((1),[6, 13]), ((-1),[5, 6]), ((-1),[7, 12]), ((1),[5, 12])] (88704094413/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (102979184643/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (508377405331/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (22671838193/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (3764591689/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (89746949677/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (31366611/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (7392837897/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (61883503/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (164736708277/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (684575483/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (109603254773/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,6) false false
      [((-1),[4, 7]), ((1),[0, 4]), ((1),[6]), ((-1),[0, 6])] (652895316657/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (783823/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (876829/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (7979171287/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (142615305557/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,6) true false
      [((1),[2, 7]), ((-1),[0, 2]), ((1),[0, 6])] (228441633863/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (754803338557/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (852942542569/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (872832692329/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (176427639919/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (13265587969/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (24953398531/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (123409/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,5) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (1,2,3) 6

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (2,3,4) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (2,3,5) 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .fan (4,5,9) 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,3,5,6⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,0,4,5,6⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,2,5,6,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,3,6,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨6,0,2,3,5⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨8,0,1,2,4⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 2 1 3 5 6

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 3 1 2 4 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 6 0 2 4 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 8 0 2 4 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 4 0 1 3 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 4 0 3 6 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 4 3 6 7 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 3 6 2 4 7 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 7 0 2 4 6

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 3 7 0 2 6 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 4 8 1 3 5 6

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 9 0 2 3 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,1,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,2,4,6)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,2,5,6)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,2,6,7)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,2,6,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,3,6,7)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,3,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,2,4,6)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,2,5,6)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,3,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (2,3,4,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (3,6,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (4,5,7,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((1),[(0,2,8),(0,2,9)]), ((-105741/100000),[(0,2,8)]), ((-105741/100000),[(0,8,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 2 9 3 8 0 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((-1),[(4,8,9),(2,4,9)]), ((-105741/100000),[(4,8,9)]), ((105741/100000),[(2,4,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 4 8 1 2 9 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-1),[(4,8,9),(2,4,9)]), ((-20164/15625),[(4,8,9)]), ((20164/15625),[(2,4,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 8)
        (c := 1) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 8) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((-1),[(2,4,9),(4,8,9)]), ((20164/15625),[(2,4,9)]), ((-20164/15625),[(2,8,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 8)
        (c := 1) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 8) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,6,7)]), ((1),[(3,6,7)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,6,8)]), ((1),[(4,6,8)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (0,1,4) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,2,8) 6

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,3,4) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,3,5) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,3,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (0,5,7) 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (1,2,7) 6

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,2,8) 6

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,3,8) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,3,8) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (2,4,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (2,5,9) 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (3,4,6) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (3,6,8) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨2,0,3,6,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨2,0,4,6,8⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨3,0,4,6,7⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨3,0,5,6,7⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨6,0,2,3,8⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨6,1,2,3,5⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 0 2 1 3 6 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 2 5 0 1 4 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 2 5 0 3 8 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 3 6 2 5 8 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 5 9 1 2 4 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 7 8 2 3 4 5

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,1,4,8)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (0,3,5,6)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (0,4,7,8)

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (0,5,7,8)

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (1,2,6,8)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (2,3,7,8)

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (2,5,8,9)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (3,4,6,7)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (4,7,8,9)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (1,2,4) 6

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨3,0,2,6,7⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .fan (2,5,7) 8

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 2 5 0 3 7 8

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (0,1,3,5)

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .affine (0,2,3,6)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (0,2,4,5)

def clause99 : Clause := [(relation99.index facts true).getD []]

def terms100 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause100 : Clause := [(terms100.index facts).getD []]

theorem clause100_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause100).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms100 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms100,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation101 : Relation := .fan (0,2,3) 6

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .fan (3,8,9) 7

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨3,6,7,8,9⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 7 9 0 2 4 5

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (0,4,6,8)

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .affine (3,7,8,9)

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .affine (0,2,3,4)

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .affine (1,2,3,6)

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (1,3,4,7)

def clause109 : Clause := [(relation109.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   clause100_holds S hs,
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[21, 71, 52],⟨areaIndex (0,2,7),false,(686833/1000000)⟩⟩, .regular ⟨.polynomial 1,[21, 75, 69],⟨areaIndex (2,4,8),false,(480943/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[21, 78, 49],⟨areaIndex (0,5,6),false,(142201/250000)⟩⟩, .regular ⟨.polynomial 3,[15, 71, 32],⟨areaIndex (0,8,9),false,(504827/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[15, 66, 61],⟨areaIndex (2,3,6),false,(31161/62500)⟩⟩, .regular ⟨.polynomial 5,[12, 54, 46],⟨areaIndex (2,3,7),false,(157933/500000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 52, 45],⟨areaIndex (2,3,8),false,(381797/500000)⟩⟩, .regular ⟨.polynomial 7,[39, 37, 33],⟨areaIndex (4,5,9),true,(285813/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[90, 57, 86, 69, 7],⟨areaIndex (1,2,4),true,(294503/1000000)⟩⟩, .regular ⟨.polynomial 9,[88, 56, 85, 62, 28],⟨areaIndex (2,3,6),true,(21377/125000)⟩⟩,
   .regular ⟨.polynomial 10,[88, 57, 86, 60, 29],⟨areaIndex (2,4,6),true,(146329/1000000)⟩⟩, .regular ⟨.polynomial 11,[90, 67, 82, 74, 5],⟨areaIndex (0,1,3),true,(286479/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(286479/1000000)⟩, ⟨areaIndex (2,4,6),true,(146329/1000000)⟩, ⟨areaIndex (2,3,6),true,(21377/125000)⟩,
   ⟨areaIndex (1,2,4),true,(294503/1000000)⟩, ⟨areaIndex (4,5,9),true,(285813/1000000)⟩, ⟨areaIndex (2,3,8),false,(381797/500000)⟩,
   ⟨areaIndex (2,3,7),false,(157933/500000)⟩, ⟨areaIndex (2,3,6),false,(31161/62500)⟩, ⟨areaIndex (0,8,9),false,(504827/1000000)⟩,
   ⟨areaIndex (0,5,6),false,(142201/250000)⟩, ⟨areaIndex (2,4,8),false,(480943/1000000)⟩, ⟨areaIndex (0,2,7),false,(686833/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 50, 63, 52, 18],⟨areaIndex (3,6,9),true,(59107/500000)⟩⟩, .regular ⟨.polynomial 13,[91, 68, 81, 4, 36],⟨areaIndex (2,4,8),true,(693/5000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 44, 63, 6, 18],⟨areaIndex (4,5,7),true,(4701/31250)⟩⟩, .regular ⟨.polynomial 15,[65, 40, 61, 7, 18],⟨areaIndex (4,5,8),true,(19983/200000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 41, 54, 44, 16],⟨areaIndex (3,5,8),true,(25503/200000)⟩⟩, .regular ⟨.polynomial 17,[93, 57, 89, 64, 12],⟨areaIndex (0,5,6),true,(90747/500000)⟩⟩,
   .regular ⟨.polynomial 18,[92, 73, 86, 78, 16],⟨areaIndex (0,1,8),true,(1079/10000)⟩⟩, .regular ⟨.polynomial 19,[89, 48, 87, 52, 15],⟨areaIndex (3,4,8),true,(20559/200000)⟩⟩,
   .regular ⟨.polynomial 20,[78, 96, 60, 102, 77, 97, 41],⟨areaIndex (1,5,6),true,(88809/500000)⟩⟩, .regular ⟨.polynomial 21,[12, 92, 70, 9, 82, 94, 42],⟨areaIndex (1,4,7),true,(30217/200000)⟩⟩,
   .regular ⟨.polynomial 22,[100, 76, 71, 102, 91, 84, 21],⟨areaIndex (1,4,6),true,(7217/50000)⟩⟩, .regular ⟨.polynomial 23,[72, 4, 92, 83, 98, 78, 43],⟨areaIndex (1,7,8),true,(133447/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(133447/1000000)⟩, ⟨areaIndex (1,4,6),true,(7217/50000)⟩, ⟨areaIndex (1,4,7),true,(30217/200000)⟩,
   ⟨areaIndex (1,5,6),true,(88809/500000)⟩, ⟨areaIndex (3,4,8),true,(20559/200000)⟩, ⟨areaIndex (0,1,8),true,(1079/10000)⟩,
   ⟨areaIndex (0,5,6),true,(90747/500000)⟩, ⟨areaIndex (3,5,8),true,(25503/200000)⟩, ⟨areaIndex (4,5,8),true,(19983/200000)⟩,
   ⟨areaIndex (4,5,7),true,(4701/31250)⟩, ⟨areaIndex (2,4,8),true,(693/5000)⟩, ⟨areaIndex (3,6,9),true,(59107/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[12, 73, 80, 102, 95, 15, 31],⟨areaIndex (0,1,7),true,(47253/200000)⟩⟩, .regular ⟨.polynomial 25,[97, 74, 62, 103, 96, 14, 32],⟨areaIndex (0,6,7),true,(207421/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[63, 12, 61, 15, 62, 75, 33],⟨areaIndex (6,7,8),true,(209/2000)⟩⟩, .regular ⟨.polynomial 27,[76, 14, 57, 17, 75, 64, 29],⟨areaIndex (2,7,9),true,(103949/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[106, 65, 17, 99, 104, 69, 41],⟨areaIndex (2,3,7),true,(26589/200000)⟩⟩, .regular ⟨.polynomial 29,[105, 64, 73, 100, 103, 66, 23],⟨areaIndex (0,6,8),true,(136909/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[70, 85, 9, 10, 87, 14, 39],⟨areaIndex (4,6,8),true,(93009/1000000)⟩⟩, .regular ⟨.polynomial 31,[110, 55, 101, 3, 105, 65, 24],⟨areaIndex (0,7,9),true,(32791/250000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 103, 88],⟨areaIndex (0,1,3),true,(84453/200000)⟩⟩, .regular ⟨.polynomial 33,[53, 109, 22],⟨areaIndex (0,4,6),false,(306807/500000)⟩⟩,
   .regular ⟨.polynomial 34,[110, 16, 81],⟨areaIndex (0,2,5),true,(183747/500000)⟩⟩, .regular ⟨.polynomial 35,[111, 9, 80],⟨areaIndex (0,2,7),true,(393421/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(393421/1000000)⟩, ⟨areaIndex (0,2,5),true,(183747/500000)⟩, ⟨areaIndex (0,4,6),false,(306807/500000)⟩,
   ⟨areaIndex (0,1,3),true,(84453/200000)⟩, ⟨areaIndex (0,7,9),true,(32791/250000)⟩, ⟨areaIndex (4,6,8),true,(93009/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(136909/1000000)⟩, ⟨areaIndex (2,3,7),true,(26589/200000)⟩, ⟨areaIndex (2,7,9),true,(103949/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(209/2000)⟩, ⟨areaIndex (0,6,7),true,(207421/1000000)⟩, ⟨areaIndex (0,1,7),true,(47253/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[112, 6, 80],⟨areaIndex (0,2,8),true,(322909/1000000)⟩⟩, .regular ⟨.polynomial 37,[107, 105, 17],⟨areaIndex (0,3,4),true,(57759/200000)⟩⟩,
   .regular ⟨.polynomial 38,[108, 103, 21],⟨areaIndex (0,3,5),true,(62703/200000)⟩⟩, .regular ⟨.polynomial 39,[110, 13, 76],⟨areaIndex (0,3,6),true,(393421/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[111, 8, 74],⟨areaIndex (0,3,9),true,(79291/250000)⟩⟩, .regular ⟨.polynomial 41,[103, 18, 30],⟨areaIndex (1,2,4),true,(383669/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[104, 21, 89],⟨areaIndex (1,2,5),true,(181809/500000)⟩⟩, .regular ⟨.polynomial 43,[99, 19, 78],⟨areaIndex (1,3,8),true,(319447/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 93, 85],⟨areaIndex (2,3,4),true,(63789/200000)⟩⟩, .regular ⟨.polynomial 45,[94, 17, 75],⟨areaIndex (2,4,9),true,(289949/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[83, 81, 19],⟨areaIndex (3,6,8),true,(581/2000)⟩⟩, .regular ⟨.polynomial 47,[32, 77, 73],⟨areaIndex (4,5,9),true,(21027/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(21027/62500)⟩, ⟨areaIndex (3,6,8),true,(581/2000)⟩, ⟨areaIndex (2,4,9),true,(289949/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(63789/200000)⟩, ⟨areaIndex (1,3,8),true,(319447/1000000)⟩, ⟨areaIndex (1,2,5),true,(181809/500000)⟩,
   ⟨areaIndex (1,2,4),true,(383669/1000000)⟩, ⟨areaIndex (0,3,9),true,(79291/250000)⟩, ⟨areaIndex (0,3,6),true,(393421/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(62703/200000)⟩, ⟨areaIndex (0,3,4),true,(57759/200000)⟩, ⟨areaIndex (0,2,8),true,(322909/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 48 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (105741/100000)⟩ [11, 65] ⟨areaIndex (0,8,9),true,(148703/1000000)⟩, .support 49 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (105741/100000)⟩ [78, 53] ⟨areaIndex (2,4,8),true,(75929/500000)⟩,
   .regular ⟨.polynomial 50,[92],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 51,[6],⟨areaIndex (2,4,5),false,(136211/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[75, 107, 120, 33, 134, 72],⟨areaIndex (0,2,8),false,(600717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[76, 108, 121, 34, 17, 114, 102],⟨areaIndex (2,7,8),true,(80601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,0,5, true⟩,[75, 44, 14, 130, 19, 15],⟨areaIndex (0,5,6),true,(199049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,8, true⟩,[76, 45, 15, 131, 18, 125],⟨areaIndex (0,6,8),true,(155457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[77, 46, 16, 132, 77],⟨areaIndex (2,3,6),false,(96603/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, false⟩,[77, 7, 125, 20, 71, 62, 58],⟨areaIndex (3,8,9),false,(119341/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, false⟩,[78, 8, 126, 21, 70, 62],⟨areaIndex (4,8,9),false,(125453/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,5, true⟩,[78, 106, 4, 135, 74, 8],⟨areaIndex (3,5,6),false,(791531/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,6),false,(791531/1000000)⟩, ⟨areaIndex (4,8,9),false,(125453/250000)⟩, ⟨areaIndex (3,8,9),false,(119341/200000)⟩,
   ⟨areaIndex (2,3,6),false,(96603/250000)⟩, ⟨areaIndex (0,6,8),true,(155457/1000000)⟩, ⟨areaIndex (0,5,6),true,(199049/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(80601/500000)⟩, ⟨areaIndex (0,2,8),false,(600717/1000000)⟩, ⟨areaIndex (2,4,5),false,(136211/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,8),true,(75929/500000)⟩, ⟨areaIndex (0,8,9),true,(148703/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[79, 107, 5, 136, 129, 109, 45],⟨areaIndex (4,6,7),true,(122993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,3, false⟩,[8, 105, 5, 137, 82, 131],⟨areaIndex (0,3,6),false,(29409/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,9, true⟩,[9, 106, 6, 138, 21, 113, 95],⟨areaIndex (3,6,9),true,(156499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[1, 100, 37, 134, 84, 81],⟨areaIndex (0,2,7),false,(316469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,0,5, false⟩,[2, 101, 38, 135, 79, 61],⟨areaIndex (0,5,7),false,(344743/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[3, 102, 39, 136, 144, 55],⟨areaIndex (2,3,7),true,(136771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[4, 103, 40, 137, 31, 15, 113],⟨areaIndex (2,5,7),false,(547369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[5, 104, 41, 138, 28, 107],⟨areaIndex (3,5,7),true,(159303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,5,6, true⟩,[6, 105, 42, 139, 13, 8],⟨areaIndex (5,6,7),false,(509753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,4), 8,3,6, false⟩,[35, 38, 13, 137, 7, 71],⟨areaIndex (3,6,8),false,(239409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, true⟩,[82, 99, 21, 138, 90, 87],⟨areaIndex (0,2,8),false,(551581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[6, 98, 135, 136, 151, 50, 125],⟨areaIndex (1,6,8),true,(104413/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(104413/1000000)⟩, ⟨areaIndex (0,2,8),false,(551581/1000000)⟩, ⟨areaIndex (3,6,8),false,(239409/500000)⟩,
   ⟨areaIndex (5,6,7),false,(509753/1000000)⟩, ⟨areaIndex (3,5,7),true,(159303/1000000)⟩, ⟨areaIndex (2,5,7),false,(547369/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(136771/1000000)⟩, ⟨areaIndex (0,5,7),false,(344743/500000)⟩, ⟨areaIndex (0,2,7),false,(316469/500000)⟩,
   ⟨areaIndex (3,6,9),true,(156499/1000000)⟩, ⟨areaIndex (0,3,6),false,(29409/50000)⟩, ⟨areaIndex (4,6,7),true,(122993/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[7, 99, 136, 137, 34, 114, 113],⟨areaIndex (3,4,8),true,(119409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[84, 63, 130, 135, 128, 23, 0],⟨areaIndex (4,6,8),true,(104583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[84, 115, 52, 130, 133, 125, 28],⟨areaIndex (2,7,9),true,(30199/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[82, 116, 124, 9, 135, 31, 130],⟨areaIndex (1,7,8),true,(169429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[83, 117, 125, 10, 120, 29, 2],⟨areaIndex (6,7,8),true,(26551/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[81, 107, 2, 126, 127, 29],⟨areaIndex (4,5,7),true,(80101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[11, 105, 24, 124, 43, 144],⟨areaIndex (0,5,8),true,(109841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 106, 25, 125, 34, 121, 120],⟨areaIndex (3,4,8),true,(32847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 107, 26, 126, 133, 12],⟨areaIndex (3,5,8),true,(144979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[83, 20, 118, 122, 132, 35, 124],⟨areaIndex (2,7,9),true,(32257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[22, 110, 35, 1, 49, 163, 162],⟨areaIndex (0,1,8),true,(65843/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[13, 6, 118, 120, 123, 2],⟨areaIndex (3,5,7),true,(162953/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(162953/1000000)⟩, ⟨areaIndex (0,1,8),true,(65843/500000)⟩, ⟨areaIndex (2,7,9),true,(32257/250000)⟩,
   ⟨areaIndex (3,5,8),true,(144979/1000000)⟩, ⟨areaIndex (3,4,8),true,(32847/250000)⟩, ⟨areaIndex (0,5,8),true,(109841/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(80101/500000)⟩, ⟨areaIndex (6,7,8),true,(26551/200000)⟩, ⟨areaIndex (1,7,8),true,(169429/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(30199/250000)⟩, ⟨areaIndex (4,6,8),true,(104583/1000000)⟩, ⟨areaIndex (3,4,8),true,(119409/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[26, 108, 118, 119, 74, 128, 127],⟨areaIndex (2,6,7),true,(105159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[26, 109, 115, 116, 152, 36],⟨areaIndex (0,7,9),true,(9761/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[17, 9, 113, 114, 126, 2],⟨areaIndex (3,5,8),true,(156343/1000000)⟩⟩, .support 52 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (20164/15625)⟩ [116, 91] ⟨areaIndex (2,4,8),true,(87411/500000)⟩,
   .support 53 ⟨areaIndex (2,4,9), areaIndex (4,8,9), areaIndex (2,8,9), (20164/15625)⟩ [42, 29] ⟨areaIndex (2,8,9),true,(177201/1000000)⟩, .regular ⟨.polynomial 54,[4, 126],⟨areaIndex (0,2,3),true,(705009/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[134, 16],⟨areaIndex (0,2,4),true,(704433/1000000)⟩⟩, .regular ⟨.polynomial 56,[8, 159, 146],⟨areaIndex (0,1,4),true,(158843/500000)⟩⟩,
   .regular ⟨.polynomial 2,[168, 37, 139],⟨areaIndex (0,2,5),true,(385049/1000000)⟩⟩, .regular ⟨.polynomial 57,[169, 37, 137],⟨areaIndex (0,2,8),true,(341457/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[164, 162, 14],⟨areaIndex (0,3,4),true,(79347/250000)⟩⟩, .regular ⟨.polynomial 59,[165, 16, 8],⟨areaIndex (0,3,5),true,(22449/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(22449/62500)⟩, ⟨areaIndex (0,3,4),true,(79347/250000)⟩, ⟨areaIndex (0,2,8),true,(341457/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(385049/1000000)⟩, ⟨areaIndex (0,1,4),true,(158843/500000)⟩, ⟨areaIndex (0,2,4),true,(704433/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(705009/1000000)⟩, ⟨areaIndex (2,8,9),true,(177201/1000000)⟩, ⟨areaIndex (2,4,8),true,(87411/500000)⟩,
   ⟨areaIndex (3,5,8),true,(156343/1000000)⟩, ⟨areaIndex (0,7,9),true,(9761/62500)⟩, ⟨areaIndex (2,6,7),true,(105159/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 60,[167, 10, 130],⟨areaIndex (0,3,9),true,(10693/31250)⟩⟩, .regular ⟨.polynomial 61,[18, 161, 124],⟨areaIndex (0,5,7),true,(295841/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[160, 152, 13],⟨areaIndex (1,2,7),true,(291159/1000000)⟩⟩, .regular ⟨.polynomial 63,[161, 27, 143],⟨areaIndex (1,2,8),true,(290413/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[156, 24, 135],⟨areaIndex (1,3,8),true,(355429/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 150, 142],⟨areaIndex (2,3,4),true,(322771/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[36, 48, 137],⟨areaIndex (2,3,8),true,(390973/1000000)⟩⟩, .regular ⟨.polynomial 66,[152, 21, 133],⟨areaIndex (2,4,9),true,(78757/250000)⟩⟩,
   .regular ⟨.polynomial 67,[150, 15, 129],⟨areaIndex (2,5,9),true,(363201/1000000)⟩⟩, .regular ⟨.polynomial 68,[146, 142, 44],⟨areaIndex (3,4,6),true,(308993/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[143, 141, 29],⟨areaIndex (3,6,8),true,(63751/200000)⟩⟩, .regular ⟨.polynomial 7,[29, 137, 133],⟨areaIndex (4,5,9),true,(173101/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(173101/500000)⟩, ⟨areaIndex (3,6,8),true,(63751/200000)⟩, ⟨areaIndex (3,4,6),true,(308993/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(363201/1000000)⟩, ⟨areaIndex (2,4,9),true,(78757/250000)⟩, ⟨areaIndex (2,3,8),true,(390973/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(322771/1000000)⟩, ⟨areaIndex (1,3,8),true,(355429/1000000)⟩, ⟨areaIndex (1,2,8),true,(290413/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(291159/1000000)⟩, ⟨areaIndex (0,5,7),true,(295841/1000000)⟩, ⟨areaIndex (0,3,9),true,(10693/31250)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 70,[18, 152, 184, 5, 37],⟨areaIndex (2,3,6),true,(184789/1000000)⟩⟩, .regular ⟨.polynomial 71,[18, 153, 185, 21, 38],⟨areaIndex (2,4,6),true,(148247/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[15, 147, 181, 4, 48],⟨areaIndex (3,4,7),true,(619/6250)⟩⟩, .regular ⟨.polynomial 73,[15, 148, 182, 151, 49],⟨areaIndex (3,5,7),true,(41631/250000)⟩⟩,
   .regular ⟨.polynomial 14,[162, 142, 161, 4, 116],⟨areaIndex (4,5,7),true,(162087/1000000)⟩⟩, .regular ⟨.polynomial 74,[20, 140, 15, 159, 46],⟨areaIndex (0,5,8),true,(23137/200000)⟩⟩,
   .regular ⟨.polynomial 75,[154, 141, 2, 142, 45],⟨areaIndex (3,5,8),true,(31399/200000)⟩⟩, .regular ⟨.polynomial 17,[191, 155, 75, 162, 58],⟨areaIndex (0,5,6),true,(52343/200000)⟩⟩,
   .regular ⟨.polynomial 76,[192, 9, 76, 160, 59],⟨areaIndex (0,6,8),true,(171403/1000000)⟩⟩, .regular ⟨.polynomial 77,[179, 157, 174, 164, 60],⟨areaIndex (1,5,6),true,(189411/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[175, 24, 11, 200, 17, 194, 139],⟨areaIndex (1,6,8),true,(13527/125000)⟩⟩, .regular ⟨.polynomial 22,[28, 173, 168, 199, 188, 181, 55],⟨areaIndex (1,4,6),true,(39541/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(39541/250000)⟩, ⟨areaIndex (1,6,8),true,(13527/125000)⟩, ⟨areaIndex (1,5,6),true,(189411/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(171403/1000000)⟩, ⟨areaIndex (0,5,6),true,(52343/200000)⟩, ⟨areaIndex (3,5,8),true,(31399/200000)⟩,
   ⟨areaIndex (0,5,8),true,(23137/200000)⟩, ⟨areaIndex (4,5,7),true,(162087/1000000)⟩, ⟨areaIndex (3,5,7),true,(41631/250000)⟩,
   ⟨areaIndex (3,4,7),true,(619/6250)⟩, ⟨areaIndex (2,4,6),true,(148247/1000000)⟩, ⟨areaIndex (2,3,6),true,(184789/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[87, 169, 176, 29, 191, 78, 127],⟨areaIndex (0,1,7),true,(279883/1000000)⟩⟩, .regular ⟨.polynomial 25,[81, 170, 158, 30, 192, 11, 128],⟨areaIndex (0,6,7),true,(230913/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[30, 168, 177, 29, 190, 79, 70],⟨areaIndex (0,1,8),true,(145613/1000000)⟩⟩, .regular ⟨.polynomial 80,[193, 18, 156, 30, 26, 169, 72],⟨areaIndex (0,8,9),true,(19077/100000)⟩⟩,
   .regular ⟨.polynomial 81,[170, 61, 149, 15, 19, 17, 64],⟨areaIndex (2,8,9),true,(93181/500000)⟩⟩, .regular ⟨.polynomial 28,[34, 162, 15, 196, 201, 14, 91],⟨areaIndex (2,3,7),true,(144243/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[84, 151, 181, 21, 26, 18, 134],⟨areaIndex (2,4,8),true,(3593/20000)⟩⟩, .regular ⟨.polynomial 83,[25, 154, 169, 73, 177, 162, 76],⟨areaIndex (4,7,8),true,(100239/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 199, 184],⟨areaIndex (0,1,3),true,(465883/1000000)⟩⟩, .regular ⟨.polynomial 84,[6, 197, 184],⟨areaIndex (0,1,4),true,(331613/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[206, 14, 177],⟨areaIndex (0,2,5),true,(89543/200000)⟩⟩, .regular ⟨.polynomial 35,[207, 9, 46],⟨areaIndex (0,2,7),true,(26817/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(26817/62500)⟩, ⟨areaIndex (0,2,5),true,(89543/200000)⟩, ⟨areaIndex (0,1,4),true,(331613/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(465883/1000000)⟩, ⟨areaIndex (4,7,8),true,(100239/1000000)⟩, ⟨areaIndex (2,4,8),true,(3593/20000)⟩,
   ⟨areaIndex (2,3,7),true,(144243/1000000)⟩, ⟨areaIndex (2,8,9),true,(93181/500000)⟩, ⟨areaIndex (0,8,9),true,(19077/100000)⟩,
   ⟨areaIndex (0,1,8),true,(145613/1000000)⟩, ⟨areaIndex (0,6,7),true,(230913/1000000)⟩, ⟨areaIndex (0,1,7),true,(279883/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 36,[208, 15, 176],⟨areaIndex (0,2,8),true,(357403/1000000)⟩⟩, .regular ⟨.polynomial 85,[71, 17, 173],⟨areaIndex (0,3,5),true,(73507/200000)⟩⟩,
   .regular ⟨.polynomial 39,[205, 12, 171],⟨areaIndex (0,3,6),true,(416913/1000000)⟩⟩, .regular ⟨.polynomial 86,[203, 199, 7],⟨areaIndex (0,4,7),true,(286239/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[22, 200, 163],⟨areaIndex (0,5,7),true,(60337/200000)⟩⟩, .regular ⟨.polynomial 42,[199, 19, 184],⟨areaIndex (1,2,5),true,(375411/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[200, 19, 182],⟨areaIndex (1,2,8),true,(36777/125000)⟩⟩, .regular ⟨.polynomial 44,[13, 188, 28],⟨areaIndex (2,3,4),true,(336283/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[14, 86, 175],⟨areaIndex (2,3,8),true,(79689/200000)⟩⟩, .regular ⟨.polynomial 90,[187, 16, 166],⟨areaIndex (2,5,9),true,(186181/500000)⟩⟩,
   .regular ⟨.polynomial 91,[31, 179, 81],⟨areaIndex (3,4,6),true,(315033/1000000)⟩⟩, .regular ⟨.polynomial 47,[30, 173, 169],⟨areaIndex (4,5,9),true,(348087/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(348087/1000000)⟩, ⟨areaIndex (3,4,6),true,(315033/1000000)⟩, ⟨areaIndex (2,5,9),true,(186181/500000)⟩,
   ⟨areaIndex (2,3,8),true,(79689/200000)⟩, ⟨areaIndex (2,3,4),true,(336283/1000000)⟩, ⟨areaIndex (1,2,8),true,(36777/125000)⟩,
   ⟨areaIndex (1,2,5),true,(375411/1000000)⟩, ⟨areaIndex (0,5,7),true,(60337/200000)⟩, ⟨areaIndex (0,4,7),true,(286239/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(416913/1000000)⟩, ⟨areaIndex (0,3,5),true,(73507/200000)⟩, ⟨areaIndex (0,2,8),true,(357403/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 92,[16, 174, 168],⟨areaIndex (4,8,9),true,(286239/1000000)⟩⟩, .regular ⟨.polynomial 51,[5],⟨areaIndex (2,4,5),false,(663717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[169, 201, 214, 23, 14, 47, 195],⟨areaIndex (2,7,8),true,(33581/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,1, false⟩,[168, 38, 12, 223, 229, 18],⟨areaIndex (0,1,6),true,(94061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,0,8, true⟩,[169, 39, 13, 224, 15, 218],⟨areaIndex (0,6,8),true,(11289/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[170, 40, 14, 225, 170],⟨areaIndex (2,3,6),false,(9073/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,3,4, true⟩,[171, 41, 15, 226, 166, 157],⟨areaIndex (3,4,6),false,(101027/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,1, false⟩,[171, 24, 219, 18, 233, 21],⟨areaIndex (0,1,8),true,(149093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, false⟩,[172, 25, 220, 19, 166, 157, 153],⟨areaIndex (3,8,9),false,(18177/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, false⟩,[173, 26, 221, 20, 165, 157],⟨areaIndex (4,8,9),false,(29147/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,0,3, false⟩,[83, 198, 5, 230, 175, 224],⟨areaIndex (0,3,6),false,(562823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,3, false⟩,[84, 199, 6, 231, 65, 14],⟨areaIndex (2,3,6),true,(186049/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(186049/1000000)⟩, ⟨areaIndex (0,3,6),false,(562823/1000000)⟩, ⟨areaIndex (4,8,9),false,(29147/62500)⟩,
   ⟨areaIndex (3,8,9),false,(18177/31250)⟩, ⟨areaIndex (0,1,8),true,(149093/1000000)⟩, ⟨areaIndex (3,4,6),false,(101027/200000)⟩,
   ⟨areaIndex (2,3,6),false,(9073/25000)⟩, ⟨areaIndex (0,6,8),true,(11289/62500)⟩, ⟨areaIndex (0,1,6),true,(94061/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(33581/200000)⟩, ⟨areaIndex (2,4,5),false,(663717/1000000)⟩, ⟨areaIndex (4,8,9),true,(286239/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 6,2,4, false⟩,[85, 200, 7, 232, 65, 29],⟨areaIndex (2,4,6),true,(149061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[86, 201, 8, 233, 21, 206, 29],⟨areaIndex (4,6,7),true,(126801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[3, 195, 36, 229, 179, 176],⟨areaIndex (0,2,7),false,(622129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[4, 196, 37, 230, 69, 3],⟨areaIndex (2,3,7),true,(147237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[5, 197, 38, 231, 29, 109, 207],⟨areaIndex (2,5,7),false,(517911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[6, 198, 39, 232, 66, 18],⟨areaIndex (3,4,7),true,(209/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[7, 199, 40, 233, 28, 202],⟨areaIndex (3,5,7),true,(87703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,5,6, true⟩,[8, 200, 41, 234, 47, 103],⟨areaIndex (5,6,7),false,(486703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, true⟩,[176, 19, 40, 232, 184, 181],⟨areaIndex (0,2,8),false,(27227/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[176, 9, 222, 227, 220, 38, 85],⟨areaIndex (4,6,8),true,(54993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[173, 4, 215, 6, 27, 65, 221],⟨areaIndex (1,7,8),true,(22941/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[174, 5, 216, 7, 211, 60, 1],⟨areaIndex (6,7,8),true,(139817/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(139817/1000000)⟩, ⟨areaIndex (1,7,8),true,(22941/125000)⟩, ⟨areaIndex (4,6,8),true,(54993/500000)⟩,
   ⟨areaIndex (0,2,8),false,(27227/50000)⟩, ⟨areaIndex (5,6,7),false,(486703/1000000)⟩, ⟨areaIndex (3,5,7),true,(87703/500000)⟩,
   ⟨areaIndex (3,4,7),true,(209/2000)⟩, ⟨areaIndex (2,5,7),false,(517911/1000000)⟩, ⟨areaIndex (2,3,7),true,(147237/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(622129/1000000)⟩, ⟨areaIndex (4,6,7),true,(126801/1000000)⟩, ⟨areaIndex (2,4,6),true,(149061/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[172, 198, 86, 217, 218, 24],⟨areaIndex (4,5,7),true,(162451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[8, 196, 22, 215, 38, 32],⟨areaIndex (0,5,8),true,(134567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 197, 23, 216, 30, 212, 8],⟨areaIndex (3,4,8),true,(111/800)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[20, 13, 208, 9, 222, 67, 214],⟨areaIndex (2,7,9),true,(133877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[112, 200, 65, 57, 223, 30, 215],⟨areaIndex (2,8,9),true,(205501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[20, 197, 207, 208, 17, 217, 216],⟨areaIndex (2,6,7),true,(107877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[20, 198, 204, 46, 241, 50],⟨areaIndex (0,7,9),true,(4411/25000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[11, 7, 202, 203, 215, 12],⟨areaIndex (3,5,8),true,(166127/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 213],⟨areaIndex (0,2,3),true,(707727/1000000)⟩⟩, .regular ⟨.polynomial 55,[221, 11],⟨areaIndex (0,2,4),true,(177459/250000)⟩⟩,
   .regular ⟨.polynomial 56,[26, 246, 233],⟨areaIndex (0,1,4),true,(335093/1000000)⟩⟩, .regular ⟨.polynomial 57,[255, 30, 223],⟨areaIndex (0,2,8),true,(11457/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(11457/31250)⟩, ⟨areaIndex (0,1,4),true,(335093/1000000)⟩, ⟨areaIndex (0,2,4),true,(177459/250000)⟩,
   ⟨areaIndex (0,2,3),true,(707727/1000000)⟩, ⟨areaIndex (3,5,8),true,(166127/1000000)⟩, ⟨areaIndex (0,7,9),true,(4411/25000)⟩,
   ⟨areaIndex (2,6,7),true,(107877/1000000)⟩, ⟨areaIndex (2,8,9),true,(205501/1000000)⟩, ⟨areaIndex (2,7,9),true,(133877/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(111/800)⟩, ⟨areaIndex (0,5,8),true,(134567/1000000)⟩, ⟨areaIndex (4,5,7),true,(162451/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 57,[15, 256, 224],⟨areaIndex (0,6,8),false,(17927/50000)⟩⟩, .regular ⟨.polynomial 58,[251, 249, 10],⟨areaIndex (0,3,4),true,(1299/4000)⟩⟩,
   .regular ⟨.polynomial 59,[252, 12, 6],⟨areaIndex (0,3,5),true,(196847/500000)⟩⟩, .regular ⟨.polynomial 60,[254, 8, 217],⟨areaIndex (0,3,9),true,(9061/25000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 248, 211],⟨areaIndex (0,5,7),true,(320567/1000000)⟩⟩, .regular ⟨.polynomial 93,[247, 65, 28],⟨areaIndex (1,2,4),true,(16009/40000)⟩⟩,
   .regular ⟨.polynomial 62,[248, 240, 12],⟨areaIndex (1,2,7),true,(293877/1000000)⟩⟩, .regular ⟨.polynomial 64,[243, 20, 222],⟨areaIndex (1,3,8),true,(46191/125000)⟩⟩,
   .regular ⟨.polynomial 5,[28, 237, 26],⟨areaIndex (2,3,4),true,(344737/1000000)⟩⟩, .regular ⟨.polynomial 65,[29, 42, 224],⟨areaIndex (2,3,8),true,(204071/500000)⟩⟩,
   .regular ⟨.polynomial 66,[239, 18, 220],⟨areaIndex (2,4,9),true,(319877/1000000)⟩⟩, .regular ⟨.polynomial 67,[237, 18, 216],⟨areaIndex (2,5,9),true,(391501/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(391501/1000000)⟩, ⟨areaIndex (2,4,9),true,(319877/1000000)⟩, ⟨areaIndex (2,3,8),true,(204071/500000)⟩,
   ⟨areaIndex (2,3,4),true,(344737/1000000)⟩, ⟨areaIndex (1,3,8),true,(46191/125000)⟩, ⟨areaIndex (1,2,7),true,(293877/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(16009/40000)⟩, ⟨areaIndex (0,5,7),true,(320567/1000000)⟩, ⟨areaIndex (0,3,9),true,(9061/25000)⟩,
   ⟨areaIndex (0,3,5),true,(196847/500000)⟩, ⟨areaIndex (0,3,4),true,(1299/4000)⟩, ⟨areaIndex (0,6,8),false,(17927/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 68,[30, 229, 34],⟨areaIndex (3,4,6),true,(324301/1000000)⟩⟩, .regular ⟨.polynomial 69,[230, 228, 25],⟨areaIndex (3,6,8),true,(325817/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[25, 224, 220],⟨areaIndex (4,5,9),true,(348451/1000000)⟩⟩, .regular ⟨.polynomial 70,[18, 239, 271, 5, 30],⟨areaIndex (2,3,6),true,(7623/40000)⟩⟩,
   .regular ⟨.polynomial 71,[18, 240, 272, 69, 31],⟨areaIndex (2,4,6),true,(18989/125000)⟩⟩, .regular ⟨.polynomial 94,[20, 234, 268, 1, 42],⟨areaIndex (2,3,7),true,(74217/500000)⟩⟩,
   .regular ⟨.polynomial 72,[16, 235, 269, 5, 43],⟨areaIndex (3,4,7),true,(6703/62500)⟩⟩, .regular ⟨.polynomial 73,[16, 236, 270, 239, 44],⟨areaIndex (3,5,7),true,(11233/62500)⟩⟩,
   .regular ⟨.polynomial 14,[250, 230, 249, 5, 204],⟨areaIndex (4,5,7),true,(162521/1000000)⟩⟩, .regular ⟨.polynomial 74,[70, 228, 16, 247, 40],⟨areaIndex (0,5,8),true,(68979/500000)⟩⟩,
   .regular ⟨.polynomial 75,[242, 229, 2, 230, 38],⟨areaIndex (3,5,8),true,(166953/1000000)⟩⟩, .regular ⟨.polynomial 17,[279, 243, 68, 250, 53],⟨areaIndex (0,5,6),true,(71169/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(71169/250000)⟩, ⟨areaIndex (3,5,8),true,(166953/1000000)⟩, ⟨areaIndex (0,5,8),true,(68979/500000)⟩,
   ⟨areaIndex (4,5,7),true,(162521/1000000)⟩, ⟨areaIndex (3,5,7),true,(11233/62500)⟩, ⟨areaIndex (3,4,7),true,(6703/62500)⟩,
   ⟨areaIndex (2,3,7),true,(74217/500000)⟩, ⟨areaIndex (2,4,6),true,(18989/125000)⟩, ⟨areaIndex (2,3,6),true,(7623/40000)⟩,
   ⟨areaIndex (4,5,9),true,(348451/1000000)⟩, ⟨areaIndex (3,6,8),true,(325817/1000000)⟩, ⟨areaIndex (3,4,6),true,(324301/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 76,[280, 10, 69, 248, 54],⟨areaIndex (0,6,8),true,(23791/125000)⟩⟩, .regular ⟨.polynomial 76,[281, 11, 70, 249, 24],⟨areaIndex (2,3,6),true,(192653/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[268, 246, 263, 253, 56],⟨areaIndex (1,5,6),true,(25209/125000)⟩⟩, .regular ⟨.polynomial 78,[264, 27, 13, 289, 19, 283, 228],⟨areaIndex (1,6,8),true,(1768/15625)⟩⟩,
   .regular ⟨.polynomial 22,[30, 262, 257, 60, 72, 270, 49],⟨areaIndex (1,4,6),true,(2037/12500)⟩⟩, .regular ⟨.polynomial 24,[80, 258, 265, 31, 280, 23, 216],⟨areaIndex (0,1,7),true,(58407/200000)⟩⟩,
   .regular ⟨.polynomial 25,[75, 259, 247, 32, 281, 13, 217],⟨areaIndex (0,6,7),true,(118473/500000)⟩⟩, .regular ⟨.polynomial 79,[32, 257, 266, 80, 279, 73, 65],⟨areaIndex (0,1,8),true,(162289/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[282, 20, 245, 81, 28, 258, 161],⟨areaIndex (0,8,9),true,(107513/500000)⟩⟩, .regular ⟨.polynomial 82,[27, 238, 268, 21, 74, 18, 221],⟨areaIndex (2,4,8),true,(186149/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[25, 241, 256, 67, 264, 249, 163],⟨areaIndex (4,7,8),true,(103179/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 286, 271],⟨areaIndex (0,1,3),true,(95607/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(95607/200000)⟩, ⟨areaIndex (4,7,8),true,(103179/1000000)⟩, ⟨areaIndex (2,4,8),true,(186149/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(107513/500000)⟩, ⟨areaIndex (0,1,8),true,(162289/1000000)⟩, ⟨areaIndex (0,6,7),true,(118473/500000)⟩,
   ⟨areaIndex (0,1,7),true,(58407/200000)⟩, ⟨areaIndex (1,4,6),true,(2037/12500)⟩, ⟨areaIndex (1,6,8),true,(1768/15625)⟩,
   ⟨areaIndex (1,5,6),true,(25209/125000)⟩, ⟨areaIndex (2,3,6),true,(192653/1000000)⟩, ⟨areaIndex (0,6,8),true,(23791/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 84,[4, 284, 271],⟨areaIndex (0,1,4),true,(348289/1000000)⟩⟩, .regular ⟨.polynomial 34,[293, 13, 264],⟨areaIndex (0,2,5),true,(117669/250000)⟩⟩,
   .regular ⟨.polynomial 35,[294, 7, 44],⟨areaIndex (0,2,7),true,(437823/1000000)⟩⟩, .regular ⟨.polynomial 36,[295, 14, 263],⟨areaIndex (0,2,8),true,(47041/125000)⟩⟩,
   .regular ⟨.polynomial 85,[65, 16, 260],⟨areaIndex (0,3,5),true,(415853/1000000)⟩⟩, .regular ⟨.polynomial 39,[292, 10, 258],⟨areaIndex (0,3,6),true,(211473/500000)⟩⟩,
   .regular ⟨.polynomial 86,[290, 286, 7],⟨areaIndex (0,4,7),true,(289179/1000000)⟩⟩, .regular ⟨.polynomial 87,[21, 287, 250],⟨areaIndex (0,5,7),true,(161979/500000)⟩⟩,
   .regular ⟨.polynomial 42,[286, 17, 271],⟨areaIndex (1,2,5),true,(48459/125000)⟩⟩, .regular ⟨.polynomial 88,[287, 17, 269],⟨areaIndex (1,2,8),true,(18697/62500)⟩⟩,
   .regular ⟨.polynomial 44,[28, 275, 27],⟨areaIndex (2,3,4),true,(174341/500000)⟩⟩, .regular ⟨.polynomial 91,[28, 264, 69],⟨areaIndex (3,4,6),true,(327049/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(327049/1000000)⟩, ⟨areaIndex (2,3,4),true,(174341/500000)⟩, ⟨areaIndex (1,2,8),true,(18697/62500)⟩,
   ⟨areaIndex (1,2,5),true,(48459/125000)⟩, ⟨areaIndex (0,5,7),true,(161979/500000)⟩, ⟨areaIndex (0,4,7),true,(289179/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(211473/500000)⟩, ⟨areaIndex (0,3,5),true,(415853/1000000)⟩, ⟨areaIndex (0,2,8),true,(47041/125000)⟩,
   ⟨areaIndex (0,2,7),true,(437823/1000000)⟩, ⟨areaIndex (0,2,5),true,(117669/250000)⟩, ⟨areaIndex (0,1,4),true,(348289/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 47,[27, 258, 254],⟨areaIndex (4,5,9),true,(348521/1000000)⟩⟩, .regular ⟨.polynomial 92,[14, 259, 253],⟨areaIndex (4,8,9),true,(289179/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3],⟨areaIndex (2,4,5),false,(325659/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[254, 286, 299, 19, 12, 44, 280],⟨areaIndex (2,7,8),true,(169513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,0,1, false⟩,[253, 26, 10, 308, 314, 16],⟨areaIndex (0,1,6),true,(95999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,8, true⟩,[254, 27, 11, 309, 13, 303],⟨areaIndex (0,6,8),true,(38453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[255, 28, 12, 310, 255],⟨areaIndex (2,3,6),false,(356887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,3,4, true⟩,[256, 29, 13, 311, 251, 242],⟨areaIndex (3,4,6),false,(7878/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,1, false⟩,[256, 22, 304, 16, 318, 19],⟨areaIndex (0,1,8),true,(163809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, false⟩,[257, 23, 305, 17, 251, 242, 238],⟨areaIndex (3,8,9),false,(573413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, false⟩,[258, 24, 306, 18, 250, 242],⟨areaIndex (4,8,9),false,(446897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,3, false⟩,[74, 283, 5, 315, 260, 309],⟨areaIndex (0,3,6),false,(279407/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,6),false,(279407/500000)⟩, ⟨areaIndex (4,8,9),false,(446897/1000000)⟩, ⟨areaIndex (3,8,9),false,(573413/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(163809/1000000)⟩, ⟨areaIndex (3,4,6),false,(7878/15625)⟩, ⟨areaIndex (2,3,6),false,(356887/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(38453/200000)⟩, ⟨areaIndex (0,1,6),true,(95999/1000000)⟩, ⟨areaIndex (2,7,8),true,(169513/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(325659/500000)⟩, ⟨areaIndex (4,8,9),true,(289179/1000000)⟩, ⟨areaIndex (4,5,9),true,(348521/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 6,2,4, false⟩,[75, 284, 6, 316, 62, 26],⟨areaIndex (2,4,6),true,(76511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[76, 285, 7, 317, 18, 290, 26],⟨areaIndex (4,6,7),true,(128243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[2, 279, 31, 313, 263, 260],⟨areaIndex (0,2,7),false,(620331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[3, 280, 32, 314, 66, 37],⟨areaIndex (2,3,7),true,(37461/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[4, 281, 33, 315, 26, 193, 291],⟨areaIndex (2,5,7),false,(255649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[5, 282, 34, 316, 63, 17],⟨areaIndex (3,4,7),true,(54237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[6, 283, 35, 317, 25, 286],⟨areaIndex (3,5,7),true,(92353/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,5,6, true⟩,[7, 284, 36, 318, 43, 187],⟨areaIndex (5,6,7),false,(96139/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, true⟩,[260, 18, 35, 316, 268, 265],⟨areaIndex (0,2,8),false,(6771/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[260, 43, 306, 311, 304, 35, 78],⟨areaIndex (4,6,8),true,(111869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[257, 4, 299, 6, 24, 62, 305],⟨areaIndex (1,7,8),true,(118/625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[258, 5, 300, 7, 295, 57, 1],⟨areaIndex (6,7,8),true,(8861/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(8861/62500)⟩, ⟨areaIndex (1,7,8),true,(118/625)⟩, ⟨areaIndex (4,6,8),true,(111869/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(6771/12500)⟩, ⟨areaIndex (5,6,7),false,(96139/200000)⟩, ⟨areaIndex (3,5,7),true,(92353/500000)⟩,
   ⟨areaIndex (3,4,7),true,(54237/500000)⟩, ⟨areaIndex (2,5,7),false,(255649/500000)⟩, ⟨areaIndex (2,3,7),true,(37461/250000)⟩,
   ⟨areaIndex (0,2,7),false,(620331/1000000)⟩, ⟨areaIndex (4,6,7),true,(128243/1000000)⟩, ⟨areaIndex (2,4,6),true,(76511/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[256, 282, 80, 301, 302, 23],⟨areaIndex (4,5,7),true,(32507/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[8, 280, 21, 299, 35, 29],⟨areaIndex (0,5,8),true,(28907/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 281, 22, 300, 27, 296, 8],⟨areaIndex (3,4,8),true,(1779/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[19, 13, 292, 9, 306, 64, 298],⟨areaIndex (2,7,9),true,(2107/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[196, 284, 62, 53, 307, 64, 299],⟨areaIndex (2,8,9),true,(215871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[19, 281, 291, 292, 51, 301, 300],⟨areaIndex (2,6,7),true,(54581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[19, 282, 288, 43, 325, 45],⟨areaIndex (0,7,9),true,(189169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[11, 7, 286, 287, 299, 12],⟨areaIndex (3,5,8),true,(170003/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 297],⟨areaIndex (0,2,3),true,(177253/250000)⟩⟩, .regular ⟨.polynomial 55,[305, 11],⟨areaIndex (0,2,4),true,(711719/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[25, 330, 317],⟨areaIndex (0,1,4),true,(349809/1000000)⟩⟩, .regular ⟨.polynomial 57,[339, 29, 307],⟨areaIndex (0,2,8),true,(75653/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(75653/200000)⟩, ⟨areaIndex (0,1,4),true,(349809/1000000)⟩, ⟨areaIndex (0,2,4),true,(711719/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(177253/250000)⟩, ⟨areaIndex (3,5,8),true,(170003/1000000)⟩, ⟨areaIndex (0,7,9),true,(189169/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(54581/500000)⟩, ⟨areaIndex (2,8,9),true,(215871/1000000)⟩, ⟨areaIndex (2,7,9),true,(2107/15625)⟩,
   ⟨areaIndex (3,4,8),true,(1779/12500)⟩, ⟨areaIndex (0,5,8),true,(28907/200000)⟩, ⟨areaIndex (4,5,7),true,(32507/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 57,[15, 340, 308],⟨areaIndex (0,6,8),false,(2223/6250)⟩⟩, .regular ⟨.polynomial 58,[335, 333, 10],⟨areaIndex (0,3,4),true,(1026/3125)⟩⟩,
   .regular ⟨.polynomial 60,[337, 7, 300],⟨areaIndex (0,3,9),true,(375169/1000000)⟩⟩, .regular ⟨.polynomial 61,[13, 331, 294],⟨areaIndex (0,5,7),true,(66107/200000)⟩⟩,
   .regular ⟨.polynomial 93,[330, 59, 27],⟨areaIndex (1,2,4),true,(204491/500000)⟩⟩, .regular ⟨.polynomial 62,[331, 323, 11],⟨areaIndex (1,2,7),true,(147581/500000)⟩⟩,
   .regular ⟨.polynomial 64,[326, 19, 305],⟨areaIndex (1,3,8),true,(937/2500)⟩⟩, .regular ⟨.polynomial 5,[27, 320, 25],⟨areaIndex (2,3,4),true,(175659/500000)⟩⟩,
   .regular ⟨.polynomial 66,[321, 16, 302],⟨areaIndex (2,4,9),true,(20053/62500)⟩⟩, .regular ⟨.polynomial 95,[319, 41, 300],⟨areaIndex (2,5,7),true,(355513/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[320, 17, 299],⟨areaIndex (2,5,9),true,(401871/1000000)⟩⟩, .regular ⟨.polynomial 68,[29, 312, 33],⟨areaIndex (3,4,6),true,(329717/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(329717/1000000)⟩, ⟨areaIndex (2,5,9),true,(401871/1000000)⟩, ⟨areaIndex (2,5,7),true,(355513/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(20053/62500)⟩, ⟨areaIndex (2,3,4),true,(175659/500000)⟩, ⟨areaIndex (1,3,8),true,(937/2500)⟩,
   ⟨areaIndex (1,2,7),true,(147581/500000)⟩, ⟨areaIndex (1,2,4),true,(204491/500000)⟩, ⟨areaIndex (0,5,7),true,(66107/200000)⟩,
   ⟨areaIndex (0,3,9),true,(375169/1000000)⟩, ⟨areaIndex (0,3,4),true,(1026/3125)⟩, ⟨areaIndex (0,6,8),false,(2223/6250)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 69,[313, 311, 24],⟨areaIndex (3,6,8),true,(10243/31250)⟩⟩, .regular ⟨.polynomial 7,[24, 307, 303],⟨areaIndex (4,5,9),true,(69707/200000)⟩⟩,
   .regular ⟨.polynomial 71,[16, 322, 354, 64, 29],⟨areaIndex (2,4,6),true,(154153/1000000)⟩⟩, .regular ⟨.polynomial 94,[18, 316, 350, 73, 39],⟨areaIndex (2,3,7),true,(75029/500000)⟩⟩,
   .regular ⟨.polynomial 72,[14, 317, 351, 4, 40],⟨areaIndex (3,4,7),true,(109513/1000000)⟩⟩, .regular ⟨.polynomial 14,[331, 311, 330, 3, 285],⟨areaIndex (4,5,7),true,(81269/500000)⟩⟩,
   .regular ⟨.polynomial 74,[64, 309, 14, 328, 37],⟨areaIndex (0,5,8),true,(36433/250000)⟩⟩, .regular ⟨.polynomial 17,[359, 323, 61, 330, 48],⟨areaIndex (0,5,6),true,(291061/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[360, 7, 62, 328, 49],⟨areaIndex (0,6,8),true,(48907/250000)⟩⟩, .regular ⟨.polynomial 76,[361, 8, 63, 329, 20],⟨areaIndex (2,3,6),true,(49073/250000)⟩⟩,
   .regular ⟨.polynomial 77,[348, 326, 343, 333, 51],⟨areaIndex (1,5,6),true,(205081/1000000)⟩⟩, .regular ⟨.polynomial 78,[344, 23, 10, 369, 16, 363, 308],⟨areaIndex (1,6,8),true,(115163/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(115163/1000000)⟩, ⟨areaIndex (1,5,6),true,(205081/1000000)⟩, ⟨areaIndex (2,3,6),true,(49073/250000)⟩,
   ⟨areaIndex (0,6,8),true,(48907/250000)⟩, ⟨areaIndex (0,5,6),true,(291061/1000000)⟩, ⟨areaIndex (0,5,8),true,(36433/250000)⟩,
   ⟨areaIndex (4,5,7),true,(81269/500000)⟩, ⟨areaIndex (3,4,7),true,(109513/1000000)⟩, ⟨areaIndex (2,3,7),true,(75029/500000)⟩,
   ⟨areaIndex (2,4,6),true,(154153/1000000)⟩, ⟨areaIndex (4,5,9),true,(69707/200000)⟩, ⟨areaIndex (3,6,8),true,(10243/31250)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 22,[26, 342, 337, 55, 65, 350, 45],⟨areaIndex (1,4,6),true,(82223/500000)⟩⟩, .regular ⟨.polynomial 24,[73, 338, 345, 27, 360, 20, 296],⟨areaIndex (0,1,7),true,(296259/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[68, 339, 327, 28, 361, 11, 297],⟨areaIndex (0,6,7),true,(59707/250000)⟩⟩, .regular ⟨.polynomial 79,[28, 337, 346, 73, 359, 66, 60],⟨areaIndex (0,1,8),true,(172509/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[363, 338, 327, 74, 362, 18, 241],⟨areaIndex (0,7,8),true,(94249/1000000)⟩⟩, .regular ⟨.polynomial 80,[363, 18, 326, 75, 26, 339, 242],⟨areaIndex (0,8,9),true,(224457/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[25, 319, 349, 19, 68, 16, 302],⟨areaIndex (2,4,8),true,(189873/1000000)⟩⟩, .regular ⟨.polynomial 83,[23, 322, 337, 63, 345, 330, 244],⟨areaIndex (4,7,8),true,(104019/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[80, 318, 305],⟨areaIndex (0,3,5),false,(864957/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 368, 353],⟨areaIndex (0,1,3),true,(482259/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[6, 366, 353],⟨areaIndex (0,1,4),true,(358509/1000000)⟩⟩, .regular ⟨.polynomial 98,[375, 77, 13],⟨areaIndex (0,2,3),true,(356119/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(356119/500000)⟩, ⟨areaIndex (0,1,4),true,(358509/1000000)⟩, ⟨areaIndex (0,1,3),true,(482259/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(864957/1000000)⟩, ⟨areaIndex (4,7,8),true,(104019/1000000)⟩, ⟨areaIndex (2,4,8),true,(189873/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(224457/1000000)⟩, ⟨areaIndex (0,7,8),true,(94249/1000000)⟩, ⟨areaIndex (0,1,8),true,(172509/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(59707/250000)⟩, ⟨areaIndex (0,1,7),true,(296259/1000000)⟩, ⟨areaIndex (1,4,6),true,(82223/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 99,[320, 82, 350],⟨areaIndex (0,4,5),true,(111369/1000000)⟩⟩, .regular ⟨.polynomial 34,[377, 17, 348],⟨areaIndex (0,2,5),true,(477061/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[378, 11, 44],⟨areaIndex (0,2,7),true,(44099/100000)⟩⟩, .regular ⟨.polynomial 36,[379, 18, 347],⟨areaIndex (0,2,8),true,(95407/250000)⟩⟩,
   .regular ⟨.polynomial 85,[64, 20, 344],⟨areaIndex (0,3,5),true,(426247/1000000)⟩⟩, .regular ⟨.polynomial 39,[376, 14, 342],⟨areaIndex (0,3,6),true,(106207/250000)⟩⟩,
   .regular ⟨.polynomial 86,[374, 13, 10],⟨areaIndex (0,4,7),true,(72817/250000)⟩⟩, .regular ⟨.polynomial 87,[24, 14, 334],⟨areaIndex (0,5,7),true,(332981/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[370, 21, 355],⟨areaIndex (1,2,5),true,(391081/1000000)⟩⟩, .regular ⟨.polynomial 88,[371, 21, 353],⟨areaIndex (1,2,8),true,(301163/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 359, 29],⟨areaIndex (2,3,4),true,(352571/1000000)⟩⟩, .regular ⟨.polynomial 91,[30, 348, 69],⟨areaIndex (3,4,6),true,(82689/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(82689/250000)⟩, ⟨areaIndex (2,3,4),true,(352571/1000000)⟩, ⟨areaIndex (1,2,8),true,(301163/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(391081/1000000)⟩, ⟨areaIndex (0,5,7),true,(332981/1000000)⟩, ⟨areaIndex (0,4,7),true,(72817/250000)⟩,
   ⟨areaIndex (0,3,6),true,(106207/250000)⟩, ⟨areaIndex (0,3,5),true,(426247/1000000)⟩, ⟨areaIndex (0,2,8),true,(95407/250000)⟩,
   ⟨areaIndex (0,2,7),true,(44099/100000)⟩, ⟨areaIndex (0,2,5),true,(477061/1000000)⟩, ⟨areaIndex (0,4,5),true,(111369/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[30, 342, 338],⟨areaIndex (4,5,9),true,(174269/500000)⟩⟩, .regular ⟨.polynomial 92,[17, 343, 337],⟨areaIndex (4,8,9),true,(290019/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3],⟨areaIndex (2,4,5),false,(647429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[338, 370, 383, 23, 12, 45, 364],⟨areaIndex (2,7,8),true,(85069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,0,1, false⟩,[337, 30, 10, 392, 398, 18],⟨areaIndex (0,1,6),true,(96649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,8, true⟩,[338, 31, 11, 393, 13, 387],⟨areaIndex (0,6,8),true,(24457/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[339, 32, 12, 394, 339],⟨areaIndex (2,3,6),false,(71001/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,3,4, true⟩,[340, 33, 13, 395, 335, 326],⟨areaIndex (3,4,6),false,(251949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,6, false⟩,[340, 25, 388, 16, 80, 34, 0],⟨areaIndex (3,6,8),false,(451911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, false⟩,[341, 26, 389, 17, 335, 326, 322],⟨areaIndex (3,8,9),false,(285551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, false⟩,[342, 27, 390, 18, 334, 326],⟨areaIndex (4,8,9),false,(55181/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,5, true⟩,[342, 370, 39, 399, 26, 272],⟨areaIndex (3,5,6),false,(197517/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,6),false,(197517/250000)⟩, ⟨areaIndex (4,8,9),false,(55181/125000)⟩, ⟨areaIndex (3,8,9),false,(285551/500000)⟩,
   ⟨areaIndex (3,6,8),false,(451911/1000000)⟩, ⟨areaIndex (3,4,6),false,(251949/500000)⟩, ⟨areaIndex (2,3,6),false,(71001/200000)⟩,
   ⟨areaIndex (0,6,8),true,(24457/125000)⟩, ⟨areaIndex (0,1,6),true,(96649/1000000)⟩, ⟨areaIndex (2,7,8),true,(85069/500000)⟩,
   ⟨areaIndex (2,4,5),false,(647429/1000000)⟩, ⟨areaIndex (4,8,9),true,(290019/1000000)⟩, ⟨areaIndex (4,5,9),true,(174269/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 6,0,3, false⟩,[75, 368, 6, 400, 345, 394],⟨areaIndex (0,3,6),false,(139289/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,4, false⟩,[76, 369, 7, 401, 63, 30],⟨areaIndex (2,4,6),true,(19349/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,9, true⟩,[77, 370, 8, 402, 59, 377, 359],⟨areaIndex (3,6,9),true,(173379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[78, 371, 9, 403, 20, 376, 31],⟨areaIndex (4,6,7),true,(32233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[3, 365, 37, 399, 349, 346],⟨areaIndex (0,2,7),false,(30979/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[4, 366, 38, 400, 29, 43],⟨areaIndex (2,3,7),true,(151651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[5, 367, 39, 401, 28, 279, 377],⟨areaIndex (2,5,7),false,(101811/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[6, 368, 40, 402, 65, 19],⟨areaIndex (3,4,7),true,(27503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[7, 369, 41, 403, 27, 372],⟨areaIndex (3,5,7),true,(18699/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,5,6, true⟩,[8, 370, 42, 404, 49, 9],⟨areaIndex (5,6,7),false,(47773/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, true⟩,[346, 20, 40, 402, 354, 351],⟨areaIndex (0,2,8),false,(540863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[346, 49, 392, 397, 390, 40, 80],⟨areaIndex (4,6,8),true,(5643/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(5643/50000)⟩, ⟨areaIndex (0,2,8),false,(540863/1000000)⟩, ⟨areaIndex (5,6,7),false,(47773/100000)⟩,
   ⟨areaIndex (3,5,7),true,(18699/100000)⟩, ⟨areaIndex (3,4,7),true,(27503/250000)⟩, ⟨areaIndex (2,5,7),false,(101811/200000)⟩,
   ⟨areaIndex (2,3,7),true,(151651/1000000)⟩, ⟨areaIndex (0,2,7),false,(30979/50000)⟩, ⟨areaIndex (4,6,7),true,(32233/250000)⟩,
   ⟨areaIndex (3,6,9),true,(173379/1000000)⟩, ⟨areaIndex (2,4,6),true,(19349/125000)⟩, ⟨areaIndex (0,3,6),false,(139289/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[343, 4, 385, 6, 26, 65, 391],⟨areaIndex (1,7,8),true,(3817/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[344, 5, 386, 7, 381, 60, 1],⟨areaIndex (6,7,8),true,(142507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[7, 365, 22, 384, 36, 30],⟨areaIndex (0,5,8),true,(147987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 366, 23, 385, 28, 381, 7],⟨areaIndex (3,4,8),true,(143529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[20, 12, 377, 8, 391, 67, 383],⟨areaIndex (2,7,9),true,(135051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[17, 369, 64, 81, 392, 66, 384],⟨areaIndex (2,8,9),true,(221141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,3,9, true⟩,[21, 4, 377, 379, 15, 375],⟨areaIndex (3,7,9),true,(11637/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[21, 367, 0, 378, 57, 387, 386],⟨areaIndex (2,6,7),true,(5491/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[21, 368, 374, 48, 411, 50],⟨areaIndex (0,7,9),true,(193491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[11, 7, 372, 373, 385, 12],⟨areaIndex (3,5,8),true,(85751/500000)⟩⟩,
   .regular ⟨.polynomial 55,[390, 10],⟨areaIndex (0,2,4),true,(71271/100000)⟩⟩, .regular ⟨.polynomial 100,[54, 371],⟨areaIndex (0,4,9),true,(694099/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(694099/1000000)⟩, ⟨areaIndex (0,2,4),true,(71271/100000)⟩, ⟨areaIndex (3,5,8),true,(85751/500000)⟩,
   ⟨areaIndex (0,7,9),true,(193491/1000000)⟩, ⟨areaIndex (2,6,7),true,(5491/50000)⟩, ⟨areaIndex (3,7,9),true,(11637/125000)⟩,
   ⟨areaIndex (2,8,9),true,(221141/1000000)⟩, ⟨areaIndex (2,7,9),true,(135051/1000000)⟩, ⟨areaIndex (3,4,8),true,(143529/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(147987/1000000)⟩, ⟨areaIndex (6,7,8),true,(142507/1000000)⟩, ⟨areaIndex (1,7,8),true,(3817/20000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 101,[424, 42, 62],⟨areaIndex (0,2,3),true,(17853/25000)⟩⟩, .regular ⟨.polynomial 57,[425, 31, 393],⟨areaIndex (0,2,8),true,(47707/125000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 426, 394],⟨areaIndex (0,6,8),false,(354863/1000000)⟩⟩, .regular ⟨.polynomial 58,[421, 419, 11],⟨areaIndex (0,3,4),true,(329529/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[423, 7, 9],⟨areaIndex (0,3,9),true,(379587/1000000)⟩⟩, .regular ⟨.polynomial 61,[14, 60, 380],⟨areaIndex (0,5,7),true,(83809/250000)⟩⟩,
   .regular ⟨.polynomial 93,[416, 65, 28],⟨areaIndex (1,2,4),true,(206119/500000)⟩⟩, .regular ⟨.polynomial 62,[417, 409, 11],⟨areaIndex (1,2,7),true,(14791/50000)⟩⟩,
   .regular ⟨.polynomial 64,[412, 19, 391],⟨areaIndex (1,3,8),true,(7537/20000)⟩⟩, .regular ⟨.polynomial 5,[27, 406, 25],⟨areaIndex (2,3,4),true,(354663/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[407, 17, 388],⟨areaIndex (2,4,9),true,(321051/1000000)⟩⟩, .regular ⟨.polynomial 95,[405, 43, 386],⟨areaIndex (2,5,7),true,(178069/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(178069/500000)⟩, ⟨areaIndex (2,4,9),true,(321051/1000000)⟩, ⟨areaIndex (2,3,4),true,(354663/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(7537/20000)⟩, ⟨areaIndex (1,2,7),true,(14791/50000)⟩, ⟨areaIndex (1,2,4),true,(206119/500000)⟩,
   ⟨areaIndex (0,5,7),true,(83809/250000)⟩, ⟨areaIndex (0,3,9),true,(379587/1000000)⟩, ⟨areaIndex (0,3,4),true,(329529/1000000)⟩,
   ⟨areaIndex (0,6,8),false,(354863/1000000)⟩, ⟨areaIndex (0,2,8),true,(47707/125000)⟩, ⟨areaIndex (0,2,3),true,(17853/25000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 67,[406, 18, 385],⟨areaIndex (2,5,9),true,(407141/1000000)⟩⟩, .regular ⟨.polynomial 68,[29, 398, 33],⟨areaIndex (3,4,6),true,(41493/125000)⟩⟩,
   .regular ⟨.polynomial 69,[399, 397, 24],⟨areaIndex (3,6,8),true,(328507/1000000)⟩⟩, .regular ⟨.polynomial 102,[398, 20, 387],⟨areaIndex (3,8,9),true,(34887/125000)⟩⟩,
   .regular ⟨.polynomial 71,[17, 408, 440, 69, 29],⟨areaIndex (2,4,6),true,(38799/250000)⟩⟩, .regular ⟨.polynomial 94,[16, 402, 436, 79, 40],⟨areaIndex (2,3,7),true,(30393/200000)⟩⟩,
   .regular ⟨.polynomial 72,[14, 403, 437, 4, 41],⟨areaIndex (3,4,7),true,(27603/250000)⟩⟩, .regular ⟨.polynomial 103,[404, 3, 40, 402, 46],⟨areaIndex (3,7,9),true,(23279/250000)⟩⟩,
   .regular ⟨.polynomial 74,[66, 395, 14, 414, 37],⟨areaIndex (0,5,8),true,(148399/1000000)⟩⟩, .regular ⟨.polynomial 17,[445, 409, 63, 416, 50],⟨areaIndex (0,5,6),true,(293097/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[446, 7, 64, 414, 51],⟨areaIndex (0,6,8),true,(197349/1000000)⟩⟩, .regular ⟨.polynomial 76,[447, 8, 65, 415, 20],⟨areaIndex (2,3,6),true,(49357/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(49357/250000)⟩, ⟨areaIndex (0,6,8),true,(197349/1000000)⟩, ⟨areaIndex (0,5,6),true,(293097/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(148399/1000000)⟩, ⟨areaIndex (3,7,9),true,(23279/250000)⟩, ⟨areaIndex (3,4,7),true,(27603/250000)⟩,
   ⟨areaIndex (2,3,7),true,(30393/200000)⟩, ⟨areaIndex (2,4,6),true,(38799/250000)⟩, ⟨areaIndex (3,8,9),true,(34887/125000)⟩,
   ⟨areaIndex (3,6,8),true,(328507/1000000)⟩, ⟨areaIndex (3,4,6),true,(41493/125000)⟩, ⟨areaIndex (2,5,9),true,(407141/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 77,[434, 412, 429, 419, 53],⟨areaIndex (1,5,6),true,(25771/125000)⟩⟩, .regular ⟨.polynomial 78,[430, 23, 10, 455, 16, 449, 394],⟨areaIndex (1,6,8),true,(5791/50000)⟩⟩,
   .regular ⟨.polynomial 22,[27, 428, 423, 57, 67, 436, 45],⟨areaIndex (1,4,6),true,(33041/200000)⟩⟩, .regular ⟨.polynomial 24,[77, 424, 431, 28, 446, 20, 382],⟨areaIndex (0,1,7),true,(297829/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[70, 425, 413, 29, 447, 11, 383],⟨areaIndex (0,6,7),true,(119777/500000)⟩⟩, .regular ⟨.polynomial 79,[78, 423, 432, 75, 445, 68, 62],⟨areaIndex (0,1,8),true,(88101/500000)⟩⟩,
   .regular ⟨.polynomial 96,[449, 424, 413, 76, 448, 18, 327],⟨areaIndex (0,7,8),true,(11871/125000)⟩⟩, .regular ⟨.polynomial 80,[449, 18, 15, 77, 26, 425, 328],⟨areaIndex (0,8,9),true,(45493/200000)⟩⟩,
   .regular ⟨.polynomial 82,[25, 405, 435, 19, 70, 67, 388],⟨areaIndex (2,4,8),true,(191453/1000000)⟩⟩, .regular ⟨.polynomial 83,[23, 408, 423, 65, 431, 416, 330],⟨areaIndex (4,7,8),true,(52213/500000)⟩⟩,
   .regular ⟨.polynomial 104,[35, 408, 81, 41, 80, 412, 67],⟨areaIndex (0,7,9),true,(38827/200000)⟩⟩, .regular ⟨.polynomial 97,[85, 405, 392],⟨areaIndex (0,3,5),false,(860733/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(860733/1000000)⟩, ⟨areaIndex (0,7,9),true,(38827/200000)⟩, ⟨areaIndex (4,7,8),true,(52213/500000)⟩,
   ⟨areaIndex (2,4,8),true,(191453/1000000)⟩, ⟨areaIndex (0,8,9),true,(45493/200000)⟩, ⟨areaIndex (0,7,8),true,(11871/125000)⟩,
   ⟨areaIndex (0,1,8),true,(88101/500000)⟩, ⟨areaIndex (0,6,7),true,(119777/500000)⟩, ⟨areaIndex (0,1,7),true,(297829/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(33041/200000)⟩, ⟨areaIndex (1,6,8),true,(5791/50000)⟩, ⟨areaIndex (1,5,6),true,(25771/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 32,[8, 455, 440],⟨areaIndex (0,1,3),true,(483829/1000000)⟩⟩, .regular ⟨.polynomial 84,[7, 453, 440],⟨areaIndex (0,1,4),true,(181101/500000)⟩⟩,
   .regular ⟨.polynomial 98,[462, 80, 14],⟨areaIndex (0,2,3),true,(89407/125000)⟩⟩, .regular ⟨.polynomial 99,[407, 85, 437],⟨areaIndex (0,4,5),true,(58877/500000)⟩⟩,
   .regular ⟨.polynomial 34,[464, 18, 435],⟨areaIndex (0,2,5),true,(479097/1000000)⟩⟩, .regular ⟨.polynomial 35,[465, 12, 45],⟨areaIndex (0,2,7),true,(221187/500000)⟩⟩,
   .regular ⟨.polynomial 36,[466, 19, 434],⟨areaIndex (0,2,8),true,(383349/1000000)⟩⟩, .regular ⟨.polynomial 85,[66, 21, 431],⟨areaIndex (0,3,5),true,(429941/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[463, 15, 429],⟨areaIndex (0,3,6),true,(212777/500000)⟩⟩, .regular ⟨.polynomial 40,[464, 10, 25],⟨areaIndex (0,3,9),true,(380251/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[462, 23, 58],⟨areaIndex (0,4,6),true,(403209/1000000)⟩⟩, .regular ⟨.polynomial 86,[463, 16, 13],⟨areaIndex (0,4,7),true,(146197/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(146197/500000)⟩, ⟨areaIndex (0,4,6),true,(403209/1000000)⟩, ⟨areaIndex (0,3,9),true,(380251/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(212777/500000)⟩, ⟨areaIndex (0,3,5),true,(429941/1000000)⟩, ⟨areaIndex (0,2,8),true,(383349/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(221187/500000)⟩, ⟨areaIndex (0,2,5),true,(479097/1000000)⟩, ⟨areaIndex (0,4,5),true,(58877/500000)⟩,
   ⟨areaIndex (0,2,3),true,(89407/125000)⟩, ⟨areaIndex (0,1,4),true,(181101/500000)⟩, ⟨areaIndex (0,1,3),true,(483829/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 87,[27, 17, 423],⟨areaIndex (0,5,7),true,(336367/1000000)⟩⟩, .regular ⟨.polynomial 42,[459, 24, 444],⟨areaIndex (1,2,5),true,(49021/125000)⟩⟩,
   .regular ⟨.polynomial 88,[460, 24, 442],⟨areaIndex (1,2,8),true,(15091/50000)⟩⟩, .regular ⟨.polynomial 44,[33, 448, 32],⟨areaIndex (2,3,4),true,(355377/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[33, 437, 72],⟨areaIndex (3,4,6),true,(41543/125000)⟩⟩, .regular ⟨.polynomial 106,[436, 33, 425],⟨areaIndex (3,8,9),true,(69779/250000)⟩⟩,
   .regular ⟨.polynomial 92,[20, 432, 426],⟨areaIndex (4,8,9),true,(145213/500000)⟩⟩, .regular ⟨.polynomial 51,[3],⟨areaIndex (2,4,5),false,(644623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[427, 459, 472, 26, 14, 48, 453],⟨areaIndex (2,7,8),true,(21303/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,1, false⟩,[426, 33, 12, 481, 487, 20],⟨areaIndex (0,1,6),true,(48447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[427, 34, 13, 482, 427],⟨areaIndex (2,3,6),false,(354279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,3,4, true⟩,[428, 35, 14, 483, 423, 414],⟨areaIndex (3,4,6),false,(62973/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,6),false,(62973/125000)⟩, ⟨areaIndex (2,3,6),false,(354279/1000000)⟩, ⟨areaIndex (0,1,6),true,(48447/500000)⟩,
   ⟨areaIndex (2,7,8),true,(21303/125000)⟩, ⟨areaIndex (2,4,5),false,(644623/1000000)⟩, ⟨areaIndex (4,8,9),true,(145213/500000)⟩,
   ⟨areaIndex (3,8,9),true,(69779/250000)⟩, ⟨areaIndex (3,4,6),true,(41543/125000)⟩, ⟨areaIndex (2,3,4),true,(355377/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(15091/50000)⟩, ⟨areaIndex (1,2,5),true,(49021/125000)⟩, ⟨areaIndex (0,5,7),true,(336367/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 6,3,5, true⟩,[428, 43, 13, 484, 24, 357, 450],⟨areaIndex (3,5,6),false,(197387/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,6, false⟩,[429, 28, 477, 18, 84, 37, 1],⟨areaIndex (3,6,8),false,(450893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, false⟩,[430, 29, 478, 19, 424, 415, 411],⟨areaIndex (3,8,9),false,(570351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, false⟩,[431, 30, 479, 20, 423, 415],⟨areaIndex (4,8,9),false,(439679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,0,3, false⟩,[77, 456, 41, 488, 433, 482],⟨areaIndex (0,3,6),false,(556679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,4, false⟩,[78, 457, 42, 489, 66, 32],⟨areaIndex (2,4,6),true,(38867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,9, true⟩,[79, 458, 43, 490, 20, 465, 12],⟨areaIndex (3,6,9),true,(87197/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[80, 459, 44, 491, 19, 464, 33],⟨areaIndex (4,6,7),true,(129249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[3, 453, 39, 487, 437, 434],⟨areaIndex (0,2,7),false,(619363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[4, 454, 40, 488, 30, 45],⟨areaIndex (2,3,7),true,(76237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[5, 455, 41, 489, 29, 367, 465],⟨areaIndex (2,5,7),false,(254187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[6, 456, 42, 490, 67, 18],⟨areaIndex (3,4,7),true,(110573/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(110573/1000000)⟩, ⟨areaIndex (2,5,7),false,(254187/500000)⟩, ⟨areaIndex (2,3,7),true,(76237/500000)⟩,
   ⟨areaIndex (0,2,7),false,(619363/1000000)⟩, ⟨areaIndex (4,6,7),true,(129249/1000000)⟩, ⟨areaIndex (3,6,9),true,(87197/500000)⟩,
   ⟨areaIndex (2,4,6),true,(38867/250000)⟩, ⟨areaIndex (0,3,6),false,(556679/1000000)⟩, ⟨areaIndex (4,8,9),false,(439679/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(570351/1000000)⟩, ⟨areaIndex (3,6,8),false,(450893/1000000)⟩, ⟨areaIndex (3,5,6),false,(197387/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[7, 457, 43, 491, 28, 460],⟨areaIndex (3,5,7),true,(23471/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,5,6, true⟩,[8, 458, 44, 492, 51, 12],⟨areaIndex (5,6,7),false,(59597/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, true⟩,[434, 19, 42, 490, 442, 439],⟨areaIndex (0,2,8),false,(540467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[434, 51, 480, 485, 478, 42, 83],⟨areaIndex (4,6,8),true,(113239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[431, 4, 473, 6, 25, 67, 479],⟨areaIndex (1,7,8),true,(191607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[432, 5, 474, 7, 469, 62, 1],⟨areaIndex (6,7,8),true,(14279/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[7, 453, 21, 472, 37, 29],⟨areaIndex (0,5,8),true,(149177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 454, 22, 473, 27, 469, 7],⟨areaIndex (3,4,8),true,(36053/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[20, 12, 465, 8, 479, 69, 471],⟨areaIndex (2,7,9),true,(67549/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[20, 457, 66, 83, 480, 68, 472],⟨areaIndex (2,8,9),true,(27963/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,3,9, true⟩,[20, 4, 465, 467, 15, 28],⟨areaIndex (3,7,9),true,(93539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[20, 455, 0, 466, 59, 475, 474],⟨areaIndex (2,6,7),true,(110027/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(110027/1000000)⟩, ⟨areaIndex (3,7,9),true,(93539/1000000)⟩, ⟨areaIndex (2,8,9),true,(27963/125000)⟩,
   ⟨areaIndex (2,7,9),true,(67549/500000)⟩, ⟨areaIndex (3,4,8),true,(36053/250000)⟩, ⟨areaIndex (0,5,8),true,(149177/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(14279/100000)⟩, ⟨areaIndex (1,7,8),true,(191607/1000000)⟩, ⟨areaIndex (4,6,8),true,(113239/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(540467/1000000)⟩, ⟨areaIndex (5,6,7),false,(59597/125000)⟩, ⟨areaIndex (3,5,7),true,(23471/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[20, 456, 462, 50, 84, 52],⟨areaIndex (0,7,9),true,(194927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[11, 7, 460, 461, 473, 12],⟨areaIndex (3,5,8),true,(171997/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[478, 10],⟨areaIndex (0,2,4),true,(713089/1000000)⟩⟩, .regular ⟨.polynomial 101,[511, 42, 63],⟨areaIndex (0,2,3),true,(357991/500000)⟩⟩,
   .regular ⟨.polynomial 57,[13, 512, 480],⟨areaIndex (0,6,8),false,(354467/1000000)⟩⟩, .regular ⟨.polynomial 58,[507, 505, 9],⟨areaIndex (0,3,4),true,(82553/250000)⟩⟩,
   .regular ⟨.polynomial 60,[509, 5, 7],⟨areaIndex (0,3,9),true,(190733/500000)⟩⟩, .regular ⟨.polynomial 61,[12, 60, 466],⟨areaIndex (0,5,7),true,(67429/200000)⟩⟩,
   .regular ⟨.polynomial 93,[502, 65, 26],⟨areaIndex (1,2,4),true,(413673/1000000)⟩⟩, .regular ⟨.polynomial 62,[503, 495, 9],⟨areaIndex (1,2,7),true,(296027/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[498, 17, 477],⟨areaIndex (1,3,8),true,(377607/1000000)⟩⟩, .regular ⟨.polynomial 5,[25, 492, 23],⟨areaIndex (2,3,4),true,(356047/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(356047/1000000)⟩, ⟨areaIndex (1,3,8),true,(377607/1000000)⟩, ⟨areaIndex (1,2,7),true,(296027/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(413673/1000000)⟩, ⟨areaIndex (0,5,7),true,(67429/200000)⟩, ⟨areaIndex (0,3,9),true,(190733/500000)⟩,
   ⟨areaIndex (0,3,4),true,(82553/250000)⟩, ⟨areaIndex (0,6,8),false,(354467/1000000)⟩, ⟨areaIndex (0,2,3),true,(357991/500000)⟩,
   ⟨areaIndex (0,2,4),true,(713089/1000000)⟩, ⟨areaIndex (3,5,8),true,(171997/1000000)⟩, ⟨areaIndex (0,7,9),true,(194927/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 66,[493, 15, 474],⟨areaIndex (2,4,9),true,(160549/500000)⟩⟩, .regular ⟨.polynomial 95,[491, 40, 472],⟨areaIndex (2,5,7),true,(44553/125000)⟩⟩,
   .regular ⟨.polynomial 67,[492, 16, 471],⟨areaIndex (2,5,9),true,(51213/125000)⟩⟩, .regular ⟨.polynomial 68,[27, 484, 31],⟨areaIndex (3,4,6),true,(166411/500000)⟩⟩,
   .regular ⟨.polynomial 69,[485, 483, 22],⟨areaIndex (3,6,8),true,(32879/100000)⟩⟩, .regular ⟨.polynomial 102,[484, 18, 473],⟨areaIndex (3,8,9),true,(279539/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[15, 494, 526, 69, 27],⟨areaIndex (2,4,6),true,(155647/1000000)⟩⟩, .regular ⟨.polynomial 94,[15, 488, 522, 79, 38],⟨areaIndex (2,3,7),true,(38149/250000)⟩⟩,
   .regular ⟨.polynomial 72,[14, 489, 523, 4, 39],⟨areaIndex (3,4,7),true,(110767/1000000)⟩⟩, .regular ⟨.polynomial 103,[490, 3, 38, 488, 43],⟨areaIndex (3,7,9),true,(93627/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[65, 481, 14, 500, 35],⟨areaIndex (0,5,8),true,(3733/25000)⟩⟩, .regular ⟨.polynomial 17,[531, 495, 62, 502, 48],⟨areaIndex (0,5,6),true,(4592/15625)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(4592/15625)⟩, ⟨areaIndex (0,5,8),true,(3733/25000)⟩, ⟨areaIndex (3,7,9),true,(93627/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(110767/1000000)⟩, ⟨areaIndex (2,3,7),true,(38149/250000)⟩, ⟨areaIndex (2,4,6),true,(155647/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(279539/1000000)⟩, ⟨areaIndex (3,6,8),true,(32879/100000)⟩, ⟨areaIndex (3,4,6),true,(166411/500000)⟩,
   ⟨areaIndex (2,5,9),true,(51213/125000)⟩, ⟨areaIndex (2,5,7),true,(44553/125000)⟩, ⟨areaIndex (2,4,9),true,(160549/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 76,[532, 7, 63, 500, 49],⟨areaIndex (0,6,8),true,(198019/1000000)⟩⟩, .regular ⟨.polynomial 76,[533, 8, 64, 501, 20],⟨areaIndex (2,3,6),true,(98957/500000)⟩⟩,
   .regular ⟨.polynomial 77,[520, 498, 515, 505, 51],⟨areaIndex (1,5,6),true,(206591/1000000)⟩⟩, .regular ⟨.polynomial 78,[516, 68, 10, 541, 16, 535, 480],⟨areaIndex (1,6,8),true,(7257/62500)⟩⟩,
   .regular ⟨.polynomial 22,[25, 514, 509, 54, 64, 522, 43],⟨areaIndex (1,4,6),true,(82763/500000)⟩⟩, .regular ⟨.polynomial 24,[76, 510, 517, 26, 532, 20, 468],⟨areaIndex (0,1,7),true,(37307/125000)⟩⟩,
   .regular ⟨.polynomial 25,[69, 511, 499, 27, 533, 11, 469],⟨areaIndex (0,6,7),true,(119921/500000)⟩⟩, .regular ⟨.polynomial 79,[77, 509, 518, 74, 531, 65, 59],⟨areaIndex (0,1,8),true,(5561/31250)⟩⟩,
   .regular ⟨.polynomial 96,[535, 510, 499, 75, 534, 18, 413],⟨areaIndex (0,7,8),true,(47603/500000)⟩⟩, .regular ⟨.polynomial 80,[535, 18, 15, 76, 26, 511, 414],⟨areaIndex (0,8,9),true,(228781/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[25, 491, 521, 19, 67, 153, 474],⟨areaIndex (2,4,8),true,(24011/125000)⟩⟩, .regular ⟨.polynomial 83,[23, 494, 509, 62, 517, 502, 416],⟨areaIndex (4,7,8),true,(104597/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(104597/1000000)⟩, ⟨areaIndex (2,4,8),true,(24011/125000)⟩, ⟨areaIndex (0,8,9),true,(228781/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(47603/500000)⟩, ⟨areaIndex (0,1,8),true,(5561/31250)⟩, ⟨areaIndex (0,6,7),true,(119921/500000)⟩,
   ⟨areaIndex (0,1,7),true,(37307/125000)⟩, ⟨areaIndex (1,4,6),true,(82763/500000)⟩, ⟨areaIndex (1,6,8),true,(7257/62500)⟩,
   ⟨areaIndex (1,5,6),true,(206591/1000000)⟩, ⟨areaIndex (2,3,6),true,(98957/500000)⟩, ⟨areaIndex (0,6,8),true,(198019/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 104,[33, 494, 80, 39, 79, 498, 64],⟨areaIndex (0,7,9),true,(7867/40000)⟩⟩, .regular ⟨.polynomial 97,[84, 491, 478],⟨areaIndex (0,3,5),false,(859163/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 541, 526],⟨areaIndex (0,1,3),true,(60557/125000)⟩⟩, .regular ⟨.polynomial 84,[7, 539, 526],⟨areaIndex (0,1,4),true,(22747/62500)⟩⟩,
   .regular ⟨.polynomial 98,[548, 79, 14],⟨areaIndex (0,2,3),true,(179117/250000)⟩⟩, .regular ⟨.polynomial 99,[493, 84, 523],⟨areaIndex (0,4,5),true,(11979/100000)⟩⟩,
   .regular ⟨.polynomial 34,[550, 18, 521],⟨areaIndex (0,2,5),true,(29993/62500)⟩⟩, .regular ⟨.polynomial 35,[551, 12, 43],⟨areaIndex (0,2,7),true,(442869/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[552, 19, 520],⟨areaIndex (0,2,8),true,(384019/1000000)⟩⟩, .regular ⟨.polynomial 85,[64, 21, 517],⟨areaIndex (0,3,5),true,(431209/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[549, 15, 515],⟨areaIndex (0,3,6),true,(212921/500000)⟩⟩, .regular ⟨.polynomial 40,[550, 10, 25],⟨areaIndex (0,3,9),true,(191651/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(191651/500000)⟩, ⟨areaIndex (0,3,6),true,(212921/500000)⟩, ⟨areaIndex (0,3,5),true,(431209/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(384019/1000000)⟩, ⟨areaIndex (0,2,7),true,(442869/1000000)⟩, ⟨areaIndex (0,2,5),true,(29993/62500)⟩,
   ⟨areaIndex (0,4,5),true,(11979/100000)⟩, ⟨areaIndex (0,2,3),true,(179117/250000)⟩, ⟨areaIndex (0,1,4),true,(22747/62500)⟩,
   ⟨areaIndex (0,1,3),true,(60557/125000)⟩, ⟨areaIndex (0,3,5),false,(859163/1000000)⟩, ⟨areaIndex (0,7,9),true,(7867/40000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 105,[548, 23, 56],⟨areaIndex (0,4,6),true,(202129/500000)⟩⟩, .regular ⟨.polynomial 86,[549, 16, 13],⟨areaIndex (0,4,7),true,(292803/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[27, 17, 509],⟨areaIndex (0,5,7),true,(168763/500000)⟩⟩, .regular ⟨.polynomial 42,[545, 24, 530],⟨areaIndex (1,2,5),true,(392591/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[546, 24, 528],⟨areaIndex (1,2,8),true,(9441/31250)⟩⟩, .regular ⟨.polynomial 44,[33, 534, 32],⟨areaIndex (2,3,4),true,(356363/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[33, 523, 70],⟨areaIndex (3,4,6),true,(41627/125000)⟩⟩, .regular ⟨.polynomial 106,[522, 33, 511],⟨areaIndex (3,8,9),true,(279627/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[20, 518, 512],⟨areaIndex (4,8,9),true,(290597/1000000)⟩⟩, .regular ⟨.polynomial 51,[3],⟨areaIndex (2,4,5),false,(643637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[513, 545, 558, 26, 14, 48, 539],⟨areaIndex (2,7,8),true,(85261/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,1, false⟩,[512, 33, 12, 567, 573, 20],⟨areaIndex (0,1,6),true,(96991/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(96991/1000000)⟩, ⟨areaIndex (2,7,8),true,(85261/500000)⟩, ⟨areaIndex (2,4,5),false,(643637/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(290597/1000000)⟩, ⟨areaIndex (3,8,9),true,(279627/1000000)⟩, ⟨areaIndex (3,4,6),true,(41627/125000)⟩,
   ⟨areaIndex (2,3,4),true,(356363/1000000)⟩, ⟨areaIndex (1,2,8),true,(9441/31250)⟩, ⟨areaIndex (1,2,5),true,(392591/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(168763/500000)⟩, ⟨areaIndex (0,4,7),true,(292803/1000000)⟩, ⟨areaIndex (0,4,6),true,(202129/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[513, 34, 13, 568, 513],⟨areaIndex (2,3,6),false,(353991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,3,4, true⟩,[514, 35, 14, 569, 509, 500],⟨areaIndex (3,4,6),false,(503739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 6,3,5, true⟩,[514, 43, 13, 570, 24, 443, 536],⟨areaIndex (3,5,6),false,(789237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,6, false⟩,[515, 28, 563, 18, 82, 37, 1],⟨areaIndex (3,6,8),false,(56321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, false⟩,[516, 29, 564, 19, 510, 501, 497],⟨areaIndex (3,8,9),false,(570059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,3, false⟩,[74, 541, 40, 573, 518, 567],⟨areaIndex (0,3,6),false,(17389/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,2,4, false⟩,[75, 542, 41, 574, 63, 31],⟨areaIndex (2,4,6),true,(38939/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,3,9, true⟩,[76, 543, 42, 575, 19, 550, 11],⟨areaIndex (3,6,9),true,(87533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[77, 544, 43, 576, 18, 549, 32],⟨areaIndex (4,6,7),true,(4043/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[3, 538, 38, 572, 522, 519],⟨areaIndex (0,2,7),false,(619257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[4, 539, 39, 573, 29, 44],⟨areaIndex (2,3,7),true,(76411/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[5, 540, 40, 574, 28, 452, 550],⟨areaIndex (2,5,7),false,(127019/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(127019/250000)⟩, ⟨areaIndex (2,3,7),true,(76411/500000)⟩, ⟨areaIndex (0,2,7),false,(619257/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(4043/31250)⟩, ⟨areaIndex (3,6,9),true,(87533/500000)⟩, ⟨areaIndex (2,4,6),true,(38939/250000)⟩,
   ⟨areaIndex (0,3,6),false,(17389/31250)⟩, ⟨areaIndex (3,8,9),false,(570059/1000000)⟩, ⟨areaIndex (3,6,8),false,(56321/125000)⟩,
   ⟨areaIndex (3,5,6),false,(789237/1000000)⟩, ⟨areaIndex (3,4,6),false,(503739/1000000)⟩, ⟨areaIndex (2,3,6),false,(353991/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[6, 541, 41, 575, 66, 17],⟨areaIndex (3,4,7),true,(55423/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[7, 542, 42, 576, 27, 545],⟨areaIndex (3,5,7),true,(188057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,5,6, true⟩,[8, 543, 43, 577, 50, 11],⟨areaIndex (5,6,7),false,(476307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, true⟩,[519, 18, 41, 575, 527, 524],⟨areaIndex (0,2,8),false,(5403/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[519, 50, 565, 570, 563, 41, 80],⟨areaIndex (4,6,8),true,(56709/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[516, 4, 558, 6, 24, 66, 564],⟨areaIndex (1,7,8),true,(95963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[517, 5, 559, 7, 554, 61, 1],⟨areaIndex (6,7,8),true,(142911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[7, 538, 20, 557, 36, 28],⟨areaIndex (0,5,8),true,(74811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 539, 21, 558, 26, 554, 7],⟨areaIndex (3,4,8),true,(144473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[19, 12, 550, 8, 564, 68, 556],⟨areaIndex (2,7,9),true,(135111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[19, 542, 65, 80, 565, 67, 557],⟨areaIndex (2,8,9),true,(28117/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,3,9, true⟩,[19, 4, 550, 552, 15, 27],⟨areaIndex (3,7,9),true,(93851/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(93851/1000000)⟩, ⟨areaIndex (2,8,9),true,(28117/125000)⟩, ⟨areaIndex (2,7,9),true,(135111/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(144473/1000000)⟩, ⟨areaIndex (0,5,8),true,(74811/500000)⟩, ⟨areaIndex (6,7,8),true,(142911/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(95963/500000)⟩, ⟨areaIndex (4,6,8),true,(56709/500000)⟩, ⟨areaIndex (0,2,8),false,(5403/10000)⟩,
   ⟨areaIndex (5,6,7),false,(476307/1000000)⟩, ⟨areaIndex (3,5,7),true,(188057/1000000)⟩, ⟨areaIndex (3,4,7),true,(55423/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[19, 540, 0, 551, 58, 560, 559],⟨areaIndex (2,6,7),true,(22023/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[10, 6, 544, 545, 557, 11],⟨areaIndex (3,5,8),true,(172223/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[562, 9],⟨areaIndex (0,2,4),true,(178317/250000)⟩⟩, .regular ⟨.polynomial 101,[595, 40, 61],⟨areaIndex (0,2,3),true,(179189/250000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 596, 564],⟨areaIndex (0,6,8),false,(3543/10000)⟩⟩, .regular ⟨.polynomial 58,[591, 589, 8],⟨areaIndex (0,3,4),true,(330473/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[593, 53, 6],⟨areaIndex (0,3,9),true,(191763/500000)⟩⟩, .regular ⟨.polynomial 61,[11, 58, 550],⟨areaIndex (0,5,7),true,(84457/250000)⟩⟩,
   .regular ⟨.polynomial 93,[586, 63, 25],⟨areaIndex (1,2,4),true,(207141/500000)⟩⟩, .regular ⟨.polynomial 62,[587, 579, 8],⟨areaIndex (1,2,7),true,(59223/200000)⟩⟩,
   .regular ⟨.polynomial 64,[582, 16, 561],⟨areaIndex (1,3,8),true,(188963/500000)⟩⟩, .regular ⟨.polynomial 5,[24, 576, 22],⟨areaIndex (2,3,4),true,(89167/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(89167/250000)⟩, ⟨areaIndex (1,3,8),true,(188963/500000)⟩, ⟨areaIndex (1,2,7),true,(59223/200000)⟩,
   ⟨areaIndex (1,2,4),true,(207141/500000)⟩, ⟨areaIndex (0,5,7),true,(84457/250000)⟩, ⟨areaIndex (0,3,9),true,(191763/500000)⟩,
   ⟨areaIndex (0,3,4),true,(330473/1000000)⟩, ⟨areaIndex (0,6,8),false,(3543/10000)⟩, ⟨areaIndex (0,2,3),true,(179189/250000)⟩,
   ⟨areaIndex (0,2,4),true,(178317/250000)⟩, ⟨areaIndex (3,5,8),true,(172223/1000000)⟩, ⟨areaIndex (2,6,7),true,(22023/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 66,[577, 14, 558],⟨areaIndex (2,4,9),true,(321111/1000000)⟩⟩, .regular ⟨.polynomial 95,[575, 38, 556],⟨areaIndex (2,5,7),true,(178261/500000)⟩⟩,
   .regular ⟨.polynomial 67,[576, 15, 555],⟨areaIndex (2,5,9),true,(51367/125000)⟩⟩, .regular ⟨.polynomial 68,[26, 568, 30],⟨areaIndex (3,4,6),true,(166611/500000)⟩⟩,
   .regular ⟨.polynomial 69,[569, 567, 21],⟨areaIndex (3,6,8),true,(328911/1000000)⟩⟩, .regular ⟨.polynomial 102,[568, 17, 557],⟨areaIndex (3,8,9),true,(279851/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[15, 578, 610, 67, 26],⟨areaIndex (2,4,6),true,(31167/200000)⟩⟩, .regular ⟨.polynomial 94,[15, 572, 606, 77, 37],⟨areaIndex (2,3,7),true,(15287/100000)⟩⟩,
   .regular ⟨.polynomial 72,[14, 573, 607, 4, 38],⟨areaIndex (3,4,7),true,(27731/250000)⟩⟩, .regular ⟨.polynomial 103,[574, 3, 37, 572, 41],⟨areaIndex (3,7,9),true,(93897/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[63, 565, 14, 584, 34],⟨areaIndex (0,5,8),true,(149677/1000000)⟩⟩, .regular ⟨.polynomial 17,[615, 579, 60, 586, 46],⟨areaIndex (0,5,6),true,(294203/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(294203/1000000)⟩, ⟨areaIndex (0,5,8),true,(149677/1000000)⟩, ⟨areaIndex (3,7,9),true,(93897/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(27731/250000)⟩, ⟨areaIndex (2,3,7),true,(15287/100000)⟩, ⟨areaIndex (2,4,6),true,(31167/200000)⟩,
   ⟨areaIndex (3,8,9),true,(279851/1000000)⟩, ⟨areaIndex (3,6,8),true,(328911/1000000)⟩, ⟨areaIndex (3,4,6),true,(166611/500000)⟩,
   ⟨areaIndex (2,5,9),true,(51367/125000)⟩, ⟨areaIndex (2,5,7),true,(178261/500000)⟩, ⟨areaIndex (2,4,9),true,(321111/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 76,[616, 7, 61, 584, 47],⟨areaIndex (0,6,8),true,(198287/1000000)⟩⟩, .regular ⟨.polynomial 76,[617, 8, 62, 585, 20],⟨areaIndex (2,3,6),true,(99057/500000)⟩⟩,
   .regular ⟨.polynomial 77,[604, 582, 599, 589, 49],⟨areaIndex (1,5,6),true,(206759/1000000)⟩⟩, .regular ⟨.polynomial 78,[600, 66, 10, 625, 16, 619, 564],⟨areaIndex (1,6,8),true,(11623/100000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 598, 593, 52, 62, 606, 42],⟨areaIndex (1,4,6),true,(165657/1000000)⟩⟩, .regular ⟨.polynomial 24,[74, 594, 601, 26, 616, 20, 552],⟨areaIndex (0,1,7),true,(149359/500000)⟩⟩,
   .regular ⟨.polynomial 25,[67, 595, 583, 27, 617, 11, 553],⟨areaIndex (0,6,7),true,(59991/250000)⟩⟩, .regular ⟨.polynomial 79,[75, 593, 602, 72, 615, 63, 57],⟨areaIndex (0,1,8),true,(178653/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[619, 594, 583, 73, 618, 18, 497],⟨areaIndex (0,7,8),true,(95297/1000000)⟩⟩, .regular ⟨.polynomial 80,[619, 18, 15, 74, 26, 595, 498],⟨areaIndex (0,8,9),true,(28691/125000)⟩⟩,
   .regular ⟨.polynomial 82,[25, 575, 605, 19, 65, 237, 558],⟨areaIndex (2,4,8),true,(24047/125000)⟩⟩, .regular ⟨.polynomial 83,[23, 578, 593, 60, 601, 586, 500],⟨areaIndex (4,7,8),true,(104671/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(104671/1000000)⟩, ⟨areaIndex (2,4,8),true,(24047/125000)⟩, ⟨areaIndex (0,8,9),true,(28691/125000)⟩,
   ⟨areaIndex (0,7,8),true,(95297/1000000)⟩, ⟨areaIndex (0,1,8),true,(178653/1000000)⟩, ⟨areaIndex (0,6,7),true,(59991/250000)⟩,
   ⟨areaIndex (0,1,7),true,(149359/500000)⟩, ⟨areaIndex (1,4,6),true,(165657/1000000)⟩, ⟨areaIndex (1,6,8),true,(11623/100000)⟩,
   ⟨areaIndex (1,5,6),true,(206759/1000000)⟩, ⟨areaIndex (2,3,6),true,(99057/500000)⟩, ⟨areaIndex (0,6,8),true,(198287/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 104,[33, 578, 78, 38, 77, 582, 62],⟨areaIndex (0,7,9),true,(98773/500000)⟩⟩, .regular ⟨.polynomial 97,[82, 575, 562],⟨areaIndex (0,3,5),false,(107317/125000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 625, 610],⟨areaIndex (0,1,3),true,(242359/500000)⟩⟩, .regular ⟨.polynomial 84,[7, 623, 610],⟨areaIndex (0,1,4),true,(364653/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[36, 576, 563],⟨areaIndex (0,3,4),false,(638053/1000000)⟩⟩, .regular ⟨.polynomial 98,[633, 78, 15],⟨areaIndex (0,2,3),true,(179239/250000)⟩⟩,
   .regular ⟨.polynomial 99,[578, 83, 608],⟨areaIndex (0,4,5),true,(120581/1000000)⟩⟩, .regular ⟨.polynomial 34,[635, 19, 606],⟨areaIndex (0,2,5),true,(480203/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[636, 13, 43],⟨areaIndex (0,2,7),true,(443079/1000000)⟩⟩, .regular ⟨.polynomial 36,[637, 20, 605],⟨areaIndex (0,2,8),true,(384287/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[64, 22, 602],⟨areaIndex (0,3,5),true,(86351/200000)⟩⟩, .regular ⟨.polynomial 39,[634, 16, 600],⟨areaIndex (0,3,6),true,(106491/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(106491/250000)⟩, ⟨areaIndex (0,3,5),true,(86351/200000)⟩, ⟨areaIndex (0,2,8),true,(384287/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(443079/1000000)⟩, ⟨areaIndex (0,2,5),true,(480203/1000000)⟩, ⟨areaIndex (0,4,5),true,(120581/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(179239/250000)⟩, ⟨areaIndex (0,3,4),false,(638053/1000000)⟩, ⟨areaIndex (0,1,4),true,(364653/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(242359/500000)⟩, ⟨areaIndex (0,3,5),false,(107317/125000)⟩, ⟨areaIndex (0,7,9),true,(98773/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 40,[635, 11, 26],⟨areaIndex (0,3,9),true,(384443/1000000)⟩⟩, .regular ⟨.polynomial 105,[633, 24, 56],⟨areaIndex (0,4,6),true,(80941/200000)⟩⟩,
   .regular ⟨.polynomial 86,[634, 17, 14],⟨areaIndex (0,4,7),true,(36621/125000)⟩⟩, .regular ⟨.polynomial 87,[28, 18, 594],⟨areaIndex (0,5,7),true,(168987/500000)⟩⟩,
   .regular ⟨.polynomial 42,[630, 25, 615],⟨areaIndex (1,2,5),true,(392759/1000000)⟩⟩, .regular ⟨.polynomial 88,[631, 25, 613],⟨areaIndex (1,2,8),true,(30223/100000)⟩⟩,
   .regular ⟨.polynomial 44,[34, 619, 33],⟨areaIndex (2,3,4),true,(178397/500000)⟩⟩, .regular ⟨.polynomial 91,[34, 608, 70],⟨areaIndex (3,4,6),true,(3333/10000)⟩⟩,
   .regular ⟨.polynomial 106,[607, 34, 596],⟨areaIndex (3,8,9),true,(279897/1000000)⟩⟩, .regular ⟨.polynomial 92,[21, 603, 597],⟨areaIndex (4,8,9),true,(290671/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3],⟨areaIndex (2,4,5),false,(321603/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[598, 630, 643, 27, 14, 49, 624],⟨areaIndex (2,7,8),true,(42641/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(42641/250000)⟩, ⟨areaIndex (2,4,5),false,(321603/500000)⟩, ⟨areaIndex (4,8,9),true,(290671/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(279897/1000000)⟩, ⟨areaIndex (3,4,6),true,(3333/10000)⟩, ⟨areaIndex (2,3,4),true,(178397/500000)⟩,
   ⟨areaIndex (1,2,8),true,(30223/100000)⟩, ⟨areaIndex (1,2,5),true,(392759/1000000)⟩, ⟨areaIndex (0,5,7),true,(168987/500000)⟩,
   ⟨areaIndex (0,4,7),true,(36621/125000)⟩, ⟨areaIndex (0,4,6),true,(80941/200000)⟩, ⟨areaIndex (0,3,9),true,(384443/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 6,0,1, false⟩,[597, 34, 12, 652, 658, 21],⟨areaIndex (0,1,6),true,(12129/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[598, 35, 13, 653, 598],⟨areaIndex (2,3,6),false,(353869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,3,4, true⟩,[599, 36, 14, 654, 21, 585],⟨areaIndex (3,4,6),false,(251803/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,3,5, true⟩,[599, 44, 13, 655, 25, 528, 621],⟨areaIndex (3,5,6),false,(98639/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,6, false⟩,[600, 29, 648, 18, 82, 38, 1],⟨areaIndex (3,6,8),false,(7037/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, false⟩,[601, 30, 649, 19, 595, 586, 582],⟨areaIndex (3,8,9),false,(284971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,0,3, false⟩,[74, 626, 41, 658, 603, 652],⟨areaIndex (0,3,6),false,(11127/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,4, false⟩,[75, 627, 42, 659, 64, 32],⟨areaIndex (2,4,6),true,(31177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,9, true⟩,[76, 628, 43, 660, 19, 635, 11],⟨areaIndex (3,6,9),true,(35067/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[77, 629, 44, 661, 18, 634, 33],⟨areaIndex (4,6,7),true,(32357/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[3, 623, 39, 657, 607, 604],⟨areaIndex (0,2,7),false,(619213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[4, 624, 40, 658, 29, 45],⟨areaIndex (2,3,7),true,(152963/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(152963/1000000)⟩, ⟨areaIndex (0,2,7),false,(619213/1000000)⟩, ⟨areaIndex (4,6,7),true,(32357/250000)⟩,
   ⟨areaIndex (3,6,9),true,(35067/200000)⟩, ⟨areaIndex (2,4,6),true,(31177/200000)⟩, ⟨areaIndex (0,3,6),false,(11127/20000)⟩,
   ⟨areaIndex (3,8,9),false,(284971/500000)⟩, ⟨areaIndex (3,6,8),false,(7037/15625)⟩, ⟨areaIndex (3,5,6),false,(98639/125000)⟩,
   ⟨areaIndex (3,4,6),false,(251803/500000)⟩, ⟨areaIndex (2,3,6),false,(353869/1000000)⟩, ⟨areaIndex (0,1,6),true,(12129/125000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[5, 625, 41, 659, 28, 537, 635],⟨areaIndex (2,5,7),false,(507953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[6, 626, 42, 660, 67, 17],⟨areaIndex (3,4,7),true,(27739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[7, 627, 43, 661, 27, 630],⟨areaIndex (3,5,7),true,(94091/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,5,6, true⟩,[8, 628, 44, 662, 51, 11],⟨areaIndex (5,6,7),false,(119029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, true⟩,[604, 18, 42, 660, 612, 609],⟨areaIndex (0,2,8),false,(135057/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[604, 51, 650, 655, 648, 42, 80],⟨areaIndex (4,6,8),true,(28373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[601, 4, 643, 6, 24, 67, 649],⟨areaIndex (1,7,8),true,(192057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[602, 5, 644, 7, 639, 62, 1],⟨areaIndex (6,7,8),true,(71481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[7, 623, 20, 642, 36, 28],⟨areaIndex (0,5,8),true,(74899/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 624, 21, 643, 26, 639, 7],⟨areaIndex (3,4,8),true,(18073/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[19, 12, 635, 8, 649, 69, 641],⟨areaIndex (2,7,9),true,(33781/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[19, 627, 66, 81, 650, 68, 642],⟨areaIndex (2,8,9),true,(225519/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(225519/1000000)⟩, ⟨areaIndex (2,7,9),true,(33781/250000)⟩, ⟨areaIndex (3,4,8),true,(18073/125000)⟩,
   ⟨areaIndex (0,5,8),true,(74899/500000)⟩, ⟨areaIndex (6,7,8),true,(71481/500000)⟩, ⟨areaIndex (1,7,8),true,(192057/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(28373/250000)⟩, ⟨areaIndex (0,2,8),false,(135057/250000)⟩, ⟨areaIndex (5,6,7),false,(119029/250000)⟩,
   ⟨areaIndex (3,5,7),true,(94091/500000)⟩, ⟨areaIndex (3,4,7),true,(27739/250000)⟩, ⟨areaIndex (2,5,7),false,(507953/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,6), 7,3,9, true⟩,[19, 4, 635, 637, 15, 27],⟨areaIndex (3,7,9),true,(23501/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[19, 625, 0, 636, 59, 645, 644],⟨areaIndex (2,6,7),true,(110151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[10, 6, 629, 630, 642, 11],⟨areaIndex (3,5,8),true,(172317/1000000)⟩⟩, .regular ⟨.polynomial 55,[647, 9],⟨areaIndex (0,2,4),true,(356671/500000)⟩⟩,
   .regular ⟨.polynomial 101,[680, 40, 62],⟨areaIndex (0,2,3),true,(358539/500000)⟩⟩, .regular ⟨.polynomial 57,[12, 681, 649],⟨areaIndex (0,6,8),false,(88557/250000)⟩⟩,
   .regular ⟨.polynomial 58,[676, 674, 8],⟨areaIndex (0,3,4),true,(41323/125000)⟩⟩, .regular ⟨.polynomial 60,[678, 54, 6],⟨areaIndex (0,3,9),true,(7691/20000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 59, 635],⟨areaIndex (0,5,7),true,(67619/200000)⟩⟩, .regular ⟨.polynomial 93,[671, 64, 25],⟨areaIndex (1,2,4),true,(207271/500000)⟩⟩,
   .regular ⟨.polynomial 62,[672, 664, 8],⟨areaIndex (1,2,7),true,(296151/1000000)⟩⟩, .regular ⟨.polynomial 64,[667, 16, 646],⟨areaIndex (1,3,8),true,(378057/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(378057/1000000)⟩, ⟨areaIndex (1,2,7),true,(296151/1000000)⟩, ⟨areaIndex (1,2,4),true,(207271/500000)⟩,
   ⟨areaIndex (0,5,7),true,(67619/200000)⟩, ⟨areaIndex (0,3,9),true,(7691/20000)⟩, ⟨areaIndex (0,3,4),true,(41323/125000)⟩,
   ⟨areaIndex (0,6,8),false,(88557/250000)⟩, ⟨areaIndex (0,2,3),true,(358539/500000)⟩, ⟨areaIndex (0,2,4),true,(356671/500000)⟩,
   ⟨areaIndex (3,5,8),true,(172317/1000000)⟩, ⟨areaIndex (2,6,7),true,(110151/1000000)⟩, ⟨areaIndex (3,7,9),true,(23501/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 5,[24, 661, 22],⟨areaIndex (2,3,4),true,(356919/1000000)⟩⟩, .regular ⟨.polynomial 66,[662, 14, 643],⟨areaIndex (2,4,9),true,(80281/250000)⟩⟩,
   .regular ⟨.polynomial 95,[660, 38, 641],⟨areaIndex (2,5,7),true,(89141/250000)⟩⟩, .regular ⟨.polynomial 67,[661, 15, 640],⟨areaIndex (2,5,9),true,(411519/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[26, 653, 30],⟨areaIndex (3,4,6),true,(41673/125000)⟩⟩, .regular ⟨.polynomial 69,[654, 652, 21],⟨areaIndex (3,6,8),true,(164481/500000)⟩⟩,
   .regular ⟨.polynomial 102,[653, 17, 642],⟨areaIndex (3,8,9),true,(70001/250000)⟩⟩, .regular ⟨.polynomial 71,[15, 663, 695, 68, 26],⟨areaIndex (2,4,6),true,(77959/500000)⟩⟩,
   .regular ⟨.polynomial 94,[15, 657, 691, 78, 37],⟨areaIndex (2,3,7),true,(19123/125000)⟩⟩, .regular ⟨.polynomial 72,[14, 658, 692, 4, 38],⟨areaIndex (3,4,7),true,(110989/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[659, 3, 37, 657, 41],⟨areaIndex (3,7,9),true,(47013/500000)⟩⟩, .regular ⟨.polynomial 74,[63, 650, 14, 669, 34],⟨areaIndex (0,5,8),true,(7491/50000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(7491/50000)⟩, ⟨areaIndex (3,7,9),true,(47013/500000)⟩, ⟨areaIndex (3,4,7),true,(110989/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(19123/125000)⟩, ⟨areaIndex (2,4,6),true,(77959/500000)⟩, ⟨areaIndex (3,8,9),true,(70001/250000)⟩,
   ⟨areaIndex (3,6,8),true,(164481/500000)⟩, ⟨areaIndex (3,4,6),true,(41673/125000)⟩, ⟨areaIndex (2,5,9),true,(411519/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(89141/250000)⟩, ⟨areaIndex (2,4,9),true,(80281/250000)⟩, ⟨areaIndex (2,3,4),true,(356919/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 17,[700, 664, 60, 671, 46],⟨areaIndex (0,5,6),true,(4599/15625)⟩⟩, .regular ⟨.polynomial 76,[701, 7, 61, 669, 47],⟨areaIndex (0,6,8),true,(198401/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[702, 8, 62, 670, 20],⟨areaIndex (2,3,6),true,(991/5000)⟩⟩, .regular ⟨.polynomial 77,[689, 667, 684, 674, 49],⟨areaIndex (1,5,6),true,(20683/100000)⟩⟩,
   .regular ⟨.polynomial 78,[685, 66, 10, 710, 16, 704, 649],⟨areaIndex (1,6,8),true,(58139/500000)⟩⟩, .regular ⟨.polynomial 22,[25, 683, 678, 52, 62, 691, 42],⟨areaIndex (1,4,6),true,(165711/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[75, 679, 686, 26, 701, 20, 637],⟨areaIndex (0,1,7),true,(74707/250000)⟩⟩, .regular ⟨.polynomial 25,[67, 680, 668, 27, 702, 11, 638],⟨areaIndex (0,6,7),true,(15001/62500)⟩⟩,
   .regular ⟨.polynomial 79,[76, 678, 687, 72, 700, 63, 57],⟨areaIndex (0,1,8),true,(2796/15625)⟩⟩, .regular ⟨.polynomial 96,[704, 679, 668, 73, 703, 18, 582],⟨areaIndex (0,7,8),true,(47667/500000)⟩⟩,
   .regular ⟨.polynomial 80,[704, 18, 15, 74, 26, 680, 583],⟨areaIndex (0,8,9),true,(229871/1000000)⟩⟩, .regular ⟨.polynomial 82,[25, 660, 690, 19, 65, 322, 643],⟨areaIndex (2,4,8),true,(96251/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(96251/500000)⟩, ⟨areaIndex (0,8,9),true,(229871/1000000)⟩, ⟨areaIndex (0,7,8),true,(47667/500000)⟩,
   ⟨areaIndex (0,1,8),true,(2796/15625)⟩, ⟨areaIndex (0,6,7),true,(15001/62500)⟩, ⟨areaIndex (0,1,7),true,(74707/250000)⟩,
   ⟨areaIndex (1,4,6),true,(165711/1000000)⟩, ⟨areaIndex (1,6,8),true,(58139/500000)⟩, ⟨areaIndex (1,5,6),true,(20683/100000)⟩,
   ⟨areaIndex (2,3,6),true,(991/5000)⟩, ⟨areaIndex (0,6,8),true,(198401/1000000)⟩, ⟨areaIndex (0,5,6),true,(4599/15625)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 83,[23, 663, 678, 60, 686, 671, 585],⟨areaIndex (4,7,8),true,(104701/1000000)⟩⟩, .regular ⟨.polynomial 104,[33, 663, 78, 38, 77, 667, 62],⟨areaIndex (0,7,9),true,(12369/62500)⟩⟩,
   .regular ⟨.polynomial 97,[83, 660, 647],⟨areaIndex (0,3,5),false,(429137/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 710, 695],⟨areaIndex (0,1,3),true,(121207/250000)⟩⟩,
   .regular ⟨.polynomial 84,[7, 708, 695],⟨areaIndex (0,1,4),true,(22809/62500)⟩⟩, .regular ⟨.polynomial 107,[36, 661, 648],⟨areaIndex (0,3,4),false,(637731/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[718, 78, 15],⟨areaIndex (0,2,3),true,(179291/250000)⟩⟩, .regular ⟨.polynomial 99,[663, 83, 693],⟨areaIndex (0,4,5),true,(1889/15625)⟩⟩,
   .regular ⟨.polynomial 34,[720, 19, 691],⟨areaIndex (0,2,5),true,(30021/62500)⟩⟩, .regular ⟨.polynomial 35,[721, 13, 43],⟨areaIndex (0,2,7),true,(443167/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[722, 20, 690],⟨areaIndex (0,2,8),true,(384401/1000000)⟩⟩, .regular ⟨.polynomial 85,[64, 22, 687],⟨areaIndex (0,3,5),true,(215993/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(215993/500000)⟩, ⟨areaIndex (0,2,8),true,(384401/1000000)⟩, ⟨areaIndex (0,2,7),true,(443167/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(30021/62500)⟩, ⟨areaIndex (0,4,5),true,(1889/15625)⟩, ⟨areaIndex (0,2,3),true,(179291/250000)⟩,
   ⟨areaIndex (0,3,4),false,(637731/1000000)⟩, ⟨areaIndex (0,1,4),true,(22809/62500)⟩, ⟨areaIndex (0,1,3),true,(121207/250000)⟩,
   ⟨areaIndex (0,3,5),false,(429137/500000)⟩, ⟨areaIndex (0,7,9),true,(12369/62500)⟩, ⟨areaIndex (4,7,8),true,(104701/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 39,[719, 16, 685],⟨areaIndex (0,3,6),true,(13313/31250)⟩⟩, .regular ⟨.polynomial 40,[720, 11, 26],⟨areaIndex (0,3,9),true,(38493/100000)⟩⟩,
   .regular ⟨.polynomial 105,[718, 24, 56],⟨areaIndex (0,4,6),true,(404893/1000000)⟩⟩, .regular ⟨.polynomial 86,[719, 17, 14],⟨areaIndex (0,4,7),true,(58607/200000)⟩⟩,
   .regular ⟨.polynomial 87,[28, 18, 679],⟨areaIndex (0,5,7),true,(169077/500000)⟩⟩, .regular ⟨.polynomial 42,[715, 25, 700],⟨areaIndex (1,2,5),true,(39283/100000)⟩⟩,
   .regular ⟨.polynomial 88,[716, 25, 698],⟨areaIndex (1,2,8),true,(151139/500000)⟩⟩, .regular ⟨.polynomial 44,[34, 704, 33],⟨areaIndex (2,3,4),true,(356973/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[34, 693, 70],⟨areaIndex (3,4,6),true,(333417/1000000)⟩⟩, .regular ⟨.polynomial 106,[692, 34, 681],⟨areaIndex (3,8,9),true,(140013/500000)⟩⟩,
   .regular ⟨.polynomial 92,[21, 688, 682],⟨areaIndex (4,8,9),true,(290701/1000000)⟩⟩, .regular ⟨.polynomial 51,[3],⟨areaIndex (2,4,5),false,(643027/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(643027/1000000)⟩, ⟨areaIndex (4,8,9),true,(290701/1000000)⟩, ⟨areaIndex (3,8,9),true,(140013/500000)⟩,
   ⟨areaIndex (3,4,6),true,(333417/1000000)⟩, ⟨areaIndex (2,3,4),true,(356973/1000000)⟩, ⟨areaIndex (1,2,8),true,(151139/500000)⟩,
   ⟨areaIndex (1,2,5),true,(39283/100000)⟩, ⟨areaIndex (0,5,7),true,(169077/500000)⟩, ⟨areaIndex (0,4,7),true,(58607/200000)⟩,
   ⟨areaIndex (0,4,6),true,(404893/1000000)⟩, ⟨areaIndex (0,3,9),true,(38493/100000)⟩, ⟨areaIndex (0,3,6),true,(13313/31250)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[683, 715, 728, 27, 14, 49, 709],⟨areaIndex (2,7,8),true,(85291/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,1, false⟩,[682, 34, 12, 737, 743, 21],⟨areaIndex (0,1,6),true,(1941/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[683, 35, 13, 738, 683],⟨areaIndex (2,3,6),false,(353817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,3,4, true⟩,[684, 36, 14, 739, 21, 670],⟨areaIndex (3,4,6),false,(125867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 6,3,5, true⟩,[684, 44, 13, 740, 25, 613, 706],⟨areaIndex (3,5,6),false,(789059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,6, false⟩,[685, 29, 733, 18, 82, 38, 1],⟨areaIndex (3,6,8),false,(225123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, false⟩,[686, 30, 734, 19, 680, 671, 667],⟨areaIndex (3,8,9),false,(569893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,3, false⟩,[74, 711, 41, 743, 688, 737],⟨areaIndex (0,3,6),false,(139077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,2,4, false⟩,[75, 712, 42, 744, 64, 32],⟨areaIndex (2,4,6),true,(7797/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,3,9, true⟩,[76, 713, 43, 745, 19, 720, 11],⟨areaIndex (3,6,9),true,(43863/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[77, 714, 44, 746, 18, 719, 33],⟨areaIndex (4,6,7),true,(2589/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[3, 708, 39, 742, 692, 689],⟨areaIndex (0,2,7),false,(619193/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(619193/1000000)⟩, ⟨areaIndex (4,6,7),true,(2589/20000)⟩, ⟨areaIndex (3,6,9),true,(43863/250000)⟩,
   ⟨areaIndex (2,4,6),true,(7797/50000)⟩, ⟨areaIndex (0,3,6),false,(139077/250000)⟩, ⟨areaIndex (3,8,9),false,(569893/1000000)⟩,
   ⟨areaIndex (3,6,8),false,(225123/500000)⟩, ⟨areaIndex (3,5,6),false,(789059/1000000)⟩, ⟨areaIndex (3,4,6),false,(125867/250000)⟩,
   ⟨areaIndex (2,3,6),false,(353817/1000000)⟩, ⟨areaIndex (0,1,6),true,(1941/20000)⟩, ⟨areaIndex (2,7,8),true,(85291/500000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[4, 709, 40, 743, 29, 45],⟨areaIndex (2,3,7),true,(2391/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[5, 710, 41, 744, 28, 622, 720],⟨areaIndex (2,5,7),false,(507901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[6, 711, 42, 745, 67, 17],⟨areaIndex (3,4,7),true,(111003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[7, 712, 43, 746, 27, 715],⟨areaIndex (3,5,7),true,(37647/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,5,6, true⟩,[8, 713, 44, 747, 51, 11],⟨areaIndex (5,6,7),false,(95207/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, true⟩,[689, 18, 42, 745, 697, 694],⟨areaIndex (0,2,8),false,(540199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[689, 51, 735, 740, 733, 42, 80],⟨areaIndex (4,6,8),true,(4541/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[686, 4, 728, 6, 24, 67, 734],⟨areaIndex (1,7,8),true,(192111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[687, 5, 729, 7, 724, 62, 1],⟨areaIndex (6,7,8),true,(17873/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[7, 708, 20, 727, 36, 28],⟨areaIndex (0,5,8),true,(14987/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 709, 21, 728, 26, 724, 7],⟨areaIndex (3,4,8),true,(144631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[19, 12, 720, 8, 734, 69, 726],⟨areaIndex (2,7,9),true,(67569/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(67569/500000)⟩, ⟨areaIndex (3,4,8),true,(144631/1000000)⟩, ⟨areaIndex (0,5,8),true,(14987/100000)⟩,
   ⟨areaIndex (6,7,8),true,(17873/125000)⟩, ⟨areaIndex (1,7,8),true,(192111/1000000)⟩, ⟨areaIndex (4,6,8),true,(4541/40000)⟩,
   ⟨areaIndex (0,2,8),false,(540199/1000000)⟩, ⟨areaIndex (5,6,7),false,(95207/200000)⟩, ⟨areaIndex (3,5,7),true,(37647/200000)⟩,
   ⟨areaIndex (3,4,7),true,(111003/1000000)⟩, ⟨areaIndex (2,5,7),false,(507901/1000000)⟩, ⟨areaIndex (2,3,7),true,(2391/15625)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[19, 712, 66, 81, 735, 68, 727],⟨areaIndex (2,8,9),true,(225791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,3,9, true⟩,[19, 4, 720, 722, 15, 27],⟨areaIndex (3,7,9),true,(294/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[19, 710, 0, 721, 59, 730, 729],⟨areaIndex (2,6,7),true,(110167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[10, 6, 714, 715, 727, 11],⟨areaIndex (3,5,8),true,(43089/250000)⟩⟩,
   .regular ⟨.polynomial 55,[732, 9],⟨areaIndex (0,2,4),true,(5707/8000)⟩⟩, .regular ⟨.polynomial 101,[765, 40, 62],⟨areaIndex (0,2,3),true,(22413/31250)⟩⟩,
   .regular ⟨.polynomial 57,[12, 766, 734],⟨areaIndex (0,6,8),false,(354199/1000000)⟩⟩, .regular ⟨.polynomial 58,[761, 759, 8],⟨areaIndex (0,3,4),true,(330631/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[763, 54, 6],⟨areaIndex (0,3,9),true,(48123/125000)⟩⟩, .regular ⟨.polynomial 61,[11, 59, 720],⟨areaIndex (0,5,7),true,(84551/250000)⟩⟩,
   .regular ⟨.polynomial 93,[756, 64, 25],⟨areaIndex (1,2,4),true,(414651/1000000)⟩⟩, .regular ⟨.polynomial 62,[757, 749, 8],⟨areaIndex (1,2,7),true,(296167/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(296167/1000000)⟩, ⟨areaIndex (1,2,4),true,(414651/1000000)⟩, ⟨areaIndex (0,5,7),true,(84551/250000)⟩,
   ⟨areaIndex (0,3,9),true,(48123/125000)⟩, ⟨areaIndex (0,3,4),true,(330631/1000000)⟩, ⟨areaIndex (0,6,8),false,(354199/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(22413/31250)⟩, ⟨areaIndex (0,2,4),true,(5707/8000)⟩, ⟨areaIndex (3,5,8),true,(43089/250000)⟩,
   ⟨areaIndex (2,6,7),true,(110167/1000000)⟩, ⟨areaIndex (3,7,9),true,(294/3125)⟩, ⟨areaIndex (2,8,9),true,(225791/1000000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 64,[752, 16, 731],⟨areaIndex (1,3,8),true,(378111/1000000)⟩⟩, .regular ⟨.polynomial 5,[24, 746, 22],⟨areaIndex (2,3,4),true,(357027/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[747, 14, 728],⟨areaIndex (2,4,9),true,(160569/500000)⟩⟩, .regular ⟨.polynomial 95,[745, 38, 726],⟨areaIndex (2,5,7),true,(178291/500000)⟩⟩,
   .regular ⟨.polynomial 67,[746, 15, 725],⟨areaIndex (2,5,9),true,(411791/1000000)⟩⟩, .regular ⟨.polynomial 68,[26, 738, 30],⟨areaIndex (3,4,6),true,(333453/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[739, 737, 21],⟨areaIndex (3,6,8),true,(41123/125000)⟩⟩, .regular ⟨.polynomial 102,[738, 17, 727],⟨areaIndex (3,8,9),true,(3501/12500)⟩⟩,
   .regular ⟨.polynomial 71,[15, 748, 780, 68, 26],⟨areaIndex (2,4,6),true,(77977/500000)⟩⟩, .regular ⟨.polynomial 94,[15, 742, 776, 78, 37],⟨areaIndex (2,3,7),true,(153033/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[14, 743, 777, 4, 38],⟨areaIndex (3,4,7),true,(111017/1000000)⟩⟩, .regular ⟨.polynomial 103,[744, 3, 37, 742, 41],⟨areaIndex (3,7,9),true,(94091/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(94091/1000000)⟩, ⟨areaIndex (3,4,7),true,(111017/1000000)⟩, ⟨areaIndex (2,3,7),true,(153033/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(77977/500000)⟩, ⟨areaIndex (3,8,9),true,(3501/12500)⟩, ⟨areaIndex (3,6,8),true,(41123/125000)⟩,
   ⟨areaIndex (3,4,6),true,(333453/1000000)⟩, ⟨areaIndex (2,5,9),true,(411791/1000000)⟩, ⟨areaIndex (2,5,7),true,(178291/500000)⟩,
   ⟨areaIndex (2,4,9),true,(160569/500000)⟩, ⟨areaIndex (2,3,4),true,(357027/1000000)⟩, ⟨areaIndex (1,3,8),true,(378111/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 74,[63, 735, 14, 754, 34],⟨areaIndex (0,5,8),true,(3747/25000)⟩⟩, .regular ⟨.polynomial 17,[785, 749, 60, 756, 46],⟨areaIndex (0,5,6),true,(294393/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[786, 7, 61, 754, 47],⟨areaIndex (0,6,8),true,(3969/20000)⟩⟩, .regular ⟨.polynomial 76,[787, 8, 62, 755, 20],⟨areaIndex (2,3,6),true,(49559/250000)⟩⟩,
   .regular ⟨.polynomial 77,[774, 752, 769, 759, 49],⟨areaIndex (1,5,6),true,(206861/1000000)⟩⟩, .regular ⟨.polynomial 78,[770, 66, 10, 795, 16, 789, 734],⟨areaIndex (1,6,8),true,(58149/500000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 768, 763, 52, 62, 776, 42],⟨areaIndex (1,4,6),true,(82867/500000)⟩⟩, .regular ⟨.polynomial 24,[75, 764, 771, 26, 786, 20, 722],⟨areaIndex (0,1,7),true,(2391/8000)⟩⟩,
   .regular ⟨.polynomial 25,[67, 765, 753, 27, 787, 11, 723],⟨areaIndex (0,6,7),true,(120019/500000)⟩⟩, .regular ⟨.polynomial 79,[76, 763, 772, 72, 785, 63, 57],⟨areaIndex (0,1,8),true,(35813/200000)⟩⟩,
   .regular ⟨.polynomial 96,[789, 764, 753, 73, 788, 18, 667],⟨areaIndex (0,7,8),true,(95349/1000000)⟩⟩, .regular ⟨.polynomial 80,[789, 18, 15, 74, 26, 765, 668],⟨areaIndex (0,8,9),true,(28753/125000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(28753/125000)⟩, ⟨areaIndex (0,7,8),true,(95349/1000000)⟩, ⟨areaIndex (0,1,8),true,(35813/200000)⟩,
   ⟨areaIndex (0,6,7),true,(120019/500000)⟩, ⟨areaIndex (0,1,7),true,(2391/8000)⟩, ⟨areaIndex (1,4,6),true,(82867/500000)⟩,
   ⟨areaIndex (1,6,8),true,(58149/500000)⟩, ⟨areaIndex (1,5,6),true,(206861/1000000)⟩, ⟨areaIndex (2,3,6),true,(49559/250000)⟩,
   ⟨areaIndex (0,6,8),true,(3969/20000)⟩, ⟨areaIndex (0,5,6),true,(294393/1000000)⟩, ⟨areaIndex (0,5,8),true,(3747/25000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 82,[25, 745, 775, 19, 65, 407, 728],⟨areaIndex (2,4,8),true,(96279/500000)⟩⟩, .regular ⟨.polynomial 83,[23, 748, 763, 60, 771, 756, 670],⟨areaIndex (4,7,8),true,(52357/500000)⟩⟩,
   .regular ⟨.polynomial 104,[33, 748, 78, 38, 77, 752, 62],⟨areaIndex (0,7,9),true,(198051/1000000)⟩⟩, .regular ⟨.polynomial 97,[83, 745, 732],⟨areaIndex (0,3,5),false,(214541/250000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 795, 780],⟨areaIndex (0,1,3),true,(3879/8000)⟩⟩, .regular ⟨.polynomial 84,[7, 793, 780],⟨areaIndex (0,1,4),true,(73013/200000)⟩⟩,
   .regular ⟨.polynomial 107,[36, 746, 733],⟨areaIndex (0,3,4),false,(637593/1000000)⟩⟩, .regular ⟨.polynomial 98,[803, 78, 15],⟨areaIndex (0,2,3),true,(179313/250000)⟩⟩,
   .regular ⟨.polynomial 99,[748, 83, 778],⟨areaIndex (0,4,5),true,(121029/1000000)⟩⟩, .regular ⟨.polynomial 34,[805, 19, 776],⟨areaIndex (0,2,5),true,(480393/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[806, 13, 43],⟨areaIndex (0,2,7),true,(88641/200000)⟩⟩, .regular ⟨.polynomial 36,[807, 20, 775],⟨areaIndex (0,2,8),true,(7689/20000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(7689/20000)⟩, ⟨areaIndex (0,2,7),true,(88641/200000)⟩, ⟨areaIndex (0,2,5),true,(480393/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(121029/1000000)⟩, ⟨areaIndex (0,2,3),true,(179313/250000)⟩, ⟨areaIndex (0,3,4),false,(637593/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(73013/200000)⟩, ⟨areaIndex (0,1,3),true,(3879/8000)⟩, ⟨areaIndex (0,3,5),false,(214541/250000)⟩,
   ⟨areaIndex (0,7,9),true,(198051/1000000)⟩, ⟨areaIndex (4,7,8),true,(52357/500000)⟩, ⟨areaIndex (2,4,8),true,(96279/500000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 39,[803, 15, 769],⟨areaIndex (0,3,6),true,(213019/500000)⟩⟩, .regular ⟨.polynomial 40,[804, 10, 25],⟨areaIndex (0,3,9),true,(192571/500000)⟩⟩,
   .regular ⟨.polynomial 105,[802, 23, 55],⟨areaIndex (0,4,6),true,(16199/40000)⟩⟩, .regular ⟨.polynomial 86,[803, 16, 13],⟨areaIndex (0,4,7),true,(293063/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[27, 17, 763],⟨areaIndex (0,5,7),true,(338229/1000000)⟩⟩, .regular ⟨.polynomial 42,[799, 24, 784],⟨areaIndex (1,2,5),true,(392861/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[800, 24, 782],⟨areaIndex (1,2,8),true,(151149/500000)⟩⟩, .regular ⟨.polynomial 44,[33, 788, 32],⟨areaIndex (2,3,4),true,(7141/20000)⟩⟩,
   .regular ⟨.polynomial 91,[33, 777, 69],⟨areaIndex (3,4,6),true,(333467/1000000)⟩⟩, .regular ⟨.polynomial 106,[776, 33, 765],⟨areaIndex (3,8,9),true,(280091/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[20, 772, 766],⟨areaIndex (4,8,9),true,(145357/500000)⟩⟩, .regular ⟨.polynomial 51,[3],⟨areaIndex (2,4,5),false,(12859/20000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(12859/20000)⟩, ⟨areaIndex (4,8,9),true,(145357/500000)⟩, ⟨areaIndex (3,8,9),true,(280091/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(333467/1000000)⟩, ⟨areaIndex (2,3,4),true,(7141/20000)⟩, ⟨areaIndex (1,2,8),true,(151149/500000)⟩,
   ⟨areaIndex (1,2,5),true,(392861/1000000)⟩, ⟨areaIndex (0,5,7),true,(338229/1000000)⟩, ⟨areaIndex (0,4,7),true,(293063/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(16199/40000)⟩, ⟨areaIndex (0,3,9),true,(192571/500000)⟩, ⟨areaIndex (0,3,6),true,(213019/500000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[767, 799, 812, 26, 13, 48, 793],⟨areaIndex (2,7,8),true,(170589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[766, 33, 12, 821, 766],⟨areaIndex (2,3,6),false,(70759/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,3,4, true⟩,[767, 34, 13, 822, 19, 753],⟨areaIndex (3,4,6),false,(31463/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,3,5, true⟩,[767, 42, 12, 823, 23, 696, 789],⟨areaIndex (3,5,6),false,(789037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,6, false⟩,[768, 27, 816, 16, 80, 36, 1],⟨areaIndex (3,6,8),false,(225097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, false⟩,[769, 28, 817, 17, 763, 754, 750],⟨areaIndex (3,8,9),false,(569871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,0,3, false⟩,[72, 794, 39, 826, 771, 820],⟨areaIndex (0,3,6),false,(556291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,4, false⟩,[73, 795, 40, 827, 62, 30],⟨areaIndex (2,4,6),true,(38991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,9, true⟩,[74, 796, 41, 828, 18, 803, 10],⟨areaIndex (3,6,9),true,(10969/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[75, 797, 42, 829, 17, 802, 31],⟨areaIndex (4,6,7),true,(129459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[3, 791, 37, 825, 26, 42],⟨areaIndex (2,3,7),true,(3061/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[4, 792, 38, 826, 25, 704, 802],⟨areaIndex (2,5,7),false,(507879/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(507879/1000000)⟩, ⟨areaIndex (2,3,7),true,(3061/20000)⟩, ⟨areaIndex (4,6,7),true,(129459/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(10969/62500)⟩, ⟨areaIndex (2,4,6),true,(38991/250000)⟩, ⟨areaIndex (0,3,6),false,(556291/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(569871/1000000)⟩, ⟨areaIndex (3,6,8),false,(225097/500000)⟩, ⟨areaIndex (3,5,6),false,(789037/1000000)⟩,
   ⟨areaIndex (3,4,6),false,(31463/62500)⟩, ⟨areaIndex (2,3,6),false,(70759/200000)⟩, ⟨areaIndex (2,7,8),true,(170589/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[5, 793, 39, 827, 64, 15],⟨areaIndex (3,4,7),true,(111023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, true⟩,[769, 14, 37, 825, 777, 774],⟨areaIndex (0,2,8),false,(270093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[769, 46, 815, 820, 813, 37, 75],⟨areaIndex (4,6,8),true,(113539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[766, 2, 808, 4, 20, 62, 814],⟨areaIndex (1,7,8),true,(96067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[767, 3, 809, 5, 804, 57, 1],⟨areaIndex (6,7,8),true,(142993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[5, 788, 16, 807, 31, 24],⟨areaIndex (0,5,8),true,(149901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 789, 17, 808, 22, 804, 5],⟨areaIndex (3,4,8),true,(144651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[16, 9, 800, 6, 814, 64, 806],⟨areaIndex (2,7,9),true,(67573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[16, 792, 61, 76, 815, 63, 807],⟨areaIndex (2,8,9),true,(225917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,3,9, true⟩,[16, 4, 800, 802, 12, 23],⟨areaIndex (3,7,9),true,(18823/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[16, 790, 0, 801, 54, 810, 809],⟨areaIndex (2,6,7),true,(110173/1000000)⟩⟩, .regular ⟨.polynomial 55,[811, 8],⟨areaIndex (0,2,4),true,(713389/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(713389/1000000)⟩, ⟨areaIndex (2,6,7),true,(110173/1000000)⟩, ⟨areaIndex (3,7,9),true,(18823/200000)⟩,
   ⟨areaIndex (2,8,9),true,(225917/1000000)⟩, ⟨areaIndex (2,7,9),true,(67573/500000)⟩, ⟨areaIndex (3,4,8),true,(144651/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(149901/1000000)⟩, ⟨areaIndex (6,7,8),true,(142993/1000000)⟩, ⟨areaIndex (1,7,8),true,(96067/500000)⟩,
   ⟨areaIndex (4,6,8),true,(113539/1000000)⟩, ⟨areaIndex (0,2,8),false,(270093/500000)⟩, ⟨areaIndex (3,4,7),true,(111023/1000000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 100,[49, 792],⟨areaIndex (0,4,9),true,(695199/1000000)⟩⟩, .regular ⟨.polynomial 101,[845, 36, 57],⟨areaIndex (0,2,3),true,(358637/500000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 846, 814],⟨areaIndex (0,6,8),false,(177093/500000)⟩⟩, .regular ⟨.polynomial 58,[841, 839, 8],⟨areaIndex (0,3,4),true,(330651/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[10, 53, 799],⟨areaIndex (0,5,7),true,(1353/4000)⟩⟩, .regular ⟨.polynomial 93,[835, 58, 21],⟨areaIndex (1,2,4),true,(207349/500000)⟩⟩,
   .regular ⟨.polynomial 62,[836, 828, 7],⟨areaIndex (1,2,7),true,(296173/1000000)⟩⟩, .regular ⟨.polynomial 64,[831, 15, 810],⟨areaIndex (1,3,8),true,(189067/500000)⟩⟩,
   .regular ⟨.polynomial 5,[21, 825, 19],⟨areaIndex (2,3,4),true,(357073/1000000)⟩⟩, .regular ⟨.polynomial 66,[826, 13, 807],⟨areaIndex (2,4,9),true,(160573/500000)⟩⟩,
   .regular ⟨.polynomial 95,[824, 33, 805],⟨areaIndex (2,5,7),true,(356589/1000000)⟩⟩, .regular ⟨.polynomial 67,[825, 14, 804],⟨areaIndex (2,5,9),true,(411917/1000000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(411917/1000000)⟩, ⟨areaIndex (2,5,7),true,(356589/1000000)⟩, ⟨areaIndex (2,4,9),true,(160573/500000)⟩,
   ⟨areaIndex (2,3,4),true,(357073/1000000)⟩, ⟨areaIndex (1,3,8),true,(189067/500000)⟩, ⟨areaIndex (1,2,7),true,(296173/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(207349/500000)⟩, ⟨areaIndex (0,5,7),true,(1353/4000)⟩, ⟨areaIndex (0,3,4),true,(330651/1000000)⟩,
   ⟨areaIndex (0,6,8),false,(177093/500000)⟩, ⟨areaIndex (0,2,3),true,(358637/500000)⟩, ⟨areaIndex (0,4,9),true,(695199/1000000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 68,[23, 817, 26],⟨areaIndex (3,4,6),true,(166741/500000)⟩⟩, .regular ⟨.polynomial 69,[818, 816, 20],⟨areaIndex (3,6,8),true,(328993/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[817, 16, 806],⟨areaIndex (3,8,9),true,(56023/200000)⟩⟩, .regular ⟨.polynomial 71,[15, 827, 859, 62, 25],⟨areaIndex (2,4,6),true,(15597/100000)⟩⟩,
   .regular ⟨.polynomial 94,[14, 821, 855, 72, 33],⟨areaIndex (2,3,7),true,(153053/1000000)⟩⟩, .regular ⟨.polynomial 72,[13, 822, 856, 4, 34],⟨areaIndex (3,4,7),true,(27757/250000)⟩⟩,
   .regular ⟨.polynomial 103,[823, 3, 33, 821, 37],⟨areaIndex (3,7,9),true,(2353/25000)⟩⟩, .regular ⟨.polynomial 74,[57, 814, 14, 833, 31],⟨areaIndex (0,5,8),true,(29981/200000)⟩⟩,
   .regular ⟨.polynomial 17,[864, 828, 55, 835, 42],⟨areaIndex (0,5,6),true,(294417/1000000)⟩⟩, .regular ⟨.polynomial 76,[865, 7, 56, 833, 43],⟨areaIndex (0,6,8),true,(19847/100000)⟩⟩,
   .regular ⟨.polynomial 76,[866, 8, 57, 834, 19],⟨areaIndex (2,3,6),true,(198251/1000000)⟩⟩, .regular ⟨.polynomial 78,[848, 59, 9, 873, 15, 867, 812],⟨areaIndex (1,6,8),true,(116307/1000000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(116307/1000000)⟩, ⟨areaIndex (2,3,6),true,(198251/1000000)⟩, ⟨areaIndex (0,6,8),true,(19847/100000)⟩,
   ⟨areaIndex (0,5,6),true,(294417/1000000)⟩, ⟨areaIndex (0,5,8),true,(29981/200000)⟩, ⟨areaIndex (3,7,9),true,(2353/25000)⟩,
   ⟨areaIndex (3,4,7),true,(27757/250000)⟩, ⟨areaIndex (2,3,7),true,(153053/1000000)⟩, ⟨areaIndex (2,4,6),true,(15597/100000)⟩,
   ⟨areaIndex (3,8,9),true,(56023/200000)⟩, ⟨areaIndex (3,6,8),true,(328993/1000000)⟩, ⟨areaIndex (3,4,6),true,(166741/500000)⟩] ++ state64

theorem steps65_checked : replay facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.polynomial 21,[18, 863, 841, 67, 17, 20, 813],⟨areaIndex (1,4,7),true,(104023/500000)⟩⟩, .regular ⟨.polynomial 24,[68, 842, 849, 25, 864, 19, 800],⟨areaIndex (0,1,7),true,(59779/200000)⟩⟩,
   .regular ⟨.polynomial 25,[61, 843, 831, 26, 865, 10, 801],⟨areaIndex (0,6,7),true,(15003/62500)⟩⟩, .regular ⟨.polynomial 79,[69, 841, 850, 65, 863, 57, 51],⟨areaIndex (0,1,8),true,(179117/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[867, 842, 831, 66, 866, 17, 745],⟨areaIndex (0,7,8),true,(23839/250000)⟩⟩, .regular ⟨.polynomial 82,[23, 822, 852, 17, 58, 484, 805],⟨areaIndex (2,4,8),true,(96291/500000)⟩⟩,
   .regular ⟨.polynomial 83,[21, 825, 840, 53, 848, 833, 747],⟨areaIndex (4,7,8),true,(104719/1000000)⟩⟩, .regular ⟨.polynomial 104,[31, 825, 70, 35, 69, 829, 55],⟨areaIndex (0,7,9),true,(39623/200000)⟩⟩,
   .regular ⟨.polynomial 97,[75, 822, 809],⟨areaIndex (0,3,5),false,(858117/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 872, 857],⟨areaIndex (0,1,3),true,(96979/200000)⟩⟩,
   .regular ⟨.polynomial 107,[32, 822, 809],⟨areaIndex (0,3,4),false,(127507/200000)⟩⟩, .regular ⟨.polynomial 98,[879, 70, 12],⟨areaIndex (0,2,3),true,(717289/1000000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(717289/1000000)⟩, ⟨areaIndex (0,3,4),false,(127507/200000)⟩, ⟨areaIndex (0,1,3),true,(96979/200000)⟩,
   ⟨areaIndex (0,3,5),false,(858117/1000000)⟩, ⟨areaIndex (0,7,9),true,(39623/200000)⟩, ⟨areaIndex (4,7,8),true,(104719/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(96291/500000)⟩, ⟨areaIndex (0,7,8),true,(23839/250000)⟩, ⟨areaIndex (0,1,8),true,(179117/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(15003/62500)⟩, ⟨areaIndex (0,1,7),true,(59779/200000)⟩, ⟨areaIndex (1,4,7),true,(104023/500000)⟩] ++ state65

theorem steps66_checked : replay facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step :=
  [.regular ⟨.polynomial 34,[880, 15, 851],⟨areaIndex (0,2,5),true,(480417/1000000)⟩⟩, .regular ⟨.polynomial 35,[881, 10, 38],⟨areaIndex (0,2,7),true,(443221/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[882, 16, 850],⟨areaIndex (0,2,8),true,(38447/100000)⟩⟩, .regular ⟨.polynomial 85,[56, 18, 847],⟨areaIndex (0,3,5),true,(216063/500000)⟩⟩,
   .regular ⟨.polynomial 39,[879, 13, 845],⟨areaIndex (0,3,6),true,(6657/15625)⟩⟩, .regular ⟨.polynomial 40,[880, 9, 22],⟨areaIndex (0,3,9),true,(77047/200000)⟩⟩,
   .regular ⟨.polynomial 105,[878, 20, 51],⟨areaIndex (0,4,6),true,(405009/1000000)⟩⟩, .regular ⟨.polynomial 87,[23, 14, 838],⟨areaIndex (0,5,7),true,(338261/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[874, 869, 21],⟨areaIndex (1,2,3),true,(384251/1000000)⟩⟩, .regular ⟨.polynomial 88,[875, 21, 857],⟨areaIndex (1,2,8),true,(302307/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[870, 21, 28],⟨areaIndex (1,3,4),true,(206037/500000)⟩⟩, .regular ⟨.polynomial 44,[30, 864, 29],⟨areaIndex (2,3,4),true,(357081/1000000)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(357081/1000000)⟩, ⟨areaIndex (1,3,4),true,(206037/500000)⟩, ⟨areaIndex (1,2,8),true,(302307/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(384251/1000000)⟩, ⟨areaIndex (0,5,7),true,(338261/1000000)⟩, ⟨areaIndex (0,4,6),true,(405009/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(77047/200000)⟩, ⟨areaIndex (0,3,6),true,(6657/15625)⟩, ⟨areaIndex (0,3,5),true,(216063/500000)⟩,
   ⟨areaIndex (0,2,8),true,(38447/100000)⟩, ⟨areaIndex (0,2,7),true,(443221/1000000)⟩, ⟨areaIndex (0,2,5),true,(480417/1000000)⟩] ++ state66

theorem steps67_checked : replay facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step :=
  [.regular ⟨.polynomial 89,[31, 71, 851],⟨areaIndex (2,3,8),true,(208321/500000)⟩⟩, .regular ⟨.polynomial 91,[31, 854, 63],⟨areaIndex (3,4,6),true,(333487/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[853, 31, 842],⟨areaIndex (3,8,9),true,(7003/25000)⟩⟩, .regular ⟨.polynomial 92,[20, 849, 843],⟨areaIndex (4,8,9),true,(290719/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[4],⟨areaIndex (2,4,5),false,(642919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[844, 876, 889, 25, 15, 46, 870],⟨areaIndex (2,7,8),true,(5331/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,3,4, true⟩,[843, 31, 13, 898, 19, 829],⟨areaIndex (3,4,6),false,(503383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,3,5, true⟩,[843, 39, 12, 899, 22, 772, 865],⟨areaIndex (3,5,6),false,(789027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,6, false⟩,[844, 26, 892, 17, 73, 33, 1],⟨areaIndex (3,6,8),false,(112543/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,3, false⟩,[67, 869, 35, 901, 846, 895],⟨areaIndex (0,3,6),false,(556283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,9, true⟩,[68, 870, 36, 902, 16, 877, 7],⟨areaIndex (3,6,9),true,(175527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,9, true⟩,[69, 871, 37, 903, 58, 49, 7],⟨areaIndex (4,6,9),true,(185767/500000)⟩⟩]

def state68 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(185767/500000)⟩, ⟨areaIndex (3,6,9),true,(175527/1000000)⟩, ⟨areaIndex (0,3,6),false,(556283/1000000)⟩,
   ⟨areaIndex (3,6,8),false,(112543/250000)⟩, ⟨areaIndex (3,5,6),false,(789027/1000000)⟩, ⟨areaIndex (3,4,6),false,(503383/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(5331/31250)⟩, ⟨areaIndex (2,4,5),false,(642919/1000000)⟩, ⟨areaIndex (4,8,9),true,(290719/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(7003/25000)⟩, ⟨areaIndex (3,4,6),true,(333487/1000000)⟩, ⟨areaIndex (2,3,8),true,(208321/500000)⟩] ++ state67

theorem steps68_checked : replay facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step :=
  [.regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[2, 865, 33, 899, 24, 37],⟨areaIndex (2,3,7),true,(7653/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[3, 866, 34, 900, 24, 778, 876],⟨areaIndex (2,5,7),false,(50787/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[4, 867, 35, 901, 58, 12],⟨areaIndex (3,4,7),true,(111031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[5, 868, 36, 902, 23, 871],⟨areaIndex (3,5,7),true,(94133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,5,6, true⟩,[6, 869, 37, 903, 43, 8],⟨areaIndex (5,6,7),false,(237993/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[844, 42, 890, 895, 888, 35, 70],⟨areaIndex (4,6,8),true,(22709/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[841, 3, 883, 5, 878, 52, 0],⟨areaIndex (6,7,8),true,(142997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[5, 862, 13, 881, 30, 23],⟨areaIndex (0,5,8),true,(74957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 863, 14, 882, 886, 554],⟨areaIndex (4,5,8),true,(120157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,3,9, true⟩,[12, 2, 872, 874, 10, 18],⟨areaIndex (3,7,9),true,(94131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[5, 3, 865, 866, 878, 6],⟨areaIndex (3,5,8),true,(8619/50000)⟩⟩]

def state69 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(8619/50000)⟩, ⟨areaIndex (3,7,9),true,(94131/1000000)⟩, ⟨areaIndex (4,5,8),true,(120157/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(74957/500000)⟩, ⟨areaIndex (6,7,8),true,(142997/1000000)⟩, ⟨areaIndex (4,6,8),true,(22709/200000)⟩,
   ⟨areaIndex (5,6,7),false,(237993/500000)⟩, ⟨areaIndex (3,5,7),true,(94133/500000)⟩, ⟨areaIndex (3,4,7),true,(111031/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(50787/100000)⟩, ⟨areaIndex (2,3,7),true,(7653/50000)⟩] ++ state68

theorem steps69_checked : replay facts clauses state68 steps69 = some state69 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(96979/200000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(717289/1000000)⟩, ⟨areaIndex (0,2,4),true,(713389/1000000)⟩, ⟨areaIndex (0,2,5),true,(480417/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(443221/1000000)⟩, ⟨areaIndex (0,2,8),true,(38447/100000)⟩,
   ⟨areaIndex (0,3,6),true,(6657/15625)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(405009/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(695199/1000000)⟩, ⟨areaIndex (0,5,6),true,(294417/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(74957/500000)⟩, ⟨areaIndex (1,2,3),true,(384251/1000000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(296173/1000000)⟩, ⟨areaIndex (1,2,8),true,(302307/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(206037/500000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(189067/500000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(357081/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(7653/50000)⟩, ⟨areaIndex (2,3,8),true,(208321/500000)⟩, ⟨areaIndex (2,4,5),false,(642919/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(96291/500000)⟩, ⟨areaIndex (2,4,9),true,(160573/500000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(111031/1000000)⟩, ⟨areaIndex (3,5,6),true,(347/500)⟩,
   ⟨areaIndex (3,5,7),true,(94133/500000)⟩, ⟨areaIndex (3,5,8),true,(8619/50000)⟩, ⟨areaIndex (3,6,8),true,(328993/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(94131/1000000)⟩, ⟨areaIndex (4,5,8),true,(120157/1000000)⟩, ⟨areaIndex (4,6,9),true,(185767/500000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(290719/1000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hb66 := replay_sound hs hx hr hb65 steps65_checked
  have hb67 := replay_sound hs hx hr hb66 steps66_checked
  have hb68 := replay_sound hs hx hr hb67 steps67_checked
  have hb69 := replay_sound hs hx hr hb68 steps68_checked
  have hb70 := replay_sound hs hx hr hb69 steps69_checked
  have hsub : exported.all (state69.contains) = true := by decide +kernel
  intro e he
  exact hb70 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphmpStage0
