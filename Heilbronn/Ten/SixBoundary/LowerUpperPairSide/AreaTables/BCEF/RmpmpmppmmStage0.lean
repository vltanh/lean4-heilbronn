module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((5239/40000),(331477/500000)), ((13377/125000),(201211/500000)), ((231303/500000),(881577/1000000)), ((303479/500000),(907/1000)), ((13377/125000),(836639/1000000)), ((303479/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4097/12500),(391591/500000)), ((1876/15625),(53617/100000)), ((241669/1000000),(907/1000)), ((46917/125000),(35381/40000)), ((71/100),(1)), ((1876/15625),(8748/15625))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(406953/500000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(6221829269/7812500000)⟩,
   ⟨areaIndex (2,4,5),false,(213575380349/250000000000)⟩, ⟨areaIndex (2,3,4),false,(85991413/100000000)⟩, ⟨areaIndex (1,5,9),false,(1861131371/1953125000)⟩,
   ⟨areaIndex (1,3,9),false,(10980019641/15625000000)⟩, ⟨areaIndex (1,3,5),false,(123755939/125000000)⟩, ⟨areaIndex (1,2,4),false,(774561/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(98367/125000)⟩, ⟨areaIndex (0,3,5),false,(34761/40000)⟩,
   ⟨areaIndex (0,2,9),false,(153816912077/250000000000)⟩, ⟨areaIndex (0,2,3),false,(439049670271/500000000000)⟩, ⟨areaIndex (0,1,9),false,(40745161043/62500000000)⟩,
   ⟨areaIndex (0,1,3),false,(190290869853/250000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303479/500000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(15645880207/62500000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(175583795849/500000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(13377/125000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (406953/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (6221829269/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (213575380349/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (85991413/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (1861131371/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (10980019641/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (123755939/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (774561/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (98367/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (34761/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (153816912077/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (439049670271/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (40745161043/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (190290869853/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303479/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (15645880207/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (175583795849/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (13377/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 0 2 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 4 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 7 0 3 4 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 9 0 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 1 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 8 2 3 5 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 8 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,2,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,9) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,2,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,5,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,3,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,4,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 4 0 3 5 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 1 3 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 3 5 0 2 4 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 9 0 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,3,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,2,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,8) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,2,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[59, 47, 56, 49, 15],⟨areaIndex (0,5,9),true,(28407/250000)⟩⟩, .regular ⟨.polynomial 1,[62, 38, 60, 42, 16],⟨areaIndex (1,2,5),true,(108247/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[61, 36, 58, 39, 7],⟨areaIndex (0,1,3),true,(204941/1000000)⟩⟩, .regular ⟨.polynomial 3,[35, 30, 34, 31, 6],⟨areaIndex (2,3,7),true,(105921/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 24, 52, 35, 15],⟨areaIndex (2,3,8),true,(2237/20000)⟩⟩, .regular ⟨.polynomial 5,[64, 36, 54, 3, 12],⟨areaIndex (0,2,5),true,(19139/200000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 42, 34, 3, 59, 44, 15],⟨areaIndex (0,4,7),true,(51119/500000)⟩⟩, .regular ⟨.polynomial 7,[36, 43, 34, 45, 35, 44, 16],⟨areaIndex (4,5,7),true,(156111/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 41, 29, 66, 52, 44, 18],⟨areaIndex (1,4,7),true,(11941/125000)⟩⟩, .regular ⟨.polynomial 9,[40, 65, 58, 48, 3, 43, 22],⟨areaIndex (1,5,9),true,(14023/50000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 26, 0, 32, 44, 27, 10],⟨areaIndex (1,4,8),true,(133279/1000000)⟩⟩, .regular ⟨.polynomial 11,[42, 27, 37, 33, 41, 28, 11],⟨areaIndex (2,4,8),true,(24361/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(24361/200000)⟩, ⟨areaIndex (1,4,8),true,(133279/1000000)⟩, ⟨areaIndex (1,5,9),true,(14023/50000)⟩,
   ⟨areaIndex (1,4,7),true,(11941/125000)⟩, ⟨areaIndex (4,5,7),true,(156111/1000000)⟩, ⟨areaIndex (0,4,7),true,(51119/500000)⟩,
   ⟨areaIndex (0,2,5),true,(19139/200000)⟩, ⟨areaIndex (2,3,8),true,(2237/20000)⟩, ⟨areaIndex (2,3,7),true,(105921/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(204941/1000000)⟩, ⟨areaIndex (1,2,5),true,(108247/1000000)⟩, ⟨areaIndex (0,5,9),true,(28407/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 54, 61, 45, 71, 31, 27],⟨areaIndex (5,7,9),true,(11961/100000)⟩⟩, .regular ⟨.polynomial 13,[36, 37, 42, 31, 44, 29, 17],⟨areaIndex (5,8,9),true,(14411/125000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 7, 42],⟨areaIndex (0,2,4),true,(144119/500000)⟩⟩, .regular ⟨.polynomial 15,[55, 51, 11],⟨areaIndex (1,2,3),true,(291921/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[51, 5, 38],⟨areaIndex (1,3,4),true,(319279/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 5, 39],⟨areaIndex (2,3,4),true,(65331/200000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 45, 10],⟨areaIndex (2,4,5),true,(342111/1000000)⟩⟩, .regular ⟨.polynomial 19,[46, 44, 6],⟨areaIndex (2,5,9),true,(30561/100000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 38, 6],⟨areaIndex (3,5,9),true,(37661/125000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(291921/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[54],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(291921/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(37661/125000)⟩, ⟨areaIndex (2,5,9),true,(30561/100000)⟩, ⟨areaIndex (2,4,5),true,(342111/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(65331/200000)⟩, ⟨areaIndex (1,3,4),true,(319279/1000000)⟩, ⟨areaIndex (1,2,3),true,(291921/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(144119/500000)⟩, ⟨areaIndex (5,8,9),true,(14411/125000)⟩, ⟨areaIndex (5,7,9),true,(11961/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[6],⟨areaIndex (2,4,5),false,(134669/200000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(657889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[40, 59, 68, 84, 71, 15, 42],⟨areaIndex (4,7,8),true,(19749/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[39, 52, 69, 80, 76, 58, 6],⟨areaIndex (3,5,7),true,(345097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[40, 53, 70, 81, 76, 23, 46],⟨areaIndex (3,7,8),true,(95849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[40, 49, 72, 77, 80, 59, 9],⟨areaIndex (2,8,9),true,(135657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[39, 26, 66, 70, 90, 15, 80],⟨areaIndex (0,4,7),true,(154347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[40, 27, 67, 71, 88, 83, 79],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[40, 60, 23, 72, 66, 62, 53],⟨areaIndex (3,7,9),true,(27533/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[39, 0, 66, 69, 92, 82, 32],⟨areaIndex (0,5,7),true,(24069/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[11, 6, 61, 30, 12, 71],⟨areaIndex (1,5,7),true,(34661/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 27, 62, 63, 17, 66],⟨areaIndex (2,3,7),true,(140969/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(140969/1000000)⟩, ⟨areaIndex (1,5,7),true,(34661/200000)⟩, ⟨areaIndex (0,5,7),true,(24069/200000)⟩,
   ⟨areaIndex (3,7,9),true,(27533/200000)⟩, ⟨areaIndex (0,7,8),true,(4717/40000)⟩, ⟨areaIndex (0,4,7),true,(154347/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(135657/1000000)⟩, ⟨areaIndex (3,7,8),true,(95849/1000000)⟩, ⟨areaIndex (3,5,7),true,(345097/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(19749/200000)⟩, ⟨areaIndex (2,3,4),false,(657889/1000000)⟩, ⟨areaIndex (2,4,5),false,(134669/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 28, 63, 64, 10, 12],⟨areaIndex (3,4,7),false,(518423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 29, 64, 65, 14, 60],⟨areaIndex (3,5,7),false,(160903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 30, 65, 66, 68, 59, 17],⟨areaIndex (3,7,9),true,(147457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[41, 26, 64, 66, 100, 98, 95],⟨areaIndex (0,1,7),true,(717/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 13, 11, 62, 89, 86, 6],⟨areaIndex (0,5,8),true,(133333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[42, 57, 59, 63, 38, 101, 97],⟨areaIndex (0,1,8),true,(28637/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[43, 58, 60, 64, 73, 23, 22],⟨areaIndex (2,5,8),true,(362547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[44, 59, 61, 65, 7, 71, 68],⟨areaIndex (2,7,8),true,(24857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[45, 60, 62, 66, 16, 36, 31],⟨areaIndex (5,7,8),true,(154717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 0, 16, 65, 76, 9],⟨areaIndex (2,3,8),true,(61861/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 17],⟨areaIndex (2,3,5),true,(702127/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 89, 80],⟨areaIndex (0,1,9),true,(3759/12500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(3759/12500)⟩, ⟨areaIndex (2,3,5),true,(702127/1000000)⟩, ⟨areaIndex (2,3,8),true,(61861/500000)⟩,
   ⟨areaIndex (5,7,8),true,(154717/1000000)⟩, ⟨areaIndex (2,7,8),true,(24857/250000)⟩, ⟨areaIndex (2,5,8),true,(362547/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(28637/200000)⟩, ⟨areaIndex (0,5,8),true,(133333/1000000)⟩, ⟨areaIndex (0,1,7),true,(717/6250)⟩,
   ⟨areaIndex (3,7,9),true,(147457/1000000)⟩, ⟨areaIndex (3,5,7),false,(160903/250000)⟩, ⟨areaIndex (3,4,7),false,(518423/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[101, 17, 76],⟨areaIndex (0,2,4),true,(340347/1000000)⟩⟩, .regular ⟨.polynomial 27,[102, 17, 5],⟨areaIndex (0,2,8),true,(310353/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[98, 9, 70],⟨areaIndex (0,3,5),true,(319333/1000000)⟩⟩, .regular ⟨.polynomial 29,[87, 84, 12],⟨areaIndex (1,3,9),true,(333457/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 85, 39],⟨areaIndex (1,5,9),true,(77183/200000)⟩⟩, .regular ⟨.polynomial 31,[7, 41, 75],⟨areaIndex (2,3,4),true,(338527/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[76, 25, 27],⟨areaIndex (3,4,7),true,(143797/500000)⟩⟩, .regular ⟨.polynomial 2,[114, 3, 7, 92, 60],⟨areaIndex (0,1,3),true,(22409/100000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 83, 9, 84, 31],⟨areaIndex (2,3,7),true,(143731/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 28, 0, 77, 19],⟨areaIndex (2,3,8),true,(125331/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[117, 11, 7, 36, 65],⟨areaIndex (0,2,5),true,(160111/1000000)⟩⟩, .regular ⟨.polynomial 7,[40, 95, 86, 42, 87, 96, 68],⟨areaIndex (4,5,7),true,(33993/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(33993/200000)⟩, ⟨areaIndex (0,2,5),true,(160111/1000000)⟩, ⟨areaIndex (2,3,8),true,(125331/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(143731/1000000)⟩, ⟨areaIndex (0,1,3),true,(22409/100000)⟩, ⟨areaIndex (3,4,7),true,(143797/500000)⟩,
   ⟨areaIndex (2,3,4),true,(338527/1000000)⟩, ⟨areaIndex (1,5,9),true,(77183/200000)⟩, ⟨areaIndex (1,3,9),true,(333457/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(319333/1000000)⟩, ⟨areaIndex (0,2,8),true,(310353/1000000)⟩, ⟨areaIndex (0,2,4),true,(340347/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[9, 48, 80, 11, 108, 41, 34],⟨areaIndex (0,5,8),true,(38899/250000)⟩⟩, .regular ⟨.polynomial 35,[44, 88, 6, 39, 97, 42, 38],⟨areaIndex (1,4,7),true,(160379/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 82, 50, 11, 12, 85, 39],⟨areaIndex (0,4,8),true,(27401/250000)⟩⟩, .regular ⟨.polynomial 10,[100, 79, 10, 85, 11, 80, 63],⟨areaIndex (1,4,8),true,(151551/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 80, 44, 86, 94, 81, 64],⟨areaIndex (2,4,8),true,(62887/500000)⟩⟩, .regular ⟨.polynomial 37,[18, 107, 14, 90, 6, 26, 78],⟨areaIndex (5,7,9),true,(13507/100000)⟩⟩,
   .regular ⟨.polynomial 13,[89, 36, 47, 84, 19, 82, 40],⟨areaIndex (5,8,9),true,(166791/1000000)⟩⟩, .regular ⟨.polynomial 38,[115, 4, 89],⟨areaIndex (0,3,4),true,(73901/250000)⟩⟩,
   .regular ⟨.polynomial 39,[116, 7, 88],⟨areaIndex (0,3,5),true,(85399/250000)⟩⟩, .regular ⟨.polynomial 15,[109, 105, 12],⟨areaIndex (1,2,3),true,(329731/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[110, 8, 98],⟨areaIndex (1,2,4),true,(346379/1000000)⟩⟩, .regular ⟨.polynomial 16,[106, 7, 93],⟨areaIndex (1,3,4),true,(337551/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(337551/1000000)⟩, ⟨areaIndex (1,2,4),true,(346379/1000000)⟩, ⟨areaIndex (1,2,3),true,(329731/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(85399/250000)⟩, ⟨areaIndex (0,3,4),true,(73901/250000)⟩, ⟨areaIndex (5,8,9),true,(166791/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(13507/100000)⟩, ⟨areaIndex (2,4,8),true,(62887/500000)⟩, ⟨areaIndex (1,4,8),true,(151551/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(27401/250000)⟩, ⟨areaIndex (1,4,7),true,(160379/1000000)⟩, ⟨areaIndex (0,5,8),true,(38899/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[14, 7, 94],⟨areaIndex (2,3,4),true,(68821/200000)⟩⟩, .regular ⟨.polynomial 18,[101, 100, 13],⟨areaIndex (2,4,5),true,(71193/200000)⟩⟩,
   .regular ⟨.polynomial 19,[101, 99, 8],⟨areaIndex (2,5,9),true,(32107/100000)⟩⟩, .regular ⟨.polynomial 20,[95, 93, 8],⟨areaIndex (3,5,9),true,(352791/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(329731/1000000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(131179/200000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(128807/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[93, 112, 121, 39, 16, 15, 95],⟨areaIndex (4,7,8),true,(103721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[92, 105, 122, 133, 11, 33, 4],⟨areaIndex (3,5,7),true,(397783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[93, 106, 123, 134, 129, 23, 99],⟨areaIndex (3,7,8),true,(48943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[94, 107, 124, 135, 21, 39, 15],⟨areaIndex (5,7,8),true,(188569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[94, 103, 22, 131, 134, 113, 8],⟨areaIndex (2,8,9),true,(4291/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(4291/31250)⟩, ⟨areaIndex (5,7,8),true,(188569/1000000)⟩, ⟨areaIndex (3,7,8),true,(48943/500000)⟩,
   ⟨areaIndex (3,5,7),true,(397783/1000000)⟩, ⟨areaIndex (4,7,8),true,(103721/1000000)⟩, ⟨areaIndex (2,3,4),false,(128807/200000)⟩,
   ⟨areaIndex (2,4,5),false,(131179/200000)⟩, ⟨areaIndex (1,2,5),true,(329731/1000000)⟩, ⟨areaIndex (3,5,9),true,(352791/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(32107/100000)⟩, ⟨areaIndex (2,4,5),true,(71193/200000)⟩, ⟨areaIndex (2,3,4),true,(68821/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[93, 27, 120, 124, 144, 35, 16],⟨areaIndex (0,4,7),true,(32711/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[94, 28, 121, 125, 43, 35, 133],⟨areaIndex (0,7,8),true,(3313/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[63, 5, 113, 29, 9, 123],⟨areaIndex (1,5,7),true,(41369/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 27, 114, 115, 16, 10],⟨areaIndex (1,2,7),true,(47933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 28, 115, 116, 15, 41],⟨areaIndex (2,3,7),true,(74173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 29, 116, 117, 66, 112],⟨areaIndex (3,5,7),false,(127321/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 30, 117, 118, 120, 111, 14],⟨areaIndex (3,7,9),true,(156209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[93, 25, 116, 118, 152, 150, 43],⟨areaIndex (0,1,7),true,(14657/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[93, 108, 110, 114, 36, 152, 44],⟨areaIndex (0,1,8),true,(74331/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[94, 109, 111, 115, 4, 121, 118],⟨areaIndex (2,7,8),true,(1569/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 11, 12, 114, 47, 5],⟨areaIndex (2,3,8),true,(4051/31250)⟩⟩, .regular ⟨.polynomial 24,[1, 13],⟨areaIndex (2,3,5),true,(11018/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(11018/15625)⟩, ⟨areaIndex (2,3,8),true,(4051/31250)⟩, ⟨areaIndex (2,7,8),true,(1569/15625)⟩,
   ⟨areaIndex (0,1,8),true,(74331/500000)⟩, ⟨areaIndex (0,1,7),true,(14657/125000)⟩, ⟨areaIndex (3,7,9),true,(156209/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(127321/200000)⟩, ⟨areaIndex (2,3,7),true,(74173/500000)⟩, ⟨areaIndex (1,2,7),true,(47933/500000)⟩,
   ⟨areaIndex (1,5,7),true,(41369/200000)⟩, ⟨areaIndex (0,7,8),true,(3313/25000)⟩, ⟨areaIndex (0,4,7),true,(32711/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[4, 138, 129],⟨areaIndex (0,1,9),true,(37907/125000)⟩⟩, .regular ⟨.polynomial 26,[150, 12, 125],⟨areaIndex (0,2,4),true,(69911/200000)⟩⟩,
   .regular ⟨.polynomial 27,[151, 12, 4],⟨areaIndex (0,2,8),true,(20371/62500)⟩⟩, .regular ⟨.polynomial 41,[11, 37, 127],⟨areaIndex (1,2,4),true,(69849/200000)⟩⟩,
   .regular ⟨.polynomial 29,[136, 133, 9],⟨areaIndex (1,3,9),true,(342209/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 134, 35],⟨areaIndex (1,5,9),true,(86983/200000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 37, 124],⟨areaIndex (2,3,4),true,(174203/500000)⟩⟩, .regular ⟨.polynomial 42,[130, 9, 20],⟨areaIndex (2,5,8),true,(76397/200000)⟩⟩,
   .regular ⟨.polynomial 32,[126, 22, 24],⟨areaIndex (3,4,7),true,(294607/1000000)⟩⟩, .regular ⟨.polynomial 2,[164, 4, 8, 142, 110],⟨areaIndex (0,1,3),true,(708/3125)⟩⟩,
   .regular ⟨.polynomial 43,[6, 133, 29, 134, 28],⟨areaIndex (1,2,7),true,(6017/62500)⟩⟩, .regular ⟨.polynomial 3,[4, 134, 11, 135, 29],⟨areaIndex (2,3,7),true,(29877/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(29877/200000)⟩, ⟨areaIndex (1,2,7),true,(6017/62500)⟩, ⟨areaIndex (0,1,3),true,(708/3125)⟩,
   ⟨areaIndex (3,4,7),true,(294607/1000000)⟩, ⟨areaIndex (2,5,8),true,(76397/200000)⟩, ⟨areaIndex (2,3,4),true,(174203/500000)⟩,
   ⟨areaIndex (1,5,9),true,(86983/200000)⟩, ⟨areaIndex (1,3,9),true,(342209/1000000)⟩, ⟨areaIndex (1,2,4),true,(69849/200000)⟩,
   ⟨areaIndex (0,2,8),true,(20371/62500)⟩, ⟨areaIndex (0,2,4),true,(69911/200000)⟩, ⟨areaIndex (0,1,9),true,(37907/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[12, 26, 0, 128, 18],⟨areaIndex (2,3,8),true,(130249/1000000)⟩⟩, .regular ⟨.polynomial 5,[168, 13, 40, 32, 116],⟨areaIndex (0,2,5),true,(36001/200000)⟩⟩,
   .regular ⟨.polynomial 7,[36, 146, 137, 38, 138, 147, 119],⟨areaIndex (4,5,7),true,(174271/1000000)⟩⟩, .regular ⟨.polynomial 34,[42, 46, 131, 13, 159, 37, 32],⟨areaIndex (0,5,8),true,(168589/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[40, 139, 7, 35, 148, 38, 89],⟨areaIndex (1,4,7),true,(178211/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 133, 48, 44, 14, 136, 90],⟨areaIndex (0,4,8),true,(116631/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[151, 130, 12, 136, 13, 131, 114],⟨areaIndex (1,4,8),true,(3163/20000)⟩⟩, .regular ⟨.polynomial 11,[19, 131, 40, 137, 145, 132, 115],⟨areaIndex (2,4,8),true,(63943/500000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 158, 47, 141, 6, 25, 129],⟨areaIndex (5,7,9),true,(142883/1000000)⟩⟩, .regular ⟨.polynomial 13,[140, 33, 43, 135, 21, 133, 38],⟨areaIndex (5,8,9),true,(34611/200000)⟩⟩,
   .regular ⟨.polynomial 38,[166, 4, 140],⟨areaIndex (0,3,4),true,(302631/1000000)⟩⟩, .regular ⟨.polynomial 39,[167, 7, 139],⟨areaIndex (0,3,5),true,(354589/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(354589/1000000)⟩, ⟨areaIndex (0,3,4),true,(302631/1000000)⟩, ⟨areaIndex (5,8,9),true,(34611/200000)⟩,
   ⟨areaIndex (5,7,9),true,(142883/1000000)⟩, ⟨areaIndex (2,4,8),true,(63943/500000)⟩, ⟨areaIndex (1,4,8),true,(3163/20000)⟩,
   ⟨areaIndex (0,4,8),true,(116631/1000000)⟩, ⟨areaIndex (1,4,7),true,(178211/1000000)⟩, ⟨areaIndex (0,5,8),true,(168589/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(174271/1000000)⟩, ⟨areaIndex (0,2,5),true,(36001/200000)⟩, ⟨areaIndex (2,3,8),true,(130249/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[13, 156, 12],⟨areaIndex (1,2,3),true,(338657/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 8, 149],⟨areaIndex (1,2,4),true,(367483/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[157, 7, 144],⟨areaIndex (1,3,4),true,(6883/20000)⟩⟩, .regular ⟨.polynomial 17,[14, 7, 145],⟨areaIndex (2,3,4),true,(70227/200000)⟩⟩,
   .regular ⟨.polynomial 18,[152, 151, 13],⟨areaIndex (2,4,5),true,(360271/1000000)⟩⟩, .regular ⟨.polynomial 19,[152, 150, 8],⟨areaIndex (2,5,9),true,(328883/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[146, 144, 8],⟨areaIndex (3,5,9),true,(71811/200000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(338657/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(129773/200000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(639729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[144, 163, 172, 38, 16, 15, 146],⟨areaIndex (4,7,8),true,(21133/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[143, 156, 173, 184, 11, 35, 4],⟨areaIndex (3,5,7),true,(102063/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(102063/250000)⟩, ⟨areaIndex (4,7,8),true,(21133/200000)⟩, ⟨areaIndex (2,3,4),false,(639729/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(129773/200000)⟩, ⟨areaIndex (1,2,5),true,(338657/1000000)⟩, ⟨areaIndex (3,5,9),true,(71811/200000)⟩,
   ⟨areaIndex (2,5,9),true,(328883/1000000)⟩, ⟨areaIndex (2,4,5),true,(360271/1000000)⟩, ⟨areaIndex (2,3,4),true,(70227/200000)⟩,
   ⟨areaIndex (1,3,4),true,(6883/20000)⟩, ⟨areaIndex (1,2,4),true,(367483/1000000)⟩, ⟨areaIndex (1,2,3),true,(338657/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[144, 157, 174, 185, 180, 23, 150],⟨areaIndex (3,7,8),true,(9863/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[145, 158, 175, 186, 21, 29, 15],⟨areaIndex (5,7,8),true,(201519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[145, 154, 22, 182, 185, 164, 8],⟨areaIndex (2,8,9),true,(34537/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[144, 27, 171, 28, 195, 37, 16],⟨areaIndex (0,4,7),true,(166653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[145, 28, 172, 29, 43, 37, 184],⟨areaIndex (0,7,8),true,(34049/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[114, 5, 164, 29, 9, 174],⟨areaIndex (1,5,7),true,(53667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 27, 165, 166, 16, 10],⟨areaIndex (1,2,7),true,(101209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 28, 166, 167, 15, 43],⟨areaIndex (2,3,7),true,(75697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 29, 167, 168, 117, 163],⟨areaIndex (3,5,7),false,(158419/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 30, 168, 169, 171, 162, 14],⟨areaIndex (3,7,9),true,(157791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[144, 25, 167, 169, 203, 201, 45],⟨areaIndex (0,1,7),true,(7347/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[144, 159, 161, 165, 37, 203, 46],⟨areaIndex (0,1,8),true,(37333/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(37333/250000)⟩, ⟨areaIndex (0,1,7),true,(7347/62500)⟩, ⟨areaIndex (3,7,9),true,(157791/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(158419/250000)⟩, ⟨areaIndex (2,3,7),true,(75697/500000)⟩, ⟨areaIndex (1,2,7),true,(101209/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(53667/250000)⟩, ⟨areaIndex (0,7,8),true,(34049/250000)⟩, ⟨areaIndex (0,4,7),true,(166653/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(34537/250000)⟩, ⟨areaIndex (5,7,8),true,(201519/1000000)⟩, ⟨areaIndex (3,7,8),true,(9863/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[145, 160, 162, 166, 4, 172, 169],⟨areaIndex (2,7,8),true,(4033/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 11, 12, 165, 49, 5],⟨areaIndex (2,3,8),true,(65987/500000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 13],⟨areaIndex (2,3,5),true,(141261/200000)⟩⟩, .regular ⟨.polynomial 25,[4, 189, 180],⟨areaIndex (0,1,9),true,(4743/15625)⟩⟩,
   .regular ⟨.polynomial 26,[201, 12, 176],⟨areaIndex (0,2,4),true,(352653/1000000)⟩⟩, .regular ⟨.polynomial 27,[202, 12, 4],⟨areaIndex (0,2,8),true,(330021/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 37, 178],⟨areaIndex (1,2,4),true,(18621/50000)⟩⟩, .regular ⟨.polynomial 29,[187, 184, 9],⟨areaIndex (1,3,9),true,(343791/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 185, 35],⟨areaIndex (1,5,9),true,(450551/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 37, 175],⟨areaIndex (2,3,4),true,(17643/50000)⟩⟩,
   .regular ⟨.polynomial 42,[181, 9, 20],⟨areaIndex (2,5,8),true,(24709/62500)⟩⟩, .regular ⟨.polynomial 32,[177, 22, 24],⟨areaIndex (3,4,7),true,(59459/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(59459/200000)⟩, ⟨areaIndex (2,5,8),true,(24709/62500)⟩, ⟨areaIndex (2,3,4),true,(17643/50000)⟩,
   ⟨areaIndex (1,5,9),true,(450551/1000000)⟩, ⟨areaIndex (1,3,9),true,(343791/1000000)⟩, ⟨areaIndex (1,2,4),true,(18621/50000)⟩,
   ⟨areaIndex (0,2,8),true,(330021/1000000)⟩, ⟨areaIndex (0,2,4),true,(352653/1000000)⟩, ⟨areaIndex (0,1,9),true,(4743/15625)⟩,
   ⟨areaIndex (2,3,5),true,(141261/200000)⟩, ⟨areaIndex (2,3,8),true,(65987/500000)⟩, ⟨areaIndex (2,7,8),true,(4033/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 2,[215, 4, 8, 193, 161],⟨areaIndex (0,1,3),true,(226903/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 184, 29, 185, 28],⟨areaIndex (1,2,7),true,(25479/250000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 185, 11, 186, 29],⟨areaIndex (2,3,7),true,(151807/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 26, 0, 179, 18],⟨areaIndex (2,3,8),true,(66107/500000)⟩⟩,
   .regular ⟨.polynomial 5,[219, 13, 40, 32, 167],⟨areaIndex (0,2,5),true,(187637/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 197, 188, 38, 189, 198, 170],⟨areaIndex (4,5,7),true,(43933/250000)⟩⟩,
   .regular ⟨.polynomial 34,[42, 46, 182, 13, 210, 37, 32],⟨areaIndex (0,5,8),true,(6981/40000)⟩⟩, .regular ⟨.polynomial 35,[40, 190, 7, 35, 199, 38, 140],⟨areaIndex (1,4,7),true,(2863/15625)⟩⟩,
   .regular ⟨.polynomial 36,[15, 184, 48, 44, 14, 187, 141],⟨areaIndex (0,4,8),true,(23999/200000)⟩⟩, .regular ⟨.polynomial 10,[202, 181, 12, 187, 13, 182, 165],⟨areaIndex (1,4,8),true,(160117/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[19, 182, 40, 188, 196, 183, 166],⟨areaIndex (2,4,8),true,(128911/1000000)⟩⟩, .regular ⟨.polynomial 37,[20, 209, 47, 192, 6, 25, 180],⟨areaIndex (5,7,9),true,(146077/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(146077/1000000)⟩, ⟨areaIndex (2,4,8),true,(128911/1000000)⟩, ⟨areaIndex (1,4,8),true,(160117/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(23999/200000)⟩, ⟨areaIndex (1,4,7),true,(2863/15625)⟩, ⟨areaIndex (0,5,8),true,(6981/40000)⟩,
   ⟨areaIndex (4,5,7),true,(43933/250000)⟩, ⟨areaIndex (0,2,5),true,(187637/1000000)⟩, ⟨areaIndex (2,3,8),true,(66107/500000)⟩,
   ⟨areaIndex (2,3,7),true,(151807/1000000)⟩, ⟨areaIndex (1,2,7),true,(25479/250000)⟩, ⟨areaIndex (0,1,3),true,(226903/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[191, 33, 43, 186, 21, 184, 38],⟨areaIndex (5,8,9),true,(35027/200000)⟩⟩, .regular ⟨.polynomial 38,[217, 4, 191],⟨areaIndex (0,3,4),true,(61199/200000)⟩⟩,
   .regular ⟨.polynomial 39,[218, 7, 190],⟨areaIndex (0,3,5),true,(14421/40000)⟩⟩, .regular ⟨.polynomial 15,[13, 207, 12],⟨areaIndex (1,2,3),true,(346723/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 8, 200],⟨areaIndex (1,2,4),true,(94537/250000)⟩⟩, .regular ⟨.polynomial 16,[208, 7, 195],⟨areaIndex (1,3,4),true,(346117/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 7, 196],⟨areaIndex (2,3,4),true,(2833/8000)⟩⟩, .regular ⟨.polynomial 18,[203, 202, 13],⟨areaIndex (2,4,5),true,(90433/250000)⟩⟩,
   .regular ⟨.polynomial 19,[203, 201, 8],⟨areaIndex (2,5,9),true,(332077/1000000)⟩⟩, .regular ⟨.polynomial 20,[197, 195, 8],⟨areaIndex (3,5,9),true,(72227/200000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(346723/1000000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(5167/8000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(5167/8000)⟩, ⟨areaIndex (1,2,5),true,(346723/1000000)⟩, ⟨areaIndex (3,5,9),true,(72227/200000)⟩,
   ⟨areaIndex (2,5,9),true,(332077/1000000)⟩, ⟨areaIndex (2,4,5),true,(90433/250000)⟩, ⟨areaIndex (2,3,4),true,(2833/8000)⟩,
   ⟨areaIndex (1,3,4),true,(346117/1000000)⟩, ⟨areaIndex (1,2,4),true,(94537/250000)⟩, ⟨areaIndex (1,2,3),true,(346723/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(14421/40000)⟩, ⟨areaIndex (0,3,4),true,(61199/200000)⟩, ⟨areaIndex (5,8,9),true,(35027/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(159567/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[195, 214, 223, 38, 16, 15, 197],⟨areaIndex (4,7,8),true,(4257/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[194, 207, 224, 235, 11, 35, 4],⟨areaIndex (3,5,7),true,(412883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[195, 208, 225, 236, 231, 23, 201],⟨areaIndex (3,7,8),true,(98927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[196, 209, 226, 237, 21, 29, 15],⟨areaIndex (5,7,8),true,(103997/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[196, 205, 22, 233, 236, 215, 8],⟨areaIndex (2,8,9),true,(13849/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[195, 27, 222, 28, 246, 37, 16],⟨areaIndex (0,4,7),true,(169153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[196, 28, 223, 29, 43, 37, 235],⟨areaIndex (0,7,8),true,(34271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[165, 5, 215, 29, 9, 225],⟨areaIndex (1,5,7),true,(220069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[166, 209, 34, 29, 250, 32, 248],⟨areaIndex (0,1,8),true,(30273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[167, 210, 35, 30, 29, 19],⟨areaIndex (0,5,8),true,(35277/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 29, 218, 219, 18, 12],⟨areaIndex (1,2,7),true,(52187/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(52187/500000)⟩, ⟨areaIndex (0,5,8),true,(35277/200000)⟩, ⟨areaIndex (0,1,8),true,(30273/200000)⟩,
   ⟨areaIndex (1,5,7),true,(220069/1000000)⟩, ⟨areaIndex (0,7,8),true,(34271/250000)⟩, ⟨areaIndex (0,4,7),true,(169153/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(13849/100000)⟩, ⟨areaIndex (5,7,8),true,(103997/500000)⟩, ⟨areaIndex (3,7,8),true,(98927/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(412883/1000000)⟩, ⟨areaIndex (4,7,8),true,(4257/40000)⟩, ⟨areaIndex (2,3,4),false,(159567/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 30, 219, 220, 17, 45],⟨areaIndex (2,3,7),true,(38173/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 31, 220, 221, 170, 216],⟨areaIndex (3,5,7),false,(63241/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 32, 221, 222, 224, 215, 16],⟨areaIndex (3,7,9),true,(158391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[197, 27, 220, 222, 256, 254, 47],⟨areaIndex (0,1,7),true,(117587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[197, 212, 214, 218, 3, 224, 221],⟨areaIndex (2,7,8),true,(100999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 12, 13, 217, 50, 4],⟨areaIndex (2,3,8),true,(6647/50000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 14],⟨areaIndex (2,3,5),true,(88347/125000)⟩⟩, .regular ⟨.polynomial 25,[3, 241, 232],⟨areaIndex (0,1,9),true,(303587/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[253, 13, 228],⟨areaIndex (0,2,4),true,(355153/1000000)⟩⟩, .regular ⟨.polynomial 27,[254, 13, 4],⟨areaIndex (0,2,8),true,(331083/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[250, 11, 222],⟨areaIndex (0,3,5),true,(72477/200000)⟩⟩, .regular ⟨.polynomial 41,[11, 39, 231],⟨areaIndex (1,2,4),true,(190303/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(190303/500000)⟩, ⟨areaIndex (0,3,5),true,(72477/200000)⟩, ⟨areaIndex (0,2,8),true,(331083/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(355153/1000000)⟩, ⟨areaIndex (0,1,9),true,(303587/1000000)⟩, ⟨areaIndex (2,3,5),true,(88347/125000)⟩,
   ⟨areaIndex (2,3,8),true,(6647/50000)⟩, ⟨areaIndex (2,7,8),true,(100999/1000000)⟩, ⟨areaIndex (0,1,7),true,(117587/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(158391/1000000)⟩, ⟨areaIndex (3,5,7),false,(63241/100000)⟩, ⟨areaIndex (2,3,7),true,(38173/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[240, 237, 9],⟨areaIndex (1,3,9),true,(344391/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 238, 37],⟨areaIndex (1,5,9),true,(229573/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 39, 228],⟨areaIndex (2,3,4),true,(354851/1000000)⟩⟩, .regular ⟨.polynomial 42,[234, 10, 22],⟨areaIndex (2,5,8),true,(401993/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[230, 24, 26],⟨areaIndex (3,4,7),true,(18647/62500)⟩⟩, .regular ⟨.polynomial 2,[268, 4, 9, 246, 214],⟨areaIndex (0,1,3),true,(28373/125000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 237, 31, 238, 30],⟨areaIndex (1,2,7),true,(13091/125000)⟩⟩, .regular ⟨.polynomial 3,[4, 238, 12, 239, 31],⟨areaIndex (2,3,7),true,(4777/31250)⟩⟩,
   .regular ⟨.polynomial 33,[13, 28, 0, 232, 18],⟨areaIndex (2,3,8),true,(133039/1000000)⟩⟩, .regular ⟨.polynomial 5,[272, 14, 10, 34, 220],⟨areaIndex (0,2,5),true,(193301/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 234, 11, 6, 191],⟨areaIndex (0,5,8),true,(180433/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 251, 242, 41, 243, 252, 224],⟨areaIndex (4,5,7),true,(176191/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(176191/1000000)⟩, ⟨areaIndex (0,5,8),true,(180433/1000000)⟩, ⟨areaIndex (0,2,5),true,(193301/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(133039/1000000)⟩, ⟨areaIndex (2,3,7),true,(4777/31250)⟩, ⟨areaIndex (1,2,7),true,(13091/125000)⟩,
   ⟨areaIndex (0,1,3),true,(28373/125000)⟩, ⟨areaIndex (3,4,7),true,(18647/62500)⟩, ⟨areaIndex (2,5,8),true,(401993/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(354851/1000000)⟩, ⟨areaIndex (1,5,9),true,(229573/500000)⟩, ⟨areaIndex (1,3,9),true,(344391/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[42, 243, 7, 37, 252, 40, 193],⟨areaIndex (1,4,7),true,(23329/125000)⟩⟩, .regular ⟨.polynomial 36,[16, 237, 50, 14, 15, 240, 194],⟨areaIndex (0,4,8),true,(121869/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[255, 234, 12, 240, 13, 235, 218],⟨areaIndex (1,4,8),true,(10073/62500)⟩⟩, .regular ⟨.polynomial 11,[20, 235, 42, 241, 249, 236, 219],⟨areaIndex (2,4,8),true,(129329/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 262, 17, 245, 6, 25, 233],⟨areaIndex (5,7,9),true,(74051/500000)⟩⟩, .regular ⟨.polynomial 13,[244, 35, 45, 239, 22, 237, 40],⟨areaIndex (5,8,9),true,(175867/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[270, 4, 244],⟨areaIndex (0,3,4),true,(307869/1000000)⟩⟩, .regular ⟨.polynomial 39,[271, 8, 243],⟨areaIndex (0,3,5),true,(366433/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 260, 12],⟨areaIndex (1,2,3),true,(5478/15625)⟩⟩, .regular ⟨.polynomial 40,[14, 8, 253],⟨areaIndex (1,2,4),true,(9609/25000)⟩⟩,
   .regular ⟨.polynomial 16,[261, 7, 248],⟨areaIndex (1,3,4),true,(10849/31250)⟩⟩, .regular ⟨.polynomial 17,[14, 7, 249],⟨areaIndex (2,3,4),true,(44421/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(44421/125000)⟩, ⟨areaIndex (1,3,4),true,(10849/31250)⟩, ⟨areaIndex (1,2,4),true,(9609/25000)⟩,
   ⟨areaIndex (1,2,3),true,(5478/15625)⟩, ⟨areaIndex (0,3,5),true,(366433/1000000)⟩, ⟨areaIndex (0,3,4),true,(307869/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(175867/1000000)⟩, ⟨areaIndex (5,7,9),true,(74051/500000)⟩, ⟨areaIndex (2,4,8),true,(129329/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(10073/62500)⟩, ⟨areaIndex (0,4,8),true,(121869/1000000)⟩, ⟨areaIndex (1,4,7),true,(23329/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 18,[256, 255, 12],⟨areaIndex (2,4,5),true,(362191/1000000)⟩⟩, .regular ⟨.polynomial 19,[256, 254, 8],⟨areaIndex (2,5,9),true,(167051/500000)⟩⟩,
   .regular ⟨.polynomial 20,[250, 248, 8],⟨areaIndex (3,5,9),true,(361867/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(5478/15625)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(80579/125000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(637809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[248, 267, 276, 38, 16, 15, 250],⟨areaIndex (4,7,8),true,(53421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[247, 260, 277, 288, 11, 36, 4],⟨areaIndex (3,5,7),true,(414691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[248, 261, 278, 289, 284, 23, 254],⟨areaIndex (3,7,8),true,(24763/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[249, 262, 279, 290, 22, 29, 15],⟨areaIndex (5,7,8),true,(13171/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[249, 258, 23, 286, 289, 268, 8],⟨areaIndex (2,8,9),true,(69353/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[248, 27, 275, 28, 299, 38, 16],⟨areaIndex (0,4,7),true,(170577/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(170577/1000000)⟩, ⟨areaIndex (2,8,9),true,(69353/500000)⟩, ⟨areaIndex (5,7,8),true,(13171/62500)⟩,
   ⟨areaIndex (3,7,8),true,(24763/250000)⟩, ⟨areaIndex (3,5,7),true,(414691/1000000)⟩, ⟨areaIndex (4,7,8),true,(53421/500000)⟩,
   ⟨areaIndex (2,3,4),false,(637809/1000000)⟩, ⟨areaIndex (2,4,5),false,(80579/125000)⟩, ⟨areaIndex (1,2,5),true,(5478/15625)⟩,
   ⟨areaIndex (3,5,9),true,(361867/1000000)⟩, ⟨areaIndex (2,5,9),true,(167051/500000)⟩, ⟨areaIndex (2,4,5),true,(362191/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[249, 28, 276, 29, 50, 38, 288],⟨areaIndex (0,7,8),true,(861/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[218, 5, 268, 29, 9, 278],⟨areaIndex (1,5,7),true,(222529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[219, 262, 34, 29, 303, 32, 301],⟨areaIndex (0,1,8),true,(152383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[220, 263, 35, 30, 29, 19],⟨areaIndex (0,5,8),true,(182227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 28, 271, 272, 18, 12],⟨areaIndex (1,2,7),true,(10603/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 29, 272, 273, 17, 46],⟨areaIndex (2,3,7),true,(153233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 30, 273, 274, 223, 269],⟨areaIndex (3,5,7),false,(631881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 31, 274, 275, 277, 268, 16],⟨areaIndex (3,7,9),true,(79311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[250, 27, 273, 275, 309, 307, 48],⟨areaIndex (0,1,7),true,(117591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[250, 265, 267, 271, 3, 277, 274],⟨areaIndex (2,7,8),true,(101071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 12, 13, 270, 51, 4],⟨areaIndex (2,3,8),true,(26669/200000)⟩⟩, .regular ⟨.polynomial 24,[1, 14],⟨areaIndex (2,3,5),true,(706973/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(706973/1000000)⟩, ⟨areaIndex (2,3,8),true,(26669/200000)⟩, ⟨areaIndex (2,7,8),true,(101071/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(117591/1000000)⟩, ⟨areaIndex (3,7,9),true,(79311/500000)⟩, ⟨areaIndex (3,5,7),false,(631881/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(153233/1000000)⟩, ⟨areaIndex (1,2,7),true,(10603/100000)⟩, ⟨areaIndex (0,5,8),true,(182227/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(152383/1000000)⟩, ⟨areaIndex (1,5,7),true,(222529/1000000)⟩, ⟨areaIndex (0,7,8),true,(861/6250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 25,[3, 294, 285],⟨areaIndex (0,1,9),true,(303591/1000000)⟩⟩, .regular ⟨.polynomial 26,[306, 13, 281],⟨areaIndex (0,2,4),true,(356577/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[307, 13, 4],⟨areaIndex (0,2,8),true,(331831/1000000)⟩⟩, .regular ⟨.polynomial 28,[303, 11, 275],⟨areaIndex (0,3,5),true,(368227/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 39, 284],⟨areaIndex (1,2,4),true,(192831/500000)⟩⟩, .regular ⟨.polynomial 29,[293, 290, 9],⟨areaIndex (1,3,9),true,(172311/500000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 291, 37],⟨areaIndex (1,5,9),true,(463631/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 39, 281],⟨areaIndex (2,3,4),true,(177837/500000)⟩⟩,
   .regular ⟨.polynomial 42,[287, 10, 22],⟨areaIndex (2,5,8),true,(404807/1000000)⟩⟩, .regular ⟨.polynomial 32,[283, 24, 26],⟨areaIndex (3,4,7),true,(149447/500000)⟩⟩,
   .regular ⟨.polynomial 2,[321, 4, 9, 299, 267],⟨areaIndex (0,1,3),true,(227009/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 290, 31, 291, 30],⟨areaIndex (1,2,7),true,(53109/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(53109/500000)⟩, ⟨areaIndex (0,1,3),true,(227009/1000000)⟩, ⟨areaIndex (3,4,7),true,(149447/500000)⟩,
   ⟨areaIndex (2,5,8),true,(404807/1000000)⟩, ⟨areaIndex (2,3,4),true,(177837/500000)⟩, ⟨areaIndex (1,5,9),true,(463631/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(172311/500000)⟩, ⟨areaIndex (1,2,4),true,(192831/500000)⟩, ⟨areaIndex (0,3,5),true,(368227/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(331831/1000000)⟩, ⟨areaIndex (0,2,4),true,(356577/1000000)⟩, ⟨areaIndex (0,1,9),true,(303591/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 3,[4, 291, 12, 292, 31],⟨areaIndex (2,3,7),true,(76653/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 28, 0, 285, 18],⟨areaIndex (2,3,8),true,(66693/500000)⟩⟩,
   .regular ⟨.polynomial 5,[325, 14, 10, 34, 273],⟨areaIndex (0,2,5),true,(49201/250000)⟩⟩, .regular ⟨.polynomial 44,[0, 287, 11, 6, 244],⟨areaIndex (0,5,8),true,(46131/250000)⟩⟩,
   .regular ⟨.polynomial 7,[39, 304, 295, 41, 296, 305, 277],⟨areaIndex (4,5,7),true,(88197/500000)⟩⟩, .regular ⟨.polynomial 35,[42, 296, 7, 37, 305, 40, 246],⟨areaIndex (1,4,7),true,(188269/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 290, 50, 14, 15, 293, 247],⟨areaIndex (0,4,8),true,(123091/1000000)⟩⟩, .regular ⟨.polynomial 10,[308, 287, 12, 293, 13, 288, 271],⟨areaIndex (1,4,8),true,(161707/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 288, 42, 294, 302, 289, 272],⟨areaIndex (2,4,8),true,(129583/1000000)⟩⟩, .regular ⟨.polynomial 37,[21, 315, 17, 298, 6, 25, 286],⟨areaIndex (5,7,9),true,(74713/500000)⟩⟩,
   .regular ⟨.polynomial 13,[297, 35, 45, 292, 22, 290, 40],⟨areaIndex (5,8,9),true,(176121/1000000)⟩⟩, .regular ⟨.polynomial 38,[323, 4, 297],⟨areaIndex (0,3,4),true,(309091/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(309091/1000000)⟩, ⟨areaIndex (5,8,9),true,(176121/1000000)⟩, ⟨areaIndex (5,7,9),true,(74713/500000)⟩,
   ⟨areaIndex (2,4,8),true,(129583/1000000)⟩, ⟨areaIndex (1,4,8),true,(161707/1000000)⟩, ⟨areaIndex (0,4,8),true,(123091/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(188269/1000000)⟩, ⟨areaIndex (4,5,7),true,(88197/500000)⟩, ⟨areaIndex (0,5,8),true,(46131/250000)⟩,
   ⟨areaIndex (0,2,5),true,(49201/250000)⟩, ⟨areaIndex (2,3,8),true,(66693/500000)⟩, ⟨areaIndex (2,3,7),true,(76653/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 39,[324, 8, 296],⟨areaIndex (0,3,5),true,(92631/250000)⟩⟩, .regular ⟨.polynomial 15,[13, 313, 12],⟨areaIndex (1,2,3),true,(88131/250000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 8, 306],⟨areaIndex (1,2,4),true,(387487/1000000)⟩⟩, .regular ⟨.polynomial 16,[314, 7, 301],⟨areaIndex (1,3,4),true,(347707/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 7, 302],⟨areaIndex (2,3,4),true,(355969/1000000)⟩⟩, .regular ⟨.polynomial 18,[309, 308, 12],⟨areaIndex (2,4,5),true,(181197/500000)⟩⟩,
   .regular ⟨.polynomial 19,[309, 307, 8],⟨areaIndex (2,5,9),true,(167713/500000)⟩⟩, .regular ⟨.polynomial 20,[303, 301, 8],⟨areaIndex (3,5,9),true,(362121/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(88131/250000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(644031/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(318803/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[301, 320, 329, 38, 16, 15, 303],⟨areaIndex (4,7,8),true,(53547/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(53547/500000)⟩, ⟨areaIndex (2,3,4),false,(318803/500000)⟩, ⟨areaIndex (2,4,5),false,(644031/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(88131/250000)⟩, ⟨areaIndex (3,5,9),true,(362121/1000000)⟩, ⟨areaIndex (2,5,9),true,(167713/500000)⟩,
   ⟨areaIndex (2,4,5),true,(181197/500000)⟩, ⟨areaIndex (2,3,4),true,(355969/1000000)⟩, ⟨areaIndex (1,3,4),true,(347707/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(387487/1000000)⟩, ⟨areaIndex (1,2,3),true,(88131/250000)⟩, ⟨areaIndex (0,3,5),true,(92631/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[300, 313, 330, 341, 11, 36, 4],⟨areaIndex (3,5,7),true,(103879/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[301, 314, 331, 342, 337, 23, 307],⟨areaIndex (3,7,8),true,(3097/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[302, 315, 332, 343, 22, 29, 15],⟨areaIndex (5,7,8),true,(211957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[302, 311, 23, 339, 342, 321, 8],⟨areaIndex (2,8,9),true,(4339/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[301, 27, 328, 28, 352, 38, 16],⟨areaIndex (0,4,7),true,(85693/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[302, 28, 329, 29, 50, 38, 341],⟨areaIndex (0,7,8),true,(69061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[271, 5, 321, 29, 9, 331],⟨areaIndex (1,5,7),true,(223733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[272, 315, 34, 29, 356, 32, 354],⟨areaIndex (0,1,8),true,(15281/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[273, 316, 35, 30, 29, 19],⟨areaIndex (0,5,8),true,(185549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 28, 324, 325, 18, 12],⟨areaIndex (1,2,7),true,(106859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 29, 325, 326, 17, 46],⟨areaIndex (2,3,7),true,(153491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 30, 326, 327, 276, 322],⟨areaIndex (3,5,7),false,(78953/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(78953/125000)⟩, ⟨areaIndex (2,3,7),true,(153491/1000000)⟩, ⟨areaIndex (1,2,7),true,(106859/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(185549/1000000)⟩, ⟨areaIndex (0,1,8),true,(15281/100000)⟩, ⟨areaIndex (1,5,7),true,(223733/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(69061/500000)⟩, ⟨areaIndex (0,4,7),true,(85693/500000)⟩, ⟨areaIndex (2,8,9),true,(4339/31250)⟩,
   ⟨areaIndex (5,7,8),true,(211957/1000000)⟩, ⟨areaIndex (3,7,8),true,(3097/31250)⟩, ⟨areaIndex (3,5,7),true,(103879/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 31, 327, 328, 330, 321, 16],⟨areaIndex (3,7,9),true,(496/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[303, 27, 326, 328, 362, 360, 48],⟨areaIndex (0,1,7),true,(14699/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[303, 318, 320, 324, 3, 330, 327],⟨areaIndex (2,7,8),true,(50553/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 12, 13, 323, 51, 4],⟨areaIndex (2,3,8),true,(66763/500000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 14],⟨areaIndex (2,3,5),true,(35353/50000)⟩⟩, .regular ⟨.polynomial 25,[3, 347, 338],⟨areaIndex (0,1,9),true,(37949/125000)⟩⟩,
   .regular ⟨.polynomial 26,[359, 13, 334],⟨areaIndex (0,2,4),true,(178693/500000)⟩⟩, .regular ⟨.polynomial 27,[360, 13, 4],⟨areaIndex (0,2,8),true,(83057/250000)⟩⟩,
   .regular ⟨.polynomial 28,[356, 11, 328],⟨areaIndex (0,3,5),true,(371549/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 39, 337],⟨areaIndex (1,2,4),true,(12129/31250)⟩⟩,
   .regular ⟨.polynomial 29,[346, 343, 9],⟨areaIndex (1,3,9),true,(4309/12500)⟩⟩, .regular ⟨.polynomial 30,[16, 344, 37],⟨areaIndex (1,5,9),true,(466159/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(466159/1000000)⟩, ⟨areaIndex (1,3,9),true,(4309/12500)⟩, ⟨areaIndex (1,2,4),true,(12129/31250)⟩,
   ⟨areaIndex (0,3,5),true,(371549/1000000)⟩, ⟨areaIndex (0,2,8),true,(83057/250000)⟩, ⟨areaIndex (0,2,4),true,(178693/500000)⟩,
   ⟨areaIndex (0,1,9),true,(37949/125000)⟩, ⟨areaIndex (2,3,5),true,(35353/50000)⟩, ⟨areaIndex (2,3,8),true,(66763/500000)⟩,
   ⟨areaIndex (2,7,8),true,(50553/500000)⟩, ⟨areaIndex (0,1,7),true,(14699/125000)⟩, ⟨areaIndex (3,7,9),true,(496/3125)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 31,[8, 39, 334],⟨areaIndex (2,3,4),true,(356109/1000000)⟩⟩, .regular ⟨.polynomial 42,[340, 10, 22],⟨areaIndex (2,5,8),true,(406063/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[336, 24, 26],⟨areaIndex (3,4,7),true,(149599/500000)⟩⟩, .regular ⟨.polynomial 2,[374, 4, 9, 352, 320],⟨areaIndex (0,1,3),true,(227019/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 343, 31, 344, 30],⟨areaIndex (1,2,7),true,(13369/125000)⟩⟩, .regular ⟨.polynomial 3,[4, 344, 12, 345, 31],⟨areaIndex (2,3,7),true,(38381/250000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 28, 0, 338, 18],⟨areaIndex (2,3,8),true,(16693/125000)⟩⟩, .regular ⟨.polynomial 5,[378, 14, 10, 34, 326],⟨areaIndex (0,2,5),true,(99357/500000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 340, 11, 6, 297],⟨areaIndex (0,5,8),true,(186717/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 357, 348, 41, 349, 358, 330],⟨areaIndex (4,5,7),true,(176493/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[42, 349, 7, 37, 358, 40, 299],⟨areaIndex (1,4,7),true,(1891/10000)⟩⟩, .regular ⟨.polynomial 36,[16, 343, 50, 14, 15, 346, 300],⟨areaIndex (0,4,8),true,(123793/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(123793/1000000)⟩, ⟨areaIndex (1,4,7),true,(1891/10000)⟩, ⟨areaIndex (4,5,7),true,(176493/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(186717/1000000)⟩, ⟨areaIndex (0,2,5),true,(99357/500000)⟩, ⟨areaIndex (2,3,8),true,(16693/125000)⟩,
   ⟨areaIndex (2,3,7),true,(38381/250000)⟩, ⟨areaIndex (1,2,7),true,(13369/125000)⟩, ⟨areaIndex (0,1,3),true,(227019/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(149599/500000)⟩, ⟨areaIndex (2,5,8),true,(406063/1000000)⟩, ⟨areaIndex (2,3,4),true,(356109/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 10,[361, 340, 12, 346, 13, 341, 324],⟨areaIndex (1,4,8),true,(162007/1000000)⟩⟩, .regular ⟨.polynomial 11,[20, 341, 42, 347, 355, 342, 325],⟨areaIndex (2,4,8),true,(8109/62500)⟩⟩,
   .regular ⟨.polynomial 37,[21, 368, 17, 351, 6, 25, 339],⟨areaIndex (5,7,9),true,(75077/500000)⟩⟩, .regular ⟨.polynomial 13,[350, 35, 45, 345, 22, 343, 40],⟨areaIndex (5,8,9),true,(2203/12500)⟩⟩,
   .regular ⟨.polynomial 38,[376, 4, 350],⟨areaIndex (0,3,4),true,(309793/1000000)⟩⟩, .regular ⟨.polynomial 39,[377, 8, 349],⟨areaIndex (0,3,5),true,(372717/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 366, 12],⟨areaIndex (1,2,3),true,(88369/250000)⟩⟩, .regular ⟨.polynomial 40,[14, 8, 359],⟨areaIndex (1,2,4),true,(97263/250000)⟩⟩,
   .regular ⟨.polynomial 16,[367, 7, 354],⟨areaIndex (1,3,4),true,(348007/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 7, 355],⟨areaIndex (2,3,4),true,(5567/15625)⟩⟩,
   .regular ⟨.polynomial 18,[362, 361, 12],⟨areaIndex (2,4,5),true,(362493/1000000)⟩⟩, .regular ⟨.polynomial 19,[362, 360, 8],⟨areaIndex (2,5,9),true,(168077/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(168077/500000)⟩, ⟨areaIndex (2,4,5),true,(362493/1000000)⟩, ⟨areaIndex (2,3,4),true,(5567/15625)⟩,
   ⟨areaIndex (1,3,4),true,(348007/1000000)⟩, ⟨areaIndex (1,2,4),true,(97263/250000)⟩, ⟨areaIndex (1,2,3),true,(88369/250000)⟩,
   ⟨areaIndex (0,3,5),true,(372717/1000000)⟩, ⟨areaIndex (0,3,4),true,(309793/1000000)⟩, ⟨areaIndex (5,8,9),true,(2203/12500)⟩,
   ⟨areaIndex (5,7,9),true,(75077/500000)⟩, ⟨areaIndex (2,4,8),true,(8109/62500)⟩, ⟨areaIndex (1,4,8),true,(162007/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 20,[356, 354, 8],⟨areaIndex (3,5,9),true,(1132/3125)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(88369/250000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(10058/15625)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(637507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[354, 373, 382, 38, 16, 15, 356],⟨areaIndex (4,7,8),true,(26809/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[353, 366, 383, 394, 11, 36, 4],⟨areaIndex (3,5,7),true,(51993/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[354, 367, 384, 395, 390, 23, 360],⟨areaIndex (3,7,8),true,(12391/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[355, 368, 385, 396, 22, 29, 15],⟨areaIndex (5,7,8),true,(106281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[355, 364, 23, 392, 395, 374, 8],⟨areaIndex (2,8,9),true,(69463/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[354, 27, 381, 28, 405, 38, 16],⟨areaIndex (0,4,7),true,(21477/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[355, 28, 382, 29, 50, 38, 394],⟨areaIndex (0,7,8),true,(8643/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[324, 5, 374, 29, 9, 384],⟨areaIndex (1,5,7),true,(14021/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(14021/62500)⟩, ⟨areaIndex (0,7,8),true,(8643/62500)⟩, ⟨areaIndex (0,4,7),true,(21477/125000)⟩,
   ⟨areaIndex (2,8,9),true,(69463/500000)⟩, ⟨areaIndex (5,7,8),true,(106281/500000)⟩, ⟨areaIndex (3,7,8),true,(12391/125000)⟩,
   ⟨areaIndex (3,5,7),true,(51993/125000)⟩, ⟨areaIndex (4,7,8),true,(26809/250000)⟩, ⟨areaIndex (2,3,4),false,(637507/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(10058/15625)⟩, ⟨areaIndex (1,2,5),true,(88369/250000)⟩, ⟨areaIndex (3,5,9),true,(1132/3125)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[325, 368, 34, 29, 409, 32, 407],⟨areaIndex (0,1,8),true,(153/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[326, 369, 35, 30, 29, 19],⟨areaIndex (0,5,8),true,(4681/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 28, 377, 378, 18, 12],⟨areaIndex (1,2,7),true,(26819/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 29, 378, 379, 17, 46],⟨areaIndex (2,3,7),true,(76813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 30, 379, 380, 329, 375],⟨areaIndex (3,5,7),false,(9867/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 31, 380, 381, 383, 374, 16],⟨areaIndex (3,7,9),true,(15877/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[355, 370, 372, 376, 2, 382, 379],⟨areaIndex (2,7,8),true,(25281/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 11, 12, 375, 50, 3],⟨areaIndex (2,3,8),true,(26723/200000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 13],⟨areaIndex (2,3,5),true,(353551/500000)⟩⟩, .regular ⟨.polynomial 26,[410, 11, 385],⟨areaIndex (0,2,4),true,(44727/125000)⟩⟩,
   .regular ⟨.polynomial 27,[411, 11, 3],⟨areaIndex (0,2,8),true,(83103/250000)⟩⟩, .regular ⟨.polynomial 28,[407, 9, 379],⟨areaIndex (0,3,5),true,(9331/25000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(9331/25000)⟩, ⟨areaIndex (0,2,8),true,(83103/250000)⟩, ⟨areaIndex (0,2,4),true,(44727/125000)⟩,
   ⟨areaIndex (2,3,5),true,(353551/500000)⟩, ⟨areaIndex (2,3,8),true,(26723/200000)⟩, ⟨areaIndex (2,7,8),true,(25281/250000)⟩,
   ⟨areaIndex (3,7,9),true,(15877/100000)⟩, ⟨areaIndex (3,5,7),false,(9867/15625)⟩, ⟨areaIndex (2,3,7),true,(76813/500000)⟩,
   ⟨areaIndex (1,2,7),true,(26819/250000)⟩, ⟨areaIndex (0,5,8),true,(4681/25000)⟩, ⟨areaIndex (0,1,8),true,(153/1000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 41,[9, 37, 388],⟨areaIndex (1,2,4),true,(6084/15625)⟩⟩, .regular ⟨.polynomial 29,[397, 394, 7],⟨areaIndex (1,3,9),true,(34477/100000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 395, 35],⟨areaIndex (1,5,9),true,(46749/100000)⟩⟩, .regular ⟨.polynomial 31,[7, 37, 385],⟨areaIndex (2,3,4),true,(356359/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[391, 9, 20],⟨areaIndex (2,5,8),true,(203343/500000)⟩⟩, .regular ⟨.polynomial 32,[387, 22, 24],⟨areaIndex (3,4,7),true,(74841/250000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 393, 28, 394, 27],⟨areaIndex (1,2,7),true,(107323/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 394, 10, 395, 28],⟨areaIndex (2,3,7),true,(153643/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 25, 0, 388, 15],⟨areaIndex (2,3,8),true,(16703/125000)⟩⟩, .regular ⟨.polynomial 5,[428, 12, 9, 31, 376],⟨areaIndex (0,2,5),true,(199679/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 390, 10, 5, 347],⟨areaIndex (0,5,8),true,(187829/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 407, 398, 38, 399, 408, 380],⟨areaIndex (4,5,7),true,(88273/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(88273/500000)⟩, ⟨areaIndex (0,5,8),true,(187829/1000000)⟩, ⟨areaIndex (0,2,5),true,(199679/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(16703/125000)⟩, ⟨areaIndex (2,3,7),true,(153643/1000000)⟩, ⟨areaIndex (1,2,7),true,(107323/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(74841/250000)⟩, ⟨areaIndex (2,5,8),true,(203343/500000)⟩, ⟨areaIndex (2,3,4),true,(356359/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(46749/100000)⟩, ⟨areaIndex (1,3,9),true,(34477/100000)⟩, ⟨areaIndex (1,2,4),true,(6084/15625)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 35,[39, 399, 6, 34, 408, 37, 349],⟨areaIndex (1,4,7),true,(189519/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 393, 47, 13, 14, 396, 350],⟨areaIndex (0,4,8),true,(31041/250000)⟩⟩,
   .regular ⟨.polynomial 10,[411, 390, 11, 396, 12, 391, 374],⟨areaIndex (1,4,8),true,(32433/200000)⟩⟩, .regular ⟨.polynomial 11,[18, 391, 39, 397, 405, 392, 375],⟨areaIndex (2,4,8),true,(16229/125000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 418, 16, 401, 6, 22, 389],⟨areaIndex (5,7,9),true,(150523/1000000)⟩⟩, .regular ⟨.polynomial 13,[400, 32, 42, 395, 20, 393, 37],⟨areaIndex (5,8,9),true,(176299/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[426, 4, 400],⟨areaIndex (0,3,4),true,(77541/250000)⟩⟩, .regular ⟨.polynomial 39,[427, 8, 399],⟨areaIndex (0,3,5),true,(373829/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 416, 12],⟨areaIndex (1,2,3),true,(176983/500000)⟩⟩, .regular ⟨.polynomial 40,[14, 8, 409],⟨areaIndex (1,2,4),true,(194921/500000)⟩⟩,
   .regular ⟨.polynomial 16,[417, 7, 404],⟨areaIndex (1,3,4),true,(69633/200000)⟩⟩, .regular ⟨.polynomial 17,[14, 7, 405],⟨areaIndex (2,3,4),true,(44557/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(44557/125000)⟩, ⟨areaIndex (1,3,4),true,(69633/200000)⟩, ⟨areaIndex (1,2,4),true,(194921/500000)⟩,
   ⟨areaIndex (1,2,3),true,(176983/500000)⟩, ⟨areaIndex (0,3,5),true,(373829/1000000)⟩, ⟨areaIndex (0,3,4),true,(77541/250000)⟩,
   ⟨areaIndex (5,8,9),true,(176299/1000000)⟩, ⟨areaIndex (5,7,9),true,(150523/1000000)⟩, ⟨areaIndex (2,4,8),true,(16229/125000)⟩,
   ⟨areaIndex (1,4,8),true,(32433/200000)⟩, ⟨areaIndex (0,4,8),true,(31041/250000)⟩, ⟨areaIndex (1,4,7),true,(189519/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 18,[412, 411, 12],⟨areaIndex (2,4,5),true,(181273/500000)⟩⟩, .regular ⟨.polynomial 19,[412, 410, 8],⟨areaIndex (2,5,9),true,(336523/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[406, 404, 8],⟨areaIndex (3,5,9),true,(362299/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(176983/500000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(80443/125000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(318727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[404, 423, 432, 88, 16, 15, 406],⟨areaIndex (4,7,8),true,(6707/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[403, 416, 433, 444, 11, 34, 4],⟨areaIndex (3,5,7),true,(2601/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[404, 417, 434, 445, 440, 23, 410],⟨areaIndex (3,7,8),true,(4957/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[405, 418, 435, 446, 22, 28, 15],⟨areaIndex (5,7,8),true,(42573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[405, 414, 23, 442, 445, 424, 8],⟨areaIndex (2,8,9),true,(69483/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[404, 27, 431, 28, 455, 37, 16],⟨areaIndex (0,4,7),true,(4301/25000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(4301/25000)⟩, ⟨areaIndex (2,8,9),true,(69483/500000)⟩, ⟨areaIndex (5,7,8),true,(42573/200000)⟩,
   ⟨areaIndex (3,7,8),true,(4957/50000)⟩, ⟨areaIndex (3,5,7),true,(2601/6250)⟩, ⟨areaIndex (4,7,8),true,(6707/62500)⟩,
   ⟨areaIndex (2,3,4),false,(318727/500000)⟩, ⟨areaIndex (2,4,5),false,(80443/125000)⟩, ⟨areaIndex (1,2,5),true,(176983/500000)⟩,
   ⟨areaIndex (3,5,9),true,(362299/1000000)⟩, ⟨areaIndex (2,5,9),true,(336523/1000000)⟩, ⟨areaIndex (2,4,5),true,(181273/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[405, 28, 432, 29, 47, 37, 444],⟨areaIndex (0,7,8),true,(27673/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[374, 5, 424, 29, 9, 434],⟨areaIndex (1,5,7),true,(44929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[375, 418, 33, 29, 28, 18],⟨areaIndex (0,5,8),true,(188093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[10, 27, 426, 427, 17, 11],⟨areaIndex (1,2,7),true,(107489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 28, 427, 428, 16, 43],⟨areaIndex (2,3,7),true,(153697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 29, 428, 429, 378, 424],⟨areaIndex (3,5,7),false,(78927/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 30, 429, 430, 432, 423, 15],⟨areaIndex (3,7,9),true,(39699/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[404, 419, 421, 425, 2, 431, 428],⟨areaIndex (2,7,8),true,(101133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 10, 11, 424, 47, 3],⟨areaIndex (2,3,8),true,(133661/1000000)⟩⟩, .regular ⟨.polynomial 24,[1, 12],⟨areaIndex (2,3,5),true,(707123/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[459, 10, 434],⟨areaIndex (0,2,4),true,(8951/25000)⟩⟩, .regular ⟨.polynomial 27,[460, 10, 3],⟨areaIndex (0,2,8),true,(166249/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(166249/500000)⟩, ⟨areaIndex (0,2,4),true,(8951/25000)⟩, ⟨areaIndex (2,3,5),true,(707123/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(133661/1000000)⟩, ⟨areaIndex (2,7,8),true,(101133/1000000)⟩, ⟨areaIndex (3,7,9),true,(39699/250000)⟩,
   ⟨areaIndex (3,5,7),false,(78927/125000)⟩, ⟨areaIndex (2,3,7),true,(153697/1000000)⟩, ⟨areaIndex (1,2,7),true,(107489/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(188093/1000000)⟩, ⟨areaIndex (1,5,7),true,(44929/200000)⟩, ⟨areaIndex (0,7,8),true,(27673/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 28,[456, 9, 428],⟨areaIndex (0,3,5),true,(374093/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 36, 437],⟨areaIndex (1,2,4),true,(48751/125000)⟩⟩,
   .regular ⟨.polynomial 29,[446, 443, 7],⟨areaIndex (1,3,9),true,(86199/250000)⟩⟩, .regular ⟨.polynomial 30,[13, 444, 34],⟨areaIndex (1,5,9),true,(58521/125000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 36, 434],⟨areaIndex (2,3,4),true,(356493/1000000)⟩⟩, .regular ⟨.polynomial 42,[440, 9, 19],⟨areaIndex (2,5,8),true,(203499/500000)⟩⟩,
   .regular ⟨.polynomial 32,[436, 21, 23],⟨areaIndex (3,4,7),true,(74863/250000)⟩⟩, .regular ⟨.polynomial 43,[5, 442, 27, 443, 26],⟨areaIndex (1,2,7),true,(107513/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 443, 10, 444, 27],⟨areaIndex (2,3,7),true,(30741/200000)⟩⟩, .regular ⟨.polynomial 33,[11, 24, 0, 437, 15],⟨areaIndex (2,3,8),true,(26733/200000)⟩⟩,
   .regular ⟨.polynomial 5,[477, 12, 9, 30, 425],⟨areaIndex (0,2,5),true,(20017/100000)⟩⟩, .regular ⟨.polynomial 44,[0, 439, 10, 5, 396],⟨areaIndex (0,5,8),true,(188391/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(188391/1000000)⟩, ⟨areaIndex (0,2,5),true,(20017/100000)⟩, ⟨areaIndex (2,3,8),true,(26733/200000)⟩,
   ⟨areaIndex (2,3,7),true,(30741/200000)⟩, ⟨areaIndex (1,2,7),true,(107513/1000000)⟩, ⟨areaIndex (3,4,7),true,(74863/250000)⟩,
   ⟨areaIndex (2,5,8),true,(203499/500000)⟩, ⟨areaIndex (2,3,4),true,(356493/1000000)⟩, ⟨areaIndex (1,5,9),true,(58521/125000)⟩,
   ⟨areaIndex (1,3,9),true,(86199/250000)⟩, ⟨areaIndex (1,2,4),true,(48751/125000)⟩, ⟨areaIndex (0,3,5),true,(374093/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 7,[35, 456, 447, 37, 448, 457, 429],⟨areaIndex (4,5,7),true,(7063/40000)⟩⟩, .regular ⟨.polynomial 35,[38, 448, 6, 33, 457, 36, 398],⟨areaIndex (1,4,7),true,(189737/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 442, 46, 13, 14, 445, 399],⟨areaIndex (0,4,8),true,(62177/500000)⟩⟩, .regular ⟨.polynomial 10,[460, 439, 11, 445, 12, 440, 423],⟨areaIndex (1,4,8),true,(32449/200000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 440, 38, 446, 454, 441, 424],⟨areaIndex (2,4,8),true,(129877/1000000)⟩⟩, .regular ⟨.polynomial 37,[19, 467, 16, 450, 6, 22, 438],⟨areaIndex (5,7,9),true,(150711/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[449, 31, 41, 444, 20, 442, 36],⟨areaIndex (5,8,9),true,(176331/1000000)⟩⟩, .regular ⟨.polynomial 39,[475, 7, 447],⟨areaIndex (0,3,5),true,(374391/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 464, 11],⟨areaIndex (1,2,3),true,(177109/500000)⟩⟩, .regular ⟨.polynomial 40,[13, 7, 457],⟨areaIndex (1,2,4),true,(1561/4000)⟩⟩,
   .regular ⟨.polynomial 16,[465, 6, 452],⟨areaIndex (1,3,4),true,(69649/200000)⟩⟩, .regular ⟨.polynomial 17,[13, 6, 453],⟨areaIndex (2,3,4),true,(178271/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(178271/500000)⟩, ⟨areaIndex (1,3,4),true,(69649/200000)⟩, ⟨areaIndex (1,2,4),true,(1561/4000)⟩,
   ⟨areaIndex (1,2,3),true,(177109/500000)⟩, ⟨areaIndex (0,3,5),true,(374391/1000000)⟩, ⟨areaIndex (5,8,9),true,(176331/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(150711/1000000)⟩, ⟨areaIndex (2,4,8),true,(129877/1000000)⟩, ⟨areaIndex (1,4,8),true,(32449/200000)⟩,
   ⟨areaIndex (0,4,8),true,(62177/500000)⟩, ⟨areaIndex (1,4,7),true,(189737/1000000)⟩, ⟨areaIndex (4,5,7),true,(7063/40000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 18,[460, 459, 11],⟨areaIndex (2,4,5),true,(14503/40000)⟩⟩, .regular ⟨.polynomial 19,[460, 458, 7],⟨areaIndex (2,5,9),true,(336711/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[454, 452, 7],⟨areaIndex (3,5,9),true,(362331/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(177109/500000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(321729/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[451, 470, 479, 135, 14, 13, 453],⟨areaIndex (4,7,8),true,(2147/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[450, 463, 480, 491, 10, 32, 3],⟨areaIndex (3,5,7),true,(41627/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[451, 464, 481, 492, 487, 21, 457],⟨areaIndex (3,7,8),true,(49573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[452, 465, 482, 493, 20, 26, 13],⟨areaIndex (5,7,8),true,(10651/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[452, 461, 21, 489, 139, 477, 43],⟨areaIndex (1,7,8),true,(109719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[419, 3, 469, 25, 6, 479],⟨areaIndex (1,5,7),true,(56201/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[420, 463, 29, 25, 24, 15],⟨areaIndex (0,5,8),true,(7541/40000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(7541/40000)⟩, ⟨areaIndex (1,5,7),true,(56201/250000)⟩, ⟨areaIndex (1,7,8),true,(109719/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(10651/50000)⟩, ⟨areaIndex (3,7,8),true,(49573/500000)⟩, ⟨areaIndex (3,5,7),true,(41627/100000)⟩,
   ⟨areaIndex (4,7,8),true,(2147/20000)⟩, ⟨areaIndex (2,4,5),false,(321729/500000)⟩, ⟨areaIndex (1,2,5),true,(177109/500000)⟩,
   ⟨areaIndex (3,5,9),true,(362331/1000000)⟩, ⟨areaIndex (2,5,9),true,(336711/1000000)⟩, ⟨areaIndex (2,4,5),true,(14503/40000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[7, 23, 471, 472, 14, 8],⟨areaIndex (1,2,7),true,(107599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 24, 472, 473, 13, 39],⟨areaIndex (2,3,7),true,(153733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 25, 473, 474, 423, 469],⟨areaIndex (3,5,7),false,(631379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 26, 474, 475, 477, 468, 12],⟨areaIndex (3,7,9),true,(158809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[449, 464, 466, 470, 2, 476, 473],⟨areaIndex (2,7,8),true,(50569/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 8, 9, 469, 43, 3],⟨areaIndex (2,3,8),true,(33421/250000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 10],⟨areaIndex (2,3,5),true,(353567/500000)⟩⟩, .regular ⟨.polynomial 28,[499, 7, 471],⟨areaIndex (0,3,5),true,(14981/40000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 30, 480],⟨areaIndex (1,2,4),true,(6099/15625)⟩⟩, .regular ⟨.polynomial 29,[489, 486, 5],⟨areaIndex (1,3,9),true,(344809/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 487, 28],⟨areaIndex (1,5,9),true,(93703/200000)⟩⟩, .regular ⟨.polynomial 31,[5, 30, 477],⟨areaIndex (2,3,4),true,(356561/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(356561/1000000)⟩, ⟨areaIndex (1,5,9),true,(93703/200000)⟩, ⟨areaIndex (1,3,9),true,(344809/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(6099/15625)⟩, ⟨areaIndex (0,3,5),true,(14981/40000)⟩, ⟨areaIndex (2,3,5),true,(353567/500000)⟩,
   ⟨areaIndex (2,3,8),true,(33421/250000)⟩, ⟨areaIndex (2,7,8),true,(50569/500000)⟩, ⟨areaIndex (3,7,9),true,(158809/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(631379/1000000)⟩, ⟨areaIndex (2,3,7),true,(153733/1000000)⟩, ⟨areaIndex (1,2,7),true,(107599/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 42,[483, 7, 15],⟨areaIndex (2,5,8),true,(203579/500000)⟩⟩, .regular ⟨.polynomial 32,[479, 17, 19],⟨areaIndex (3,4,7),true,(37437/125000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 485, 22, 486, 21],⟨areaIndex (1,2,7),true,(107611/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 486, 8, 487, 22],⟨areaIndex (2,3,7),true,(153737/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 20, 0, 480, 13],⟨areaIndex (2,3,8),true,(66843/500000)⟩⟩, .regular ⟨.polynomial 5,[520, 10, 9, 25, 468],⟨areaIndex (0,2,5),true,(200421/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 482, 10, 5, 439],⟨areaIndex (0,5,8),true,(47169/250000)⟩⟩, .regular ⟨.polynomial 7,[30, 499, 490, 32, 491, 500, 472],⟨areaIndex (4,5,7),true,(176589/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[33, 491, 6, 28, 500, 31, 441],⟨areaIndex (1,4,7),true,(189849/1000000)⟩⟩, .regular ⟨.polynomial 10,[502, 481, 10, 487, 11, 482, 465],⟨areaIndex (1,4,8),true,(81143/500000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 482, 32, 488, 496, 483, 466],⟨areaIndex (2,4,8),true,(1299/10000)⟩⟩, .regular ⟨.polynomial 39,[515, 4, 487],⟨areaIndex (0,3,5),true,(93669/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(93669/250000)⟩, ⟨areaIndex (2,4,8),true,(1299/10000)⟩, ⟨areaIndex (1,4,8),true,(81143/500000)⟩,
   ⟨areaIndex (1,4,7),true,(189849/1000000)⟩, ⟨areaIndex (4,5,7),true,(176589/1000000)⟩, ⟨areaIndex (0,5,8),true,(47169/250000)⟩,
   ⟨areaIndex (0,2,5),true,(200421/1000000)⟩, ⟨areaIndex (2,3,8),true,(66843/500000)⟩, ⟨areaIndex (2,3,7),true,(153737/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(107611/1000000)⟩, ⟨areaIndex (3,4,7),true,(37437/125000)⟩, ⟨areaIndex (2,5,8),true,(203579/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 15,[9, 504, 8],⟨areaIndex (1,2,3),true,(88587/250000)⟩⟩, .regular ⟨.polynomial 40,[10, 4, 497],⟨areaIndex (1,2,4),true,(19523/50000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 28, 21],⟨areaIndex (1,2,8),true,(79617/250000)⟩⟩, .regular ⟨.polynomial 17,[10, 4, 493],⟨areaIndex (2,3,4),true,(178293/500000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (1,2,5),true,(88587/250000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,4,5),false,(321707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[485, 494, 11, 522, 172, 510, 31],⟨areaIndex (1,7,8),true,(13717/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[452, 495, 18, 14, 2, 512],⟨areaIndex (1,5,8),true,(193/625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[2, 12, 503, 504, 6, 3],⟨areaIndex (1,2,7),true,(21531/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[3, 13, 504, 505, 5, 26],⟨areaIndex (2,3,7),true,(153751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[479, 494, 496, 500, 0, 506, 503],⟨areaIndex (2,7,8),true,(5057/50000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(5057/50000)⟩, ⟨areaIndex (2,3,7),true,(153751/1000000)⟩, ⟨areaIndex (1,2,7),true,(21531/200000)⟩,
   ⟨areaIndex (1,5,8),true,(193/625)⟩, ⟨areaIndex (1,7,8),true,(13717/125000)⟩, ⟨areaIndex (2,4,5),false,(321707/500000)⟩,
   ⟨areaIndex (1,2,5),true,(88587/250000)⟩, ⟨areaIndex (2,3,4),true,(178293/500000)⟩, ⟨areaIndex (1,2,8),true,(79617/250000)⟩,
   ⟨areaIndex (1,2,4),true,(19523/50000)⟩, ⟨areaIndex (1,2,3),true,(88587/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(37949/125000)⟩, ⟨areaIndex (0,3,5),true,(93669/250000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(88587/250000)⟩,
   ⟨areaIndex (1,2,4),false,(774561/1000000)⟩, ⟨areaIndex (1,2,7),true,(21531/200000)⟩, ⟨areaIndex (1,2,8),true,(79617/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(344809/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(81143/500000)⟩, ⟨areaIndex (1,5,8),true,(193/625)⟩, ⟨areaIndex (1,7,8),true,(13717/125000)⟩,
   ⟨areaIndex (2,3,4),true,(178293/500000)⟩, ⟨areaIndex (2,3,7),true,(153751/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(203579/500000)⟩, ⟨areaIndex (2,7,8),true,(5057/50000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmmStage0
