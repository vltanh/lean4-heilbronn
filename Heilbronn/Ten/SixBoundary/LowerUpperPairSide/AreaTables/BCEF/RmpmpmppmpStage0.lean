module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmpStage0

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(6221829269/7812500000)⟩, ⟨areaIndex (2,4,5),false,(213575380349/250000000000)⟩, ⟨areaIndex (1,5,9),false,(1861131371/1953125000)⟩,
   ⟨areaIndex (1,4,9),false,(111623/125000)⟩, ⟨areaIndex (1,3,9),false,(10980019641/15625000000)⟩, ⟨areaIndex (1,3,5),false,(123755939/125000000)⟩,
   ⟨areaIndex (1,3,4),false,(111623/125000)⟩, ⟨areaIndex (1,2,9),false,(1693964907/3906250000)⟩, ⟨areaIndex (1,2,8),false,(27404742741/40000000000)⟩,
   ⟨areaIndex (1,2,4),false,(774561/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(878153568129/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(34761/40000)⟩, ⟨areaIndex (0,2,9),false,(153816912077/250000000000)⟩, ⟨areaIndex (0,1,9),false,(40745161043/62500000000)⟩,
   ⟨areaIndex (0,1,3),false,(190290869853/250000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303479/500000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(175583795849/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(13377/125000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (1861131371/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (111623/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (111623/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (1693964907/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (27404742741/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (878153568129/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303479/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation49 : Relation := .affine (1,2,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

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
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 35, 16],⟨areaIndex (1,4,8),false,(65123/125000)⟩⟩, .regular ⟨.polynomial 1,[61, 50, 58, 52, 16],⟨areaIndex (0,5,9),true,(28407/250000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 40, 59, 43, 4],⟨areaIndex (0,1,3),true,(204941/1000000)⟩⟩, .regular ⟨.polynomial 3,[45, 39, 43, 40, 7],⟨areaIndex (1,4,7),true,(128769/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 31, 37, 34, 5],⟨areaIndex (2,3,7),true,(105921/1000000)⟩⟩, .regular ⟨.polynomial 5,[61, 25, 55, 38, 17],⟨areaIndex (2,3,8),true,(2237/20000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 22, 41, 35, 5],⟨areaIndex (2,8,9),true,(99607/1000000)⟩⟩, .regular ⟨.polynomial 7,[28, 65, 44, 57, 45, 54, 13],⟨areaIndex (0,8,9),true,(55509/500000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 48, 35, 50, 38, 49, 18],⟨areaIndex (4,5,7),true,(156111/1000000)⟩⟩, .regular ⟨.polynomial 9,[36, 48, 34, 50, 35, 49, 19],⟨areaIndex (5,7,8),true,(65593/500000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 38, 46, 44, 48, 40, 19],⟨areaIndex (3,7,9),true,(6281/62500)⟩⟩, .regular ⟨.polynomial 11,[72, 30, 48, 61, 68, 33, 22],⟨areaIndex (1,3,8),true,(57189/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(57189/500000)⟩, ⟨areaIndex (3,7,9),true,(6281/62500)⟩, ⟨areaIndex (5,7,8),true,(65593/500000)⟩,
   ⟨areaIndex (4,5,7),true,(156111/1000000)⟩, ⟨areaIndex (0,8,9),true,(55509/500000)⟩, ⟨areaIndex (2,8,9),true,(99607/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(2237/20000)⟩, ⟨areaIndex (2,3,7),true,(105921/1000000)⟩, ⟨areaIndex (1,4,7),true,(128769/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(204941/1000000)⟩, ⟨areaIndex (0,5,9),true,(28407/250000)⟩, ⟨areaIndex (1,4,8),false,(65123/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 58, 63, 48, 72, 1, 27],⟨areaIndex (5,7,9),true,(60263/500000)⟩⟩, .regular ⟨.polynomial 13,[60, 5, 29],⟨areaIndex (0,4,9),true,(148509/500000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 54, 9],⟨areaIndex (1,2,3),true,(291921/1000000)⟩⟩, .regular ⟨.polynomial 15,[60, 11, 45],⟨areaIndex (1,2,4),true,(314769/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 52, 5],⟨areaIndex (1,3,9),true,(8953/31250)⟩⟩, .regular ⟨.polynomial 17,[11, 46, 39],⟨areaIndex (2,3,4),true,(5957/20000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 45, 9],⟨areaIndex (2,4,5),true,(342111/1000000)⟩⟩, .regular ⟨.polynomial 19,[48, 12, 35],⟨areaIndex (2,4,9),true,(285607/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 45, 10],⟨areaIndex (2,5,8),true,(158593/500000)⟩⟩, .regular ⟨.polynomial 21,[48, 45, 8],⟨areaIndex (2,5,9),true,(153263/500000)⟩⟩,
   .regular ⟨.polynomial 22,[74],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 22,[20],⟨areaIndex (0,3,4),false,(795059/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(795059/1000000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(153263/500000)⟩,
   ⟨areaIndex (2,5,8),true,(158593/500000)⟩, ⟨areaIndex (2,4,9),true,(285607/1000000)⟩, ⟨areaIndex (2,4,5),true,(342111/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(5957/20000)⟩, ⟨areaIndex (1,3,9),true,(8953/31250)⟩, ⟨areaIndex (1,2,4),true,(314769/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(291921/1000000)⟩, ⟨areaIndex (0,4,9),true,(148509/500000)⟩, ⟨areaIndex (5,7,9),true,(60263/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[5],⟨areaIndex (2,4,9),false,(657889/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (4,5,9),false,(346737/500000)⟩⟩,
   .regular ⟨.polynomial 25,[11],⟨areaIndex (1,2,5),true,(291921/1000000)⟩⟩, .regular ⟨.polynomial 26,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 26,[61],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 27,[11],⟨areaIndex (2,4,5),false,(14043/20000)⟩⟩,
   .regular ⟨.polynomial 27,[11],⟨areaIndex (2,3,4),false,(657889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[45, 67, 77, 90, 81, 19, 50],⟨areaIndex (3,7,8),true,(96049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[8, 54, 79, 82, 91, 72, 28],⟨areaIndex (1,7,8),true,(97183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 55, 80, 83, 86, 65, 13],⟨areaIndex (2,8,9),true,(68643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 56, 81, 84, 80, 23, 51],⟨areaIndex (7,8,9),true,(115633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[45, 30, 75, 80, 93, 89, 85],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(4717/40000)⟩, ⟨areaIndex (7,8,9),true,(115633/1000000)⟩, ⟨areaIndex (2,8,9),true,(68643/500000)⟩,
   ⟨areaIndex (1,7,8),true,(97183/1000000)⟩, ⟨areaIndex (3,7,8),true,(96049/1000000)⟩, ⟨areaIndex (2,3,4),false,(657889/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(14043/20000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(291921/1000000)⟩, ⟨areaIndex (4,5,9),false,(346737/500000)⟩, ⟨areaIndex (2,4,9),false,(657889/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[44, 61, 3, 81, 19, 68, 55],⟨areaIndex (3,7,9),true,(23853/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[41, 0, 73, 77, 98, 89, 23],⟨areaIndex (0,4,7),true,(77461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[42, 1, 74, 78, 98, 89, 36],⟨areaIndex (0,5,7),true,(24069/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 30, 66, 69, 21, 72],⟨areaIndex (2,3,7),true,(13137/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 31, 67, 70, 9, 11],⟨areaIndex (3,4,7),false,(32759/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 32, 68, 71, 13, 64],⟨areaIndex (3,5,7),false,(327209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[12, 33, 69, 72, 17, 16],⟨areaIndex (4,7,9),false,(37107/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[18, 59, 9, 72, 52, 50],⟨areaIndex (1,2,8),false,(308439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[19, 60, 10, 73, 28, 81],⟨areaIndex (1,4,8),true,(713/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[45, 32, 69, 72, 107, 105, 102],⟨areaIndex (0,1,7),true,(717/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 64, 14, 68, 97, 94, 7],⟨areaIndex (0,5,8),true,(65427/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 37, 15, 67, 80, 7],⟨areaIndex (2,3,8),true,(120527/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(120527/1000000)⟩, ⟨areaIndex (0,5,8),true,(65427/500000)⟩, ⟨areaIndex (0,1,7),true,(717/6250)⟩,
   ⟨areaIndex (1,4,8),true,(713/5000)⟩, ⟨areaIndex (1,2,8),false,(308439/500000)⟩, ⟨areaIndex (4,7,9),false,(37107/62500)⟩,
   ⟨areaIndex (3,5,7),false,(327209/500000)⟩, ⟨areaIndex (3,4,7),false,(32759/62500)⟩, ⟨areaIndex (2,3,7),true,(13137/100000)⟩,
   ⟨areaIndex (0,5,7),true,(24069/200000)⟩, ⟨areaIndex (0,4,7),true,(77461/500000)⟩, ⟨areaIndex (3,7,9),true,(23853/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[5, 13, 64, 66, 109, 2, 105],⟨areaIndex (0,1,8),true,(67581/500000)⟩⟩, .regular ⟨.polynomial 28,[16, 67],⟨areaIndex (1,4,9),true,(697033/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[75, 18],⟨areaIndex (2,3,5),true,(695899/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 97, 87],⟨areaIndex (0,1,9),true,(3759/12500)⟩⟩,
   .regular ⟨.polynomial 31,[107, 14, 82],⟨areaIndex (0,2,4),true,(170461/500000)⟩⟩, .regular ⟨.polynomial 32,[108, 17, 78],⟨areaIndex (0,2,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 33,[104, 7, 74],⟨areaIndex (0,3,5),true,(158427/500000)⟩⟩, .regular ⟨.polynomial 34,[43, 10, 77],⟨areaIndex (1,3,4),true,(174989/500000)⟩⟩,
   .regular ⟨.polynomial 35,[96, 92, 19],⟨areaIndex (1,3,9),true,(61053/200000)⟩⟩, .regular ⟨.polynomial 36,[9, 86, 79],⟨areaIndex (2,3,4),true,(306527/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[87, 24, 74],⟨areaIndex (2,4,9),true,(161643/500000)⟩⟩, .regular ⟨.polynomial 38,[81, 27, 77],⟨areaIndex (3,4,7),true,(282049/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(282049/1000000)⟩, ⟨areaIndex (2,4,9),true,(161643/500000)⟩, ⟨areaIndex (2,3,4),true,(306527/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(61053/200000)⟩, ⟨areaIndex (1,3,4),true,(174989/500000)⟩, ⟨areaIndex (0,3,5),true,(158427/500000)⟩,
   ⟨areaIndex (0,2,8),true,(12157/40000)⟩, ⟨areaIndex (0,2,4),true,(170461/500000)⟩, ⟨areaIndex (0,1,9),true,(3759/12500)⟩,
   ⟨areaIndex (2,3,5),true,(695899/1000000)⟩, ⟨areaIndex (1,4,9),true,(697033/1000000)⟩, ⟨areaIndex (0,1,8),true,(67581/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[78, 76, 25],⟨areaIndex (4,7,9),true,(301633/1000000)⟩⟩, .regular ⟨.polynomial 2,[121, 4, 9, 102, 63],⟨areaIndex (0,1,3),true,(221339/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 89, 11, 92, 32],⟨areaIndex (2,3,7),true,(132771/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 31, 0, 83, 21],⟨areaIndex (2,3,8),true,(24201/200000)⟩⟩,
   .regular ⟨.polynomial 41,[124, 13, 9, 37, 69],⟨areaIndex (0,2,5),true,(31759/200000)⟩⟩, .regular ⟨.polynomial 8,[46, 105, 92, 9, 95, 106, 75],⟨areaIndex (4,5,7),true,(174079/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[93, 54, 91, 107, 45, 106, 76],⟨areaIndex (5,7,8),true,(139167/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 96, 87, 14, 117, 48, 36],⟨areaIndex (0,5,8),true,(28269/200000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 95, 8, 41, 108, 49, 40],⟨areaIndex (1,4,7),true,(80871/500000)⟩⟩, .regular ⟨.polynomial 44,[16, 89, 98, 14, 15, 92, 41],⟨areaIndex (0,4,8),true,(6163/62500)⟩⟩,
   .regular ⟨.polynomial 11,[131, 89, 20, 120, 18, 92, 81],⟨areaIndex (1,3,8),true,(116999/1000000)⟩⟩, .regular ⟨.polynomial 12,[112, 117, 16, 107, 131, 34, 48],⟨areaIndex (5,7,9),true,(134543/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(134543/1000000)⟩, ⟨areaIndex (1,3,8),true,(116999/1000000)⟩, ⟨areaIndex (0,4,8),true,(6163/62500)⟩,
   ⟨areaIndex (1,4,7),true,(80871/500000)⟩, ⟨areaIndex (0,5,8),true,(28269/200000)⟩, ⟨areaIndex (5,7,8),true,(139167/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(174079/1000000)⟩, ⟨areaIndex (0,2,5),true,(31759/200000)⟩, ⟨areaIndex (2,3,8),true,(24201/200000)⟩,
   ⟨areaIndex (2,3,7),true,(132771/1000000)⟩, ⟨areaIndex (0,1,3),true,(221339/1000000)⟩, ⟨areaIndex (4,7,9),true,(301633/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[122, 2, 94],⟨areaIndex (0,3,4),true,(4447/15625)⟩⟩, .regular ⟨.polynomial 46,[123, 5, 93],⟨areaIndex (0,3,5),true,(65469/200000)⟩⟩,
   .regular ⟨.polynomial 14,[119, 114, 11],⟨areaIndex (1,2,3),true,(318771/1000000)⟩⟩, .regular ⟨.polynomial 15,[120, 6, 105],⟨areaIndex (1,2,4),true,(173871/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 105, 98],⟨areaIndex (2,3,4),true,(61401/200000)⟩⟩, .regular ⟨.polynomial 18,[107, 104, 11],⟨areaIndex (2,4,5),true,(360079/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[105, 103, 11],⟨areaIndex (2,5,8),true,(325167/1000000)⟩⟩, .regular ⟨.polynomial 21,[106, 103, 7],⟨areaIndex (2,5,9),true,(320543/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,1,3),false,(11178/15625)⟩⟩, .regular ⟨.polynomial 22,[19],⟨areaIndex (0,3,4),false,(778661/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,9),false,(639921/1000000)⟩⟩, .regular ⟨.polynomial 23,[24],⟨areaIndex (2,4,5),false,(338357/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(338357/500000)⟩, ⟨areaIndex (2,4,9),false,(639921/1000000)⟩, ⟨areaIndex (0,3,4),false,(778661/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(11178/15625)⟩, ⟨areaIndex (2,5,9),true,(320543/1000000)⟩, ⟨areaIndex (2,5,8),true,(325167/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(360079/1000000)⟩, ⟨areaIndex (2,3,4),true,(61401/200000)⟩, ⟨areaIndex (1,2,4),true,(173871/500000)⟩,
   ⟨areaIndex (1,2,3),true,(318771/1000000)⟩, ⟨areaIndex (0,3,5),true,(65469/200000)⟩, ⟨areaIndex (0,3,4),true,(4447/15625)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[4],⟨areaIndex (4,5,9),false,(679457/1000000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(318771/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[35],⟨areaIndex (3,4,5),false,(304101/1000000)⟩⟩, .regular ⟨.polynomial 27,[9],⟨areaIndex (2,3,4),false,(639921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[101, 112, 134, 143, 138, 24, 107],⟨areaIndex (3,7,8),true,(97233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 111, 19, 139, 43, 129, 20],⟨areaIndex (1,7,8),true,(25951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[8, 112, 20, 140, 143, 122, 31],⟨areaIndex (2,8,9),true,(142719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 113, 21, 141, 137, 54, 30],⟨areaIndex (7,8,9),true,(30311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[102, 29, 132, 137, 153, 39, 19],⟨areaIndex (0,4,7),true,(162159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[103, 30, 133, 138, 153, 28, 19],⟨areaIndex (0,5,7),true,(6661/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[104, 31, 134, 139, 45, 40, 144],⟨areaIndex (0,7,8),true,(129331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[51, 120, 5, 140, 38, 127, 114],⟨areaIndex (3,7,9),true,(1/8)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(1/8)⟩, ⟨areaIndex (0,7,8),true,(129331/1000000)⟩, ⟨areaIndex (0,5,7),true,(6661/50000)⟩,
   ⟨areaIndex (0,4,7),true,(162159/1000000)⟩, ⟨areaIndex (7,8,9),true,(30311/250000)⟩, ⟨areaIndex (2,8,9),true,(142719/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(25951/250000)⟩, ⟨areaIndex (3,7,8),true,(97233/1000000)⟩, ⟨areaIndex (2,3,4),false,(639921/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(304101/1000000)⟩, ⟨areaIndex (1,2,5),true,(318771/1000000)⟩, ⟨areaIndex (4,5,9),false,(679457/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 30, 123, 126, 19, 45],⟨areaIndex (2,3,7),true,(137827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 31, 124, 127, 9, 10],⟨areaIndex (3,4,7),false,(505827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 32, 125, 128, 70, 121],⟨areaIndex (3,5,7),false,(161231/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[15, 33, 126, 129, 16, 14],⟨areaIndex (4,7,9),false,(57591/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[17, 116, 9, 129, 109, 107],⟨areaIndex (1,2,8),false,(12249/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[18, 117, 10, 130, 25, 51],⟨areaIndex (1,4,8),true,(151837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[102, 30, 126, 129, 164, 162, 50],⟨areaIndex (0,1,7),true,(14657/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 121, 14, 125, 29, 151, 9],⟨areaIndex (0,5,8),true,(3587/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 37, 15, 124, 53, 7],⟨areaIndex (2,3,8),true,(124793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[5, 13, 121, 123, 166, 2, 53],⟨areaIndex (0,1,8),true,(139949/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 124],⟨areaIndex (1,4,9),true,(351827/500000)⟩⟩, .regular ⟨.polynomial 29,[132, 18],⟨areaIndex (2,3,5),true,(697083/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(697083/1000000)⟩, ⟨areaIndex (1,4,9),true,(351827/500000)⟩, ⟨areaIndex (0,1,8),true,(139949/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(124793/1000000)⟩, ⟨areaIndex (0,5,8),true,(3587/25000)⟩, ⟨areaIndex (0,1,7),true,(14657/125000)⟩,
   ⟨areaIndex (1,4,8),true,(151837/1000000)⟩, ⟨areaIndex (1,2,8),false,(12249/20000)⟩, ⟨areaIndex (4,7,9),false,(57591/100000)⟩,
   ⟨areaIndex (3,5,7),false,(161231/250000)⟩, ⟨areaIndex (3,4,7),false,(505827/1000000)⟩, ⟨areaIndex (2,3,7),true,(137827/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[5, 154, 144],⟨areaIndex (0,1,9),true,(37907/125000)⟩⟩, .regular ⟨.polynomial 31,[164, 16, 139],⟨areaIndex (0,2,4),true,(348159/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[165, 15, 135],⟨areaIndex (0,2,8),true,(315331/1000000)⟩⟩, .regular ⟨.polynomial 33,[161, 7, 131],⟨areaIndex (0,3,5),true,(8237/25000)⟩⟩,
   .regular ⟨.polynomial 34,[41, 10, 134],⟨areaIndex (1,3,4),true,(90459/250000)⟩⟩, .regular ⟨.polynomial 35,[153, 149, 17],⟨areaIndex (1,3,9),true,(311/1000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 143, 136],⟨areaIndex (2,3,4),true,(310793/1000000)⟩⟩, .regular ⟨.polynomial 37,[144, 24, 131],⟨areaIndex (2,4,9),true,(328719/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[138, 27, 134],⟨areaIndex (3,4,7),true,(283233/1000000)⟩⟩, .regular ⟨.polynomial 39,[135, 133, 25],⟨areaIndex (4,7,9),true,(76811/250000)⟩⟩,
   .regular ⟨.polynomial 2,[178, 4, 9, 159, 120],⟨areaIndex (0,1,3),true,(111757/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 146, 11, 149, 35],⟨areaIndex (2,3,7),true,(138511/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(138511/1000000)⟩, ⟨areaIndex (0,1,3),true,(111757/500000)⟩, ⟨areaIndex (4,7,9),true,(76811/250000)⟩,
   ⟨areaIndex (3,4,7),true,(283233/1000000)⟩, ⟨areaIndex (2,4,9),true,(328719/1000000)⟩, ⟨areaIndex (2,3,4),true,(310793/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(311/1000)⟩, ⟨areaIndex (1,3,4),true,(90459/250000)⟩, ⟨areaIndex (0,3,5),true,(8237/25000)⟩,
   ⟨areaIndex (0,2,8),true,(315331/1000000)⟩, ⟨areaIndex (0,2,4),true,(348159/1000000)⟩, ⟨areaIndex (0,1,9),true,(37907/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[12, 31, 0, 140, 21],⟨areaIndex (2,3,8),true,(12507/100000)⟩⟩, .regular ⟨.polynomial 8,[43, 161, 148, 8, 151, 162, 131],⟨areaIndex (4,5,7),true,(44519/250000)⟩⟩,
   .regular ⟨.polynomial 9,[149, 51, 147, 163, 43, 162, 132],⟨areaIndex (5,7,8),true,(35147/250000)⟩⟩, .regular ⟨.polynomial 42,[11, 152, 143, 13, 173, 45, 35],⟨areaIndex (0,5,8),true,(37703/250000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 151, 7, 38, 164, 46, 96],⟨areaIndex (1,4,7),true,(86783/500000)⟩⟩, .regular ⟨.polynomial 44,[15, 145, 154, 13, 14, 148, 97],⟨areaIndex (0,4,8),true,(20363/200000)⟩⟩,
   .regular ⟨.polynomial 11,[187, 145, 19, 176, 17, 148, 137],⟨areaIndex (1,3,8),true,(117969/1000000)⟩⟩, .regular ⟨.polynomial 12,[168, 173, 15, 163, 187, 31, 46],⟨areaIndex (5,7,9),true,(27597/200000)⟩⟩,
   .regular ⟨.polynomial 45,[178, 2, 150],⟨areaIndex (0,3,4),true,(57563/200000)⟩⟩, .regular ⟨.polynomial 46,[179, 5, 149],⟨areaIndex (0,3,5),true,(84203/250000)⟩⟩,
   .regular ⟨.polynomial 14,[175, 170, 10],⟨areaIndex (1,2,3),true,(324511/1000000)⟩⟩, .regular ⟨.polynomial 15,[176, 6, 161],⟨areaIndex (1,2,4),true,(179783/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(179783/500000)⟩, ⟨areaIndex (1,2,3),true,(324511/1000000)⟩, ⟨areaIndex (0,3,5),true,(84203/250000)⟩,
   ⟨areaIndex (0,3,4),true,(57563/200000)⟩, ⟨areaIndex (5,7,9),true,(27597/200000)⟩, ⟨areaIndex (1,3,8),true,(117969/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(20363/200000)⟩, ⟨areaIndex (1,4,7),true,(86783/500000)⟩, ⟨areaIndex (0,5,8),true,(37703/250000)⟩,
   ⟨areaIndex (5,7,8),true,(35147/250000)⟩, ⟨areaIndex (4,5,7),true,(44519/250000)⟩, ⟨areaIndex (2,3,8),true,(12507/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 17,[11, 161, 154],⟨areaIndex (2,3,4),true,(31107/100000)⟩⟩, .regular ⟨.polynomial 18,[163, 160, 11],⟨areaIndex (2,4,5),true,(91019/250000)⟩⟩,
   .regular ⟨.polynomial 20,[161, 159, 11],⟨areaIndex (2,5,8),true,(81647/250000)⟩⟩, .regular ⟨.polynomial 21,[162, 159, 7],⟨areaIndex (2,5,9),true,(64797/200000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,1,3),false,(142437/200000)⟩⟩, .regular ⟨.polynomial 22,[18],⟨areaIndex (0,3,4),false,(388243/500000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,9),false,(158981/250000)⟩⟩, .regular ⟨.polynomial 23,[23],⟨areaIndex (2,4,5),false,(671281/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (4,5,9),false,(135203/200000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(324511/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,4),false,(158981/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[156, 167, 189, 198, 193, 22, 162],⟨areaIndex (3,7,8),true,(97847/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(97847/1000000)⟩, ⟨areaIndex (2,3,4),false,(158981/250000)⟩, ⟨areaIndex (1,2,5),true,(324511/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(135203/200000)⟩, ⟨areaIndex (2,4,5),false,(671281/1000000)⟩, ⟨areaIndex (2,4,9),false,(158981/250000)⟩,
   ⟨areaIndex (0,3,4),false,(388243/500000)⟩, ⟨areaIndex (0,1,3),false,(142437/200000)⟩, ⟨areaIndex (2,5,9),true,(64797/200000)⟩,
   ⟨areaIndex (2,5,8),true,(81647/250000)⟩, ⟨areaIndex (2,4,5),true,(91019/250000)⟩, ⟨areaIndex (2,3,4),true,(31107/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[6, 166, 18, 194, 41, 184, 19],⟨areaIndex (1,7,8),true,(52777/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[7, 167, 19, 195, 198, 177, 29],⟨areaIndex (2,8,9),true,(143509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 168, 20, 196, 192, 50, 28],⟨areaIndex (7,8,9),true,(15357/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[157, 27, 187, 192, 208, 37, 18],⟨areaIndex (0,4,7),true,(81779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[158, 28, 188, 193, 42, 37, 198],⟨areaIndex (0,7,8),true,(132163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[48, 174, 4, 194, 35, 181, 168],⟨areaIndex (3,7,9),true,(126103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[10, 28, 177, 180, 18, 8],⟨areaIndex (1,2,7),true,(23693/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 29, 178, 181, 18, 43],⟨areaIndex (2,3,7),true,(13967/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 30, 179, 182, 124, 175],⟨areaIndex (3,5,7),false,(642803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[13, 31, 180, 183, 14, 12],⟨areaIndex (4,7,9),false,(142931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[15, 170, 8, 183, 163, 161],⟨areaIndex (1,2,8),false,(611431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[16, 171, 9, 184, 23, 48],⟨areaIndex (1,4,8),true,(155489/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(155489/1000000)⟩, ⟨areaIndex (1,2,8),false,(611431/1000000)⟩, ⟨areaIndex (4,7,9),false,(142931/250000)⟩,
   ⟨areaIndex (3,5,7),false,(642803/1000000)⟩, ⟨areaIndex (2,3,7),true,(13967/100000)⟩, ⟨areaIndex (1,2,7),true,(23693/250000)⟩,
   ⟨areaIndex (3,7,9),true,(126103/1000000)⟩, ⟨areaIndex (0,7,8),true,(132163/1000000)⟩, ⟨areaIndex (0,4,7),true,(81779/500000)⟩,
   ⟨areaIndex (7,8,9),true,(15357/125000)⟩, ⟨areaIndex (2,8,9),true,(143509/1000000)⟩, ⟨areaIndex (1,7,8),true,(52777/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[156, 28, 180, 183, 218, 216, 47],⟨areaIndex (0,1,7),true,(7347/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 34, 13, 177, 49, 5],⟨areaIndex (2,3,8),true,(31579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[4, 11, 174, 176, 219, 1, 49],⟨areaIndex (0,1,8),true,(140651/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 177],⟨areaIndex (1,4,9),true,(176351/250000)⟩⟩,
   .regular ⟨.polynomial 29,[185, 16],⟨areaIndex (2,3,5),true,(697697/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 207, 197],⟨areaIndex (0,1,9),true,(4743/15625)⟩⟩,
   .regular ⟨.polynomial 31,[217, 14, 192],⟨areaIndex (0,2,4),true,(174779/500000)⟩⟩, .regular ⟨.polynomial 32,[218, 14, 188],⟨areaIndex (0,2,8),true,(318163/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 39, 194],⟨areaIndex (1,2,4),true,(180669/500000)⟩⟩, .regular ⟨.polynomial 34,[38, 9, 187],⟨areaIndex (1,3,4),true,(183229/500000)⟩⟩,
   .regular ⟨.polynomial 35,[206, 202, 16],⟨areaIndex (1,3,9),true,(312103/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 196, 189],⟨areaIndex (2,3,4),true,(78079/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(78079/250000)⟩, ⟨areaIndex (1,3,9),true,(312103/1000000)⟩, ⟨areaIndex (1,3,4),true,(183229/500000)⟩,
   ⟨areaIndex (1,2,4),true,(180669/500000)⟩, ⟨areaIndex (0,2,8),true,(318163/1000000)⟩, ⟨areaIndex (0,2,4),true,(174779/500000)⟩,
   ⟨areaIndex (0,1,9),true,(4743/15625)⟩, ⟨areaIndex (2,3,5),true,(697697/1000000)⟩, ⟨areaIndex (1,4,9),true,(176351/250000)⟩,
   ⟨areaIndex (0,1,8),true,(140651/1000000)⟩, ⟨areaIndex (2,3,8),true,(31579/250000)⟩, ⟨areaIndex (0,1,7),true,(7347/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[197, 22, 184],⟨areaIndex (2,4,9),true,(329509/1000000)⟩⟩, .regular ⟨.polynomial 38,[191, 25, 187],⟨areaIndex (3,4,7),true,(283847/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[188, 186, 23],⟨areaIndex (4,7,9),true,(38607/125000)⟩⟩, .regular ⟨.polynomial 2,[231, 4, 9, 212, 173],⟨areaIndex (0,1,3),true,(22381/100000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 199, 30, 202, 32],⟨areaIndex (1,2,7),true,(47509/500000)⟩⟩, .regular ⟨.polynomial 4,[5, 200, 12, 203, 33],⟨areaIndex (2,3,7),true,(17491/125000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 30, 0, 194, 21],⟨areaIndex (2,3,8),true,(126447/1000000)⟩⟩, .regular ⟨.polynomial 8,[41, 215, 202, 9, 205, 216, 185],⟨areaIndex (4,5,7),true,(179231/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[203, 49, 201, 217, 41, 216, 186],⟨areaIndex (5,7,8),true,(140909/1000000)⟩⟩, .regular ⟨.polynomial 42,[47, 206, 197, 14, 227, 43, 34],⟨areaIndex (0,5,8),true,(153621/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 205, 8, 36, 218, 44, 150],⟨areaIndex (1,4,7),true,(88231/500000)⟩⟩, .regular ⟨.polynomial 44,[16, 199, 208, 49, 15, 202, 151],⟨areaIndex (0,4,8),true,(103/1000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(103/1000)⟩, ⟨areaIndex (1,4,7),true,(88231/500000)⟩, ⟨areaIndex (0,5,8),true,(153621/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(140909/1000000)⟩, ⟨areaIndex (4,5,7),true,(179231/1000000)⟩, ⟨areaIndex (2,3,8),true,(126447/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(17491/125000)⟩, ⟨areaIndex (1,2,7),true,(47509/500000)⟩, ⟨areaIndex (0,1,3),true,(22381/100000)⟩,
   ⟨areaIndex (4,7,9),true,(38607/125000)⟩, ⟨areaIndex (3,4,7),true,(283847/1000000)⟩, ⟨areaIndex (2,4,9),true,(329509/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[241, 199, 20, 230, 18, 202, 191],⟨areaIndex (1,3,8),true,(23637/200000)⟩⟩, .regular ⟨.polynomial 12,[222, 227, 51, 217, 241, 31, 44],⟨areaIndex (5,7,9),true,(34927/250000)⟩⟩,
   .regular ⟨.polynomial 45,[232, 2, 204],⟨areaIndex (0,3,4),true,(289/1000)⟩⟩, .regular ⟨.polynomial 46,[233, 5, 203],⟨areaIndex (0,3,5),true,(339621/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 224, 10],⟨areaIndex (1,2,3),true,(163973/500000)⟩⟩, .regular ⟨.polynomial 15,[12, 6, 215],⟨areaIndex (1,2,4),true,(1139/3125)⟩⟩,
   .regular ⟨.polynomial 17,[11, 215, 208],⟨areaIndex (2,3,4),true,(312447/1000000)⟩⟩, .regular ⟨.polynomial 18,[217, 214, 11],⟨areaIndex (2,4,5),true,(365231/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[215, 213, 11],⟨areaIndex (2,5,8),true,(326909/1000000)⟩⟩, .regular ⟨.polynomial 21,[216, 213, 7],⟨areaIndex (2,5,9),true,(81427/250000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,1,3),false,(711/1000)⟩⟩, .regular ⟨.polynomial 22,[19],⟨areaIndex (0,3,4),false,(77619/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(77619/100000)⟩, ⟨areaIndex (0,1,3),false,(711/1000)⟩, ⟨areaIndex (2,5,9),true,(81427/250000)⟩,
   ⟨areaIndex (2,5,8),true,(326909/1000000)⟩, ⟨areaIndex (2,4,5),true,(365231/1000000)⟩, ⟨areaIndex (2,3,4),true,(312447/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(1139/3125)⟩, ⟨areaIndex (1,2,3),true,(163973/500000)⟩, ⟨areaIndex (0,3,5),true,(339621/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(289/1000)⟩, ⟨areaIndex (5,7,9),true,(34927/250000)⟩, ⟨areaIndex (1,3,8),true,(23637/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,9),false,(634769/1000000)⟩⟩, .regular ⟨.polynomial 23,[24],⟨areaIndex (2,4,5),false,(670491/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (4,5,9),false,(168573/250000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(163973/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,4),false,(634769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[210, 221, 243, 252, 247, 22, 216],⟨areaIndex (3,7,8),true,(19611/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[6, 220, 18, 248, 41, 238, 19],⟨areaIndex (1,7,8),true,(105941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[7, 221, 19, 249, 252, 231, 30],⟨areaIndex (2,8,9),true,(143623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 222, 20, 250, 246, 50, 29],⟨areaIndex (7,8,9),true,(24651/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[211, 27, 241, 28, 262, 38, 18],⟨areaIndex (0,4,7),true,(82217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[212, 28, 242, 29, 43, 38, 252],⟨areaIndex (0,7,8),true,(6639/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[48, 228, 4, 30, 36, 235, 222],⟨areaIndex (3,7,9),true,(63163/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(63163/500000)⟩, ⟨areaIndex (0,7,8),true,(6639/50000)⟩, ⟨areaIndex (0,4,7),true,(82217/500000)⟩,
   ⟨areaIndex (7,8,9),true,(24651/200000)⟩, ⟨areaIndex (2,8,9),true,(143623/1000000)⟩, ⟨areaIndex (1,7,8),true,(105941/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(19611/200000)⟩, ⟨areaIndex (2,3,4),false,(634769/1000000)⟩, ⟨areaIndex (1,2,5),true,(163973/500000)⟩,
   ⟨areaIndex (4,5,9),false,(168573/250000)⟩, ⟨areaIndex (2,4,5),false,(670491/1000000)⟩, ⟨areaIndex (2,4,9),false,(634769/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[10, 28, 231, 234, 18, 8],⟨areaIndex (1,2,7),true,(48021/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 29, 232, 235, 18, 44],⟨areaIndex (2,3,7),true,(140111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 30, 233, 236, 178, 229],⟨areaIndex (3,5,7),false,(642491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[13, 31, 234, 237, 14, 12],⟨areaIndex (4,7,9),false,(2851/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[15, 224, 8, 237, 217, 215],⟨areaIndex (1,2,8),false,(305567/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[16, 225, 9, 238, 23, 49],⟨areaIndex (1,4,8),true,(39187/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[210, 28, 234, 237, 272, 270, 48],⟨areaIndex (0,1,7),true,(117587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 34, 13, 231, 50, 5],⟨areaIndex (2,3,8),true,(126761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[4, 11, 228, 230, 273, 1, 50],⟨areaIndex (0,1,8),true,(28159/200000)⟩⟩, .regular ⟨.polynomial 28,[14, 231],⟨areaIndex (1,4,9),true,(705791/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[239, 16],⟨areaIndex (2,3,5),true,(139581/200000)⟩⟩, .regular ⟨.polynomial 30,[4, 261, 251],⟨areaIndex (0,1,9),true,(303587/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(303587/1000000)⟩, ⟨areaIndex (2,3,5),true,(139581/200000)⟩, ⟨areaIndex (1,4,9),true,(705791/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(28159/200000)⟩, ⟨areaIndex (2,3,8),true,(126761/1000000)⟩, ⟨areaIndex (0,1,7),true,(117587/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(39187/250000)⟩, ⟨areaIndex (1,2,8),false,(305567/500000)⟩, ⟨areaIndex (4,7,9),false,(2851/5000)⟩,
   ⟨areaIndex (3,5,7),false,(642491/1000000)⟩, ⟨areaIndex (2,3,7),true,(140111/1000000)⟩, ⟨areaIndex (1,2,7),true,(48021/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[271, 14, 246],⟨areaIndex (0,2,4),true,(175217/500000)⟩⟩, .regular ⟨.polynomial 32,[272, 14, 242],⟨areaIndex (0,2,8),true,(15939/50000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 39, 248],⟨areaIndex (1,2,4),true,(5711/15625)⟩⟩, .regular ⟨.polynomial 34,[38, 9, 241],⟨areaIndex (1,3,4),true,(367933/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[260, 256, 16],⟨areaIndex (1,3,9),true,(156163/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 250, 243],⟨areaIndex (2,3,4),true,(312761/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[251, 22, 238],⟨areaIndex (2,4,9),true,(329623/1000000)⟩⟩, .regular ⟨.polynomial 38,[245, 25, 241],⟨areaIndex (3,4,7),true,(56811/200000)⟩⟩,
   .regular ⟨.polynomial 39,[242, 240, 23],⟨areaIndex (4,7,9),true,(61851/200000)⟩⟩, .regular ⟨.polynomial 2,[285, 4, 9, 266, 227],⟨areaIndex (0,1,3),true,(111927/500000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 253, 30, 256, 32],⟨areaIndex (1,2,7),true,(12023/125000)⟩⟩, .regular ⟨.polynomial 4,[5, 254, 12, 257, 33],⟨areaIndex (2,3,7),true,(140183/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(140183/1000000)⟩, ⟨areaIndex (1,2,7),true,(12023/125000)⟩, ⟨areaIndex (0,1,3),true,(111927/500000)⟩,
   ⟨areaIndex (4,7,9),true,(61851/200000)⟩, ⟨areaIndex (3,4,7),true,(56811/200000)⟩, ⟨areaIndex (2,4,9),true,(329623/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(312761/1000000)⟩, ⟨areaIndex (1,3,9),true,(156163/500000)⟩, ⟨areaIndex (1,3,4),true,(367933/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(5711/15625)⟩, ⟨areaIndex (0,2,8),true,(15939/50000)⟩, ⟨areaIndex (0,2,4),true,(175217/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 40,[13, 30, 0, 248, 21],⟨areaIndex (2,3,8),true,(126803/1000000)⟩⟩, .regular ⟨.polynomial 8,[41, 269, 256, 9, 259, 270, 239],⟨areaIndex (4,5,7),true,(2806/15625)⟩⟩,
   .regular ⟨.polynomial 9,[257, 49, 255, 271, 41, 270, 240],⟨areaIndex (5,7,8),true,(140981/1000000)⟩⟩, .regular ⟨.polynomial 42,[47, 260, 251, 14, 281, 43, 34],⟨areaIndex (0,5,8),true,(154609/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 259, 8, 36, 272, 44, 204],⟨areaIndex (1,4,7),true,(177881/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 253, 262, 49, 15, 256, 205],⟨areaIndex (0,4,8),true,(103441/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[295, 253, 20, 284, 18, 256, 245],⟨areaIndex (1,3,8),true,(11823/100000)⟩⟩, .regular ⟨.polynomial 12,[276, 281, 51, 271, 295, 31, 44],⟨areaIndex (5,7,9),true,(140337/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[286, 2, 258],⟨areaIndex (0,3,4),true,(289441/1000000)⟩⟩, .regular ⟨.polynomial 46,[287, 5, 257],⟨areaIndex (0,3,5),true,(340609/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 278, 10],⟨areaIndex (1,2,3),true,(329367/1000000)⟩⟩, .regular ⟨.polynomial 15,[12, 6, 269],⟨areaIndex (1,2,4),true,(73413/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(73413/200000)⟩, ⟨areaIndex (1,2,3),true,(329367/1000000)⟩, ⟨areaIndex (0,3,5),true,(340609/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(289441/1000000)⟩, ⟨areaIndex (5,7,9),true,(140337/1000000)⟩, ⟨areaIndex (1,3,8),true,(11823/100000)⟩,
   ⟨areaIndex (0,4,8),true,(103441/1000000)⟩, ⟨areaIndex (1,4,7),true,(177881/1000000)⟩, ⟨areaIndex (0,5,8),true,(154609/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(140981/1000000)⟩, ⟨areaIndex (4,5,7),true,(2806/15625)⟩, ⟨areaIndex (2,3,8),true,(126803/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 17,[11, 269, 262],⟨areaIndex (2,3,4),true,(312803/1000000)⟩⟩, .regular ⟨.polynomial 18,[271, 268, 11],⟨areaIndex (2,4,5),true,(22849/62500)⟩⟩,
   .regular ⟨.polynomial 20,[269, 267, 11],⟨areaIndex (2,5,8),true,(326981/1000000)⟩⟩, .regular ⟨.polynomial 21,[270, 267, 7],⟨areaIndex (2,5,9),true,(326337/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,1,3),false,(710559/1000000)⟩⟩, .regular ⟨.polynomial 22,[19],⟨areaIndex (0,3,4),false,(388073/500000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,9),false,(39651/62500)⟩⟩, .regular ⟨.polynomial 23,[24],⟨areaIndex (2,4,5),false,(670377/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (4,5,9),false,(673663/1000000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(329367/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,4),false,(39651/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[264, 275, 297, 306, 301, 22, 270],⟨areaIndex (3,7,8),true,(98109/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(98109/1000000)⟩, ⟨areaIndex (2,3,4),false,(39651/62500)⟩, ⟨areaIndex (1,2,5),true,(329367/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(673663/1000000)⟩, ⟨areaIndex (2,4,5),false,(670377/1000000)⟩, ⟨areaIndex (2,4,9),false,(39651/62500)⟩,
   ⟨areaIndex (0,3,4),false,(388073/500000)⟩, ⟨areaIndex (0,1,3),false,(710559/1000000)⟩, ⟨areaIndex (2,5,9),true,(326337/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(326981/1000000)⟩, ⟨areaIndex (2,4,5),true,(22849/62500)⟩, ⟨areaIndex (2,3,4),true,(312803/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[6, 274, 18, 302, 41, 292, 19],⟨areaIndex (1,7,8),true,(26529/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[7, 275, 19, 303, 306, 285, 30],⟨areaIndex (2,8,9),true,(143639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 276, 20, 304, 300, 50, 29],⟨areaIndex (7,8,9),true,(123353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[265, 27, 295, 28, 316, 38, 18],⟨areaIndex (0,4,7),true,(82459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[266, 28, 296, 29, 43, 38, 306],⟨areaIndex (0,7,8),true,(13291/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[48, 282, 4, 30, 36, 289, 276],⟨areaIndex (3,7,9),true,(15797/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[10, 28, 285, 288, 18, 8],⟨areaIndex (1,2,7),true,(48307/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 29, 286, 289, 18, 44],⟨areaIndex (2,3,7),true,(140213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 30, 287, 290, 232, 283],⟨areaIndex (3,5,7),false,(321223/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[13, 31, 288, 291, 14, 12],⟨areaIndex (4,7,9),false,(284847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[15, 278, 8, 291, 271, 269],⟨areaIndex (1,2,8),false,(152761/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[16, 279, 9, 292, 23, 49],⟨areaIndex (1,4,8),true,(157271/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(157271/1000000)⟩, ⟨areaIndex (1,2,8),false,(152761/250000)⟩, ⟨areaIndex (4,7,9),false,(284847/500000)⟩,
   ⟨areaIndex (3,5,7),false,(321223/500000)⟩, ⟨areaIndex (2,3,7),true,(140213/1000000)⟩, ⟨areaIndex (1,2,7),true,(48307/500000)⟩,
   ⟨areaIndex (3,7,9),true,(15797/125000)⟩, ⟨areaIndex (0,7,8),true,(13291/100000)⟩, ⟨areaIndex (0,4,7),true,(82459/500000)⟩,
   ⟨areaIndex (7,8,9),true,(123353/1000000)⟩, ⟨areaIndex (2,8,9),true,(143639/1000000)⟩, ⟨areaIndex (1,7,8),true,(26529/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[264, 28, 288, 291, 326, 324, 48],⟨areaIndex (0,1,7),true,(117591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 34, 13, 285, 50, 5],⟨areaIndex (2,3,8),true,(203/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[4, 11, 282, 284, 327, 1, 50],⟨areaIndex (0,1,8),true,(140831/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 285],⟨areaIndex (1,4,9),true,(352983/500000)⟩⟩,
   .regular ⟨.polynomial 29,[293, 16],⟨areaIndex (2,3,5),true,(697959/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 315, 305],⟨areaIndex (0,1,9),true,(303591/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[325, 14, 300],⟨areaIndex (0,2,4),true,(175459/500000)⟩⟩, .regular ⟨.polynomial 32,[326, 14, 296],⟨areaIndex (0,2,8),true,(31891/100000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 39, 302],⟨areaIndex (1,2,4),true,(73499/200000)⟩⟩, .regular ⟨.polynomial 34,[38, 9, 295],⟨areaIndex (1,3,4),true,(368501/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[314, 310, 16],⟨areaIndex (1,3,9),true,(39047/125000)⟩⟩, .regular ⟨.polynomial 36,[9, 304, 297],⟨areaIndex (2,3,4),true,(2503/8000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(2503/8000)⟩, ⟨areaIndex (1,3,9),true,(39047/125000)⟩, ⟨areaIndex (1,3,4),true,(368501/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(73499/200000)⟩, ⟨areaIndex (0,2,8),true,(31891/100000)⟩, ⟨areaIndex (0,2,4),true,(175459/500000)⟩,
   ⟨areaIndex (0,1,9),true,(303591/1000000)⟩, ⟨areaIndex (2,3,5),true,(697959/1000000)⟩, ⟨areaIndex (1,4,9),true,(352983/500000)⟩,
   ⟨areaIndex (0,1,8),true,(140831/1000000)⟩, ⟨areaIndex (2,3,8),true,(203/1600)⟩, ⟨areaIndex (0,1,7),true,(117591/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[305, 22, 292],⟨areaIndex (2,4,9),true,(329639/1000000)⟩⟩, .regular ⟨.polynomial 38,[299, 25, 295],⟨areaIndex (3,4,7),true,(284109/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[296, 294, 23],⟨areaIndex (4,7,9),true,(309353/1000000)⟩⟩, .regular ⟨.polynomial 2,[339, 4, 9, 320, 281],⟨areaIndex (0,1,3),true,(111931/500000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 307, 30, 310, 32],⟨areaIndex (1,2,7),true,(48337/500000)⟩⟩, .regular ⟨.polynomial 4,[5, 308, 12, 311, 33],⟨areaIndex (2,3,7),true,(14023/100000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 30, 0, 302, 21],⟨areaIndex (2,3,8),true,(63443/500000)⟩⟩, .regular ⟨.polynomial 8,[41, 323, 310, 9, 313, 324, 293],⟨areaIndex (4,5,7),true,(179707/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[311, 49, 309, 325, 41, 324, 294],⟨areaIndex (5,7,8),true,(35249/250000)⟩⟩, .regular ⟨.polynomial 42,[47, 314, 305, 14, 335, 43, 34],⟨areaIndex (0,5,8),true,(154963/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 313, 8, 36, 326, 44, 258],⟨areaIndex (1,4,7),true,(178441/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 307, 316, 49, 15, 310, 259],⟨areaIndex (0,4,8),true,(20721/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(20721/200000)⟩, ⟨areaIndex (1,4,7),true,(178441/1000000)⟩, ⟨areaIndex (0,5,8),true,(154963/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(35249/250000)⟩, ⟨areaIndex (4,5,7),true,(179707/1000000)⟩, ⟨areaIndex (2,3,8),true,(63443/500000)⟩,
   ⟨areaIndex (2,3,7),true,(14023/100000)⟩, ⟨areaIndex (1,2,7),true,(48337/500000)⟩, ⟨areaIndex (0,1,3),true,(111931/500000)⟩,
   ⟨areaIndex (4,7,9),true,(309353/1000000)⟩, ⟨areaIndex (3,4,7),true,(284109/1000000)⟩, ⟨areaIndex (2,4,9),true,(329639/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 11,[349, 307, 20, 338, 18, 310, 299],⟨areaIndex (1,3,8),true,(118249/1000000)⟩⟩, .regular ⟨.polynomial 12,[330, 335, 51, 325, 349, 31, 44],⟨areaIndex (5,7,9),true,(1757/12500)⟩⟩,
   .regular ⟨.polynomial 45,[340, 2, 312],⟨areaIndex (0,3,4),true,(57921/200000)⟩⟩, .regular ⟨.polynomial 46,[341, 5, 311],⟨areaIndex (0,3,5),true,(340963/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 332, 10],⟨areaIndex (1,2,3),true,(20619/62500)⟩⟩, .regular ⟨.polynomial 15,[12, 6, 323],⟨areaIndex (1,2,4),true,(73623/200000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 323, 316],⟨areaIndex (2,3,4),true,(156443/500000)⟩⟩, .regular ⟨.polynomial 18,[325, 322, 11],⟨areaIndex (2,4,5),true,(365707/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[323, 321, 11],⟨areaIndex (2,5,8),true,(81749/250000)⟩⟩, .regular ⟨.polynomial 21,[324, 321, 7],⟨areaIndex (2,5,9),true,(2041/6250)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,1,3),false,(142079/200000)⟩⟩, .regular ⟨.polynomial 22,[19],⟨areaIndex (0,3,4),false,(388069/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(388069/500000)⟩, ⟨areaIndex (0,1,3),false,(142079/200000)⟩, ⟨areaIndex (2,5,9),true,(2041/6250)⟩,
   ⟨areaIndex (2,5,8),true,(81749/250000)⟩, ⟨areaIndex (2,4,5),true,(365707/1000000)⟩, ⟨areaIndex (2,3,4),true,(156443/500000)⟩,
   ⟨areaIndex (1,2,4),true,(73623/200000)⟩, ⟨areaIndex (1,2,3),true,(20619/62500)⟩, ⟨areaIndex (0,3,5),true,(340963/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(57921/200000)⟩, ⟨areaIndex (5,7,9),true,(1757/12500)⟩, ⟨areaIndex (1,3,8),true,(118249/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,9),false,(634293/1000000)⟩⟩, .regular ⟨.polynomial 23,[24],⟨areaIndex (2,4,5),false,(670361/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (4,5,9),false,(4209/6250)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(20619/62500)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,4),false,(634293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[318, 329, 351, 360, 355, 22, 324],⟨areaIndex (3,7,8),true,(98121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[6, 328, 18, 356, 41, 346, 19],⟨areaIndex (1,7,8),true,(13273/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[7, 329, 19, 357, 360, 339, 30],⟨areaIndex (2,8,9),true,(71821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 330, 20, 358, 354, 50, 29],⟨areaIndex (7,8,9),true,(123379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[319, 27, 349, 28, 370, 38, 18],⟨areaIndex (0,4,7),true,(82567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[320, 28, 350, 29, 43, 38, 360],⟨areaIndex (0,7,8),true,(132937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[48, 336, 4, 30, 36, 343, 330],⟨areaIndex (3,7,9),true,(31597/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(31597/250000)⟩, ⟨areaIndex (0,7,8),true,(132937/1000000)⟩, ⟨areaIndex (0,4,7),true,(82567/500000)⟩,
   ⟨areaIndex (7,8,9),true,(123379/1000000)⟩, ⟨areaIndex (2,8,9),true,(71821/500000)⟩, ⟨areaIndex (1,7,8),true,(13273/125000)⟩,
   ⟨areaIndex (3,7,8),true,(98121/1000000)⟩, ⟨areaIndex (2,3,4),false,(634293/1000000)⟩, ⟨areaIndex (1,2,5),true,(20619/62500)⟩,
   ⟨areaIndex (4,5,9),false,(4209/6250)⟩, ⟨areaIndex (2,4,5),false,(670361/1000000)⟩, ⟨areaIndex (2,4,9),false,(634293/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[10, 28, 339, 342, 18, 8],⟨areaIndex (1,2,7),true,(96837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 29, 340, 343, 18, 44],⟨areaIndex (2,3,7),true,(28047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 30, 341, 344, 286, 337],⟨areaIndex (3,5,7),false,(16061/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[13, 31, 342, 345, 14, 12],⟨areaIndex (4,7,9),false,(569519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[15, 332, 8, 345, 325, 323],⟨areaIndex (1,2,8),false,(152753/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[16, 333, 9, 346, 23, 49],⟨areaIndex (1,4,8),true,(157481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[318, 28, 342, 345, 380, 378, 48],⟨areaIndex (0,1,7),true,(14699/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 34, 13, 339, 50, 5],⟨areaIndex (2,3,8),true,(126901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[4, 11, 336, 338, 381, 1, 50],⟨areaIndex (0,1,8),true,(70421/500000)⟩⟩, .regular ⟨.polynomial 28,[14, 339],⟨areaIndex (1,4,9),true,(353017/500000)⟩⟩,
   .regular ⟨.polynomial 29,[347, 16],⟨areaIndex (2,3,5),true,(697971/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 369, 359],⟨areaIndex (0,1,9),true,(37949/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(37949/125000)⟩, ⟨areaIndex (2,3,5),true,(697971/1000000)⟩, ⟨areaIndex (1,4,9),true,(353017/500000)⟩,
   ⟨areaIndex (0,1,8),true,(70421/500000)⟩, ⟨areaIndex (2,3,8),true,(126901/1000000)⟩, ⟨areaIndex (0,1,7),true,(14699/125000)⟩,
   ⟨areaIndex (1,4,8),true,(157481/1000000)⟩, ⟨areaIndex (1,2,8),false,(152753/250000)⟩, ⟨areaIndex (4,7,9),false,(569519/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(16061/25000)⟩, ⟨areaIndex (2,3,7),true,(28047/200000)⟩, ⟨areaIndex (1,2,7),true,(96837/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 31,[379, 14, 354],⟨areaIndex (0,2,4),true,(175567/500000)⟩⟩, .regular ⟨.polynomial 32,[380, 14, 350],⟨areaIndex (0,2,8),true,(318937/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 39, 356],⟨areaIndex (1,2,4),true,(184139/500000)⟩⟩, .regular ⟨.polynomial 34,[38, 9, 349],⟨areaIndex (1,3,4),true,(36873/100000)⟩⟩,
   .regular ⟨.polynomial 35,[368, 364, 16],⟨areaIndex (1,3,9),true,(78097/250000)⟩⟩, .regular ⟨.polynomial 36,[9, 358, 351],⟨areaIndex (2,3,4),true,(312901/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[359, 22, 346],⟨areaIndex (2,4,9),true,(164821/500000)⟩⟩, .regular ⟨.polynomial 38,[353, 25, 349],⟨areaIndex (3,4,7),true,(284121/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[350, 348, 23],⟨areaIndex (4,7,9),true,(309379/1000000)⟩⟩, .regular ⟨.polynomial 2,[393, 4, 9, 374, 335],⟨areaIndex (0,1,3),true,(223863/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 361, 30, 364, 32],⟨areaIndex (1,2,7),true,(96859/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 362, 12, 365, 33],⟨areaIndex (2,3,7),true,(140239/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(140239/1000000)⟩, ⟨areaIndex (1,2,7),true,(96859/1000000)⟩, ⟨areaIndex (0,1,3),true,(223863/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(309379/1000000)⟩, ⟨areaIndex (3,4,7),true,(284121/1000000)⟩, ⟨areaIndex (2,4,9),true,(164821/500000)⟩,
   ⟨areaIndex (2,3,4),true,(312901/1000000)⟩, ⟨areaIndex (1,3,9),true,(78097/250000)⟩, ⟨areaIndex (1,3,4),true,(36873/100000)⟩,
   ⟨areaIndex (1,2,4),true,(184139/500000)⟩, ⟨areaIndex (0,2,8),true,(318937/1000000)⟩, ⟨areaIndex (0,2,4),true,(175567/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[13, 30, 0, 356, 21],⟨areaIndex (2,3,8),true,(126903/1000000)⟩⟩, .regular ⟨.polynomial 8,[41, 377, 364, 9, 367, 378, 347],⟨areaIndex (4,5,7),true,(89877/500000)⟩⟩,
   .regular ⟨.polynomial 9,[365, 49, 363, 379, 41, 378, 348],⟨areaIndex (5,7,8),true,(141001/1000000)⟩⟩, .regular ⟨.polynomial 42,[47, 368, 359, 14, 389, 43, 34],⟨areaIndex (0,5,8),true,(31019/200000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 367, 8, 36, 380, 44, 312],⟨areaIndex (1,4,7),true,(178649/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 361, 370, 49, 15, 364, 313],⟨areaIndex (0,4,8),true,(103667/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[403, 361, 20, 392, 18, 364, 353],⟨areaIndex (1,3,8),true,(7391/62500)⟩⟩, .regular ⟨.polynomial 12,[384, 389, 51, 379, 403, 31, 44],⟨areaIndex (5,7,9),true,(140641/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[394, 2, 366],⟨areaIndex (0,3,4),true,(289667/1000000)⟩⟩, .regular ⟨.polynomial 46,[395, 5, 365],⟨areaIndex (0,3,5),true,(68219/200000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 386, 10],⟨areaIndex (1,2,3),true,(165049/500000)⟩⟩, .regular ⟨.polynomial 15,[12, 6, 377],⟨areaIndex (1,2,4),true,(92127/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(92127/250000)⟩, ⟨areaIndex (1,2,3),true,(165049/500000)⟩, ⟨areaIndex (0,3,5),true,(68219/200000)⟩,
   ⟨areaIndex (0,3,4),true,(289667/1000000)⟩, ⟨areaIndex (5,7,9),true,(140641/1000000)⟩, ⟨areaIndex (1,3,8),true,(7391/62500)⟩,
   ⟨areaIndex (0,4,8),true,(103667/1000000)⟩, ⟨areaIndex (1,4,7),true,(178649/1000000)⟩, ⟨areaIndex (0,5,8),true,(31019/200000)⟩,
   ⟨areaIndex (5,7,8),true,(141001/1000000)⟩, ⟨areaIndex (4,5,7),true,(89877/500000)⟩, ⟨areaIndex (2,3,8),true,(126903/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 17,[11, 377, 370],⟨areaIndex (2,3,4),true,(312903/1000000)⟩⟩, .regular ⟨.polynomial 18,[379, 376, 11],⟨areaIndex (2,4,5),true,(182877/500000)⟩⟩,
   .regular ⟨.polynomial 20,[377, 375, 11],⟨areaIndex (2,5,8),true,(327001/1000000)⟩⟩, .regular ⟨.polynomial 21,[378, 375, 7],⟨areaIndex (2,5,9),true,(326641/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[18],⟨areaIndex (0,3,4),false,(776137/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,9),false,(317123/500000)⟩⟩,
   .regular ⟨.polynomial 23,[23],⟨areaIndex (2,4,5),false,(335179/500000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (4,5,9),false,(673359/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (1,2,5),true,(165049/500000)⟩⟩, .regular ⟨.polynomial 27,[7],⟨areaIndex (2,3,4),false,(317123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[371, 382, 404, 413, 408, 21, 377],⟨areaIndex (3,7,8),true,(24531/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[6, 381, 17, 409, 40, 399, 18],⟨areaIndex (1,7,8),true,(106209/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(106209/1000000)⟩, ⟨areaIndex (3,7,8),true,(24531/250000)⟩, ⟨areaIndex (2,3,4),false,(317123/500000)⟩,
   ⟨areaIndex (1,2,5),true,(165049/500000)⟩, ⟨areaIndex (4,5,9),false,(673359/1000000)⟩, ⟨areaIndex (2,4,5),false,(335179/500000)⟩,
   ⟨areaIndex (2,4,9),false,(317123/500000)⟩, ⟨areaIndex (0,3,4),false,(776137/1000000)⟩, ⟨areaIndex (2,5,9),true,(326641/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(327001/1000000)⟩, ⟨areaIndex (2,4,5),true,(182877/500000)⟩, ⟨areaIndex (2,3,4),true,(312903/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[7, 382, 18, 410, 406, 48, 27],⟨areaIndex (7,8,9),true,(123387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[371, 25, 401, 26, 422, 36, 16],⟨areaIndex (0,4,7),true,(165221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[372, 26, 402, 27, 41, 36, 412],⟨areaIndex (0,7,8),true,(8309/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[46, 388, 3, 28, 34, 395, 382],⟨areaIndex (3,7,9),true,(15799/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 26, 391, 394, 16, 7],⟨areaIndex (1,2,7),true,(48459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 27, 392, 395, 16, 42],⟨areaIndex (2,3,7),true,(1753/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 28, 393, 396, 338, 389],⟨areaIndex (3,5,7),false,(642439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[12, 29, 394, 397, 13, 11],⟨areaIndex (4,7,9),false,(113891/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[14, 384, 60, 397, 377, 375],⟨areaIndex (1,2,8),false,(611/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[15, 385, 61, 398, 21, 47],⟨areaIndex (1,4,8),true,(3939/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 31, 11, 390, 47, 4],⟨areaIndex (2,3,8),true,(126907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[3, 10, 387, 389, 432, 52, 47],⟨areaIndex (0,1,8),true,(70423/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(70423/500000)⟩, ⟨areaIndex (2,3,8),true,(126907/1000000)⟩, ⟨areaIndex (1,4,8),true,(3939/25000)⟩,
   ⟨areaIndex (1,2,8),false,(611/1000)⟩, ⟨areaIndex (4,7,9),false,(113891/200000)⟩, ⟨areaIndex (3,5,7),false,(642439/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(1753/12500)⟩, ⟨areaIndex (1,2,7),true,(48459/500000)⟩, ⟨areaIndex (3,7,9),true,(15799/125000)⟩,
   ⟨areaIndex (0,7,8),true,(8309/62500)⟩, ⟨areaIndex (0,4,7),true,(165221/1000000)⟩, ⟨areaIndex (7,8,9),true,(123387/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 28,[12, 390],⟨areaIndex (1,4,9),true,(706059/1000000)⟩⟩, .regular ⟨.polynomial 29,[398, 14],⟨areaIndex (2,3,5),true,(348987/500000)⟩⟩,
   .regular ⟨.polynomial 31,[429, 12, 404],⟨areaIndex (0,2,4),true,(351221/1000000)⟩⟩, .regular ⟨.polynomial 32,[430, 12, 400],⟨areaIndex (0,2,8),true,(9967/31250)⟩⟩,
   .regular ⟨.polynomial 47,[11, 35, 406],⟨areaIndex (1,2,4),true,(368567/1000000)⟩⟩, .regular ⟨.polynomial 34,[34, 7, 399],⟨areaIndex (1,3,4),true,(23051/62500)⟩⟩,
   .regular ⟨.polynomial 35,[418, 414, 14],⟨areaIndex (1,3,9),true,(39049/125000)⟩⟩, .regular ⟨.polynomial 36,[8, 408, 401],⟨areaIndex (2,3,4),true,(312907/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[402, 21, 398],⟨areaIndex (3,4,7),true,(71031/250000)⟩⟩, .regular ⟨.polynomial 2,[441, 2, 57, 422, 383],⟨areaIndex (0,1,3),true,(27983/125000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 409, 25, 412, 27],⟨areaIndex (1,2,7),true,(96927/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 410, 9, 413, 28],⟨areaIndex (2,3,7),true,(140241/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(140241/1000000)⟩, ⟨areaIndex (1,2,7),true,(96927/1000000)⟩, ⟨areaIndex (0,1,3),true,(27983/125000)⟩,
   ⟨areaIndex (3,4,7),true,(71031/250000)⟩, ⟨areaIndex (2,3,4),true,(312907/1000000)⟩, ⟨areaIndex (1,3,9),true,(39049/125000)⟩,
   ⟨areaIndex (1,3,4),true,(23051/62500)⟩, ⟨areaIndex (1,2,4),true,(368567/1000000)⟩, ⟨areaIndex (0,2,8),true,(9967/31250)⟩,
   ⟨areaIndex (0,2,4),true,(351221/1000000)⟩, ⟨areaIndex (2,3,5),true,(348987/500000)⟩, ⟨areaIndex (1,4,9),true,(706059/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 8,[34, 424, 411, 6, 414, 425, 394],⟨areaIndex (4,5,7),true,(44943/250000)⟩⟩, .regular ⟨.polynomial 9,[412, 42, 410, 426, 34, 425, 395],⟨areaIndex (5,7,8),true,(70501/500000)⟩⟩,
   .regular ⟨.polynomial 42,[40, 415, 406, 11, 436, 36, 28],⟨areaIndex (0,5,8),true,(31029/200000)⟩⟩, .regular ⟨.polynomial 43,[9, 414, 6, 30, 427, 37, 359],⟨areaIndex (1,4,7),true,(7149/40000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 408, 417, 42, 12, 411, 360],⟨areaIndex (0,4,8),true,(10369/100000)⟩⟩, .regular ⟨.polynomial 11,[450, 408, 16, 439, 65, 411, 400],⟨areaIndex (1,3,8),true,(118259/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[440, 1, 412],⟨areaIndex (0,3,4),true,(28969/100000)⟩⟩, .regular ⟨.polynomial 46,[441, 4, 411],⟨areaIndex (0,3,5),true,(68229/200000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 432, 8],⟨areaIndex (1,2,3),true,(41271/125000)⟩⟩, .regular ⟨.polynomial 15,[10, 5, 423],⟨areaIndex (1,2,4),true,(92163/250000)⟩⟩,
   .regular ⟨.polynomial 18,[424, 421, 9],⟨areaIndex (2,4,5),true,(91443/250000)⟩⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (0,3,4),false,(97017/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(97017/125000)⟩, ⟨areaIndex (2,4,5),true,(91443/250000)⟩, ⟨areaIndex (1,2,4),true,(92163/250000)⟩,
   ⟨areaIndex (1,2,3),true,(41271/125000)⟩, ⟨areaIndex (0,3,5),true,(68229/200000)⟩, ⟨areaIndex (0,3,4),true,(28969/100000)⟩,
   ⟨areaIndex (1,3,8),true,(118259/1000000)⟩, ⟨areaIndex (0,4,8),true,(10369/100000)⟩, ⟨areaIndex (1,4,7),true,(7149/40000)⟩,
   ⟨areaIndex (0,5,8),true,(31029/200000)⟩, ⟨areaIndex (5,7,8),true,(70501/500000)⟩, ⟨areaIndex (4,5,7),true,(44943/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 23,[1],⟨areaIndex (2,4,9),false,(158557/250000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (1,2,5),true,(41271/125000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,4),false,(158557/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[412, 423, 445, 454, 449, 28, 418],⟨areaIndex (3,7,8),true,(157/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[4, 422, 11, 450, 81, 440, 12],⟨areaIndex (1,7,8),true,(53109/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[411, 17, 441, 18, 462, 26, 10],⟨areaIndex (0,4,7),true,(165253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[412, 18, 442, 19, 30, 26, 452],⟨areaIndex (0,7,8),true,(66473/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[34, 428, 2, 20, 24, 435, 422],⟨areaIndex (3,7,9),true,(126393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[49, 19, 431, 434, 10, 6],⟨areaIndex (1,2,7),true,(24237/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[8, 421, 97, 434, 11, 32],⟨areaIndex (1,4,8),true,(15759/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[39, 20, 6, 426, 32, 22],⟨areaIndex (2,3,8),true,(31727/250000)⟩⟩, .regular ⟨.polynomial 28,[6, 425],⟨areaIndex (1,4,9),true,(176517/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(176517/250000)⟩, ⟨areaIndex (2,3,8),true,(31727/250000)⟩, ⟨areaIndex (1,4,8),true,(15759/100000)⟩,
   ⟨areaIndex (1,2,7),true,(24237/250000)⟩, ⟨areaIndex (3,7,9),true,(126393/1000000)⟩, ⟨areaIndex (0,7,8),true,(66473/500000)⟩,
   ⟨areaIndex (0,4,7),true,(165253/1000000)⟩, ⟨areaIndex (1,7,8),true,(53109/500000)⟩, ⟨areaIndex (3,7,8),true,(157/1600)⟩,
   ⟨areaIndex (2,3,4),false,(158557/250000)⟩, ⟨areaIndex (1,2,5),true,(41271/125000)⟩, ⟨areaIndex (2,4,9),false,(158557/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 31,[463, 6, 438],⟨areaIndex (0,2,4),true,(351253/1000000)⟩⟩, .regular ⟨.polynomial 32,[464, 6, 434],⟨areaIndex (0,2,8),true,(159473/500000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 22, 440],⟨areaIndex (1,2,4),true,(368673/1000000)⟩⟩, .regular ⟨.polynomial 34,[21, 5, 433],⟨areaIndex (1,3,4),true,(368849/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[452, 448, 8],⟨areaIndex (1,3,9),true,(312393/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 442, 435],⟨areaIndex (2,3,4),true,(78227/250000)⟩⟩,
   .regular ⟨.polynomial 38,[436, 14, 432],⟨areaIndex (3,4,7),true,(2273/8000)⟩⟩, .regular ⟨.polynomial 48,[4, 442, 17, 445, 60],⟨areaIndex (1,2,7),true,(96951/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 456, 443, 4, 446, 457, 426],⟨areaIndex (4,5,7),true,(179779/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 446, 437, 8, 467, 22, 18],⟨areaIndex (0,5,8),true,(38791/250000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 445, 3, 20, 458, 23, 390],⟨areaIndex (1,4,7),true,(2793/15625)⟩⟩, .regular ⟨.polynomial 44,[10, 439, 448, 27, 9, 442, 391],⟨areaIndex (0,4,8),true,(51849/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(51849/500000)⟩, ⟨areaIndex (1,4,7),true,(2793/15625)⟩, ⟨areaIndex (0,5,8),true,(38791/250000)⟩,
   ⟨areaIndex (4,5,7),true,(179779/1000000)⟩, ⟨areaIndex (1,2,7),true,(96951/1000000)⟩, ⟨areaIndex (3,4,7),true,(2273/8000)⟩,
   ⟨areaIndex (2,3,4),true,(78227/250000)⟩, ⟨areaIndex (1,3,9),true,(312393/1000000)⟩, ⟨areaIndex (1,3,4),true,(368849/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(368673/1000000)⟩, ⟨areaIndex (0,2,8),true,(159473/500000)⟩, ⟨areaIndex (0,2,4),true,(351253/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 11,[481, 439, 12, 470, 96, 442, 431],⟨areaIndex (1,3,8),true,(5913/50000)⟩⟩, .regular ⟨.polynomial 45,[471, 1, 443],⟨areaIndex (0,3,4),true,(144849/500000)⟩⟩,
   .regular ⟨.polynomial 46,[472, 4, 442],⟨areaIndex (0,3,5),true,(85291/250000)⟩⟩, .regular ⟨.polynomial 14,[7, 463, 39],⟨areaIndex (1,2,3),true,(20637/62500)⟩⟩,
   .regular ⟨.polynomial 15,[8, 5, 454],⟨areaIndex (1,2,4),true,(368703/1000000)⟩⟩, .regular ⟨.polynomial 18,[455, 452, 8],⟨areaIndex (2,4,5),true,(365779/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0],⟨areaIndex (2,4,9),false,(634221/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (1,2,5),true,(20637/62500)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,4),false,(634221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[33, 451, 9, 479, 110, 469, 10],⟨areaIndex (1,7,8),true,(106221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[34, 452, 10, 480, 106, 17, 22],⟨areaIndex (1,8,9),true,(176497/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[441, 47, 471, 15, 492, 22, 9],⟨areaIndex (0,4,7),true,(33053/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(33053/200000)⟩, ⟨areaIndex (1,8,9),true,(176497/500000)⟩, ⟨areaIndex (1,7,8),true,(106221/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(634221/1000000)⟩, ⟨areaIndex (1,2,5),true,(20637/62500)⟩, ⟨areaIndex (2,4,9),false,(634221/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(365779/1000000)⟩, ⟨areaIndex (1,2,4),true,(368703/1000000)⟩, ⟨areaIndex (1,2,3),true,(20637/62500)⟩,
   ⟨areaIndex (0,3,5),true,(85291/250000)⟩, ⟨areaIndex (0,3,4),true,(144849/500000)⟩, ⟨areaIndex (1,3,8),true,(5913/50000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[77, 15, 459, 462, 7, 4],⟨areaIndex (1,2,7),true,(48479/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[6, 449, 125, 462, 8, 25],⟨areaIndex (1,4,8),true,(197/1250)⟩⟩,
   .regular ⟨.polynomial 28,[4, 452],⟨areaIndex (1,4,9),true,(706071/1000000)⟩⟩, .regular ⟨.polynomial 31,[490, 3, 465],⟨areaIndex (0,2,4),true,(70253/200000)⟩⟩,
   .regular ⟨.polynomial 47,[3, 17, 466],⟨areaIndex (1,2,4),true,(36871/100000)⟩⟩, .regular ⟨.polynomial 34,[16, 3, 459],⟨areaIndex (1,3,4),true,(18443/50000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 465, 10, 468, 83],⟨areaIndex (1,2,7),true,(96959/1000000)⟩⟩, .regular ⟨.polynomial 8,[13, 479, 466, 1, 469, 480, 449],⟨areaIndex (4,5,7),true,(179781/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 469, 460, 4, 490, 14, 11],⟨areaIndex (0,5,8),true,(38793/250000)⟩⟩, .regular ⟨.polynomial 43,[3, 468, 26, 13, 481, 15, 413],⟨areaIndex (1,4,7),true,(89381/500000)⟩⟩,
   .regular ⟨.polynomial 46,[492, 1, 462],⟨areaIndex (0,3,5),true,(85293/250000)⟩⟩, .regular ⟨.polynomial 14,[4, 483, 59],⟨areaIndex (1,2,3),true,(1651/5000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(1651/5000)⟩, ⟨areaIndex (0,3,5),true,(85293/250000)⟩, ⟨areaIndex (1,4,7),true,(89381/500000)⟩,
   ⟨areaIndex (0,5,8),true,(38793/250000)⟩, ⟨areaIndex (4,5,7),true,(179781/1000000)⟩, ⟨areaIndex (1,2,7),true,(96959/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(18443/50000)⟩, ⟨areaIndex (1,2,4),true,(36871/100000)⟩, ⟨areaIndex (0,2,4),true,(70253/200000)⟩,
   ⟨areaIndex (1,4,9),true,(706071/1000000)⟩, ⟨areaIndex (1,4,8),true,(197/1250)⟩, ⟨areaIndex (1,2,7),true,(48479/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 15,[5, 2, 474],⟨areaIndex (1,2,4),true,(368721/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 15, 470],⟨areaIndex (1,2,8),true,(14809/50000)⟩⟩,
   .regular ⟨.polynomial 18,[476, 473, 6],⟨areaIndex (2,4,5),true,(365781/1000000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,4,9),false,(634219/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (1,2,5),true,(1651/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[94, 9, 476, 479, 4, 0],⟨areaIndex (1,2,7),true,(48481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[2, 466, 142, 479, 5, 15],⟨areaIndex (1,4,8),true,(39401/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(39401/250000)⟩, ⟨areaIndex (1,2,7),true,(48481/500000)⟩, ⟨areaIndex (1,2,5),true,(1651/5000)⟩,
   ⟨areaIndex (2,4,9),false,(634219/1000000)⟩, ⟨areaIndex (2,4,5),true,(365781/1000000)⟩, ⟨areaIndex (1,2,8),true,(14809/50000)⟩,
   ⟨areaIndex (1,2,4),true,(368721/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(37949/125000)⟩, ⟨areaIndex (0,3,5),true,(85293/250000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(1651/5000)⟩,
   ⟨areaIndex (1,2,4),true,(368721/1000000)⟩, ⟨areaIndex (1,2,7),true,(48481/500000)⟩, ⟨areaIndex (1,2,8),true,(14809/50000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(312393/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(39401/250000)⟩, ⟨areaIndex (1,4,9),true,(706071/1000000)⟩, ⟨areaIndex (1,8,9),true,(176497/500000)⟩,
   ⟨areaIndex (2,3,4),true,(78227/250000)⟩, ⟨areaIndex (2,4,5),false,(335179/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmpStage0
