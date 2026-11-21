module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmppmpm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmpmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((691/5000),(657747/1000000)), ((107909/1000000),(201211/500000)), ((120117/250000),(881577/1000000)), ((121513/200000),(907/1000)), ((107909/1000000),(99091/125000)), ((121513/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((84301/250000),(777127/1000000)), ((64439/500000),(530687/1000000)), ((53247/200000),(907/1000)), ((419819/1000000),(441123/500000)), ((203629/250000),(1)), ((120203/1000000),(556737/1000000))]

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
  [⟨areaIndex (2,4,9),false,(726949379983/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(165519091463/200000000000)⟩, ⟨areaIndex (2,3,9),false,(102191554751/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(238829119/250000000)⟩, ⟨areaIndex (1,5,9),false,(952167932933/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(892091/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(701894522527/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(989964463/1000000000)⟩, ⟨areaIndex (1,3,4),false,(892091/1000000)⟩,
   ⟨areaIndex (1,2,9),false,(107682400329/250000000000)⟩, ⟨areaIndex (1,2,8),false,(85320687291/125000000000)⟩, ⟨areaIndex (1,2,4),false,(193417/250000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(109508340727/125000000000)⟩, ⟨areaIndex (0,3,9),false,(786797/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(4309/5000)⟩, ⟨areaIndex (0,2,9),false,(15230373183/25000000000)⟩, ⟨areaIndex (0,2,5),false,(3798715293/5000000000)⟩,
   ⟨areaIndex (0,2,4),false,(4346490341/5000000000)⟩, ⟨areaIndex (0,2,3),false,(877482711981/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(64684711191/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(379025945383/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(121513/200000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(18185743141/50000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(107909/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (726949379983/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (165519091463/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (102191554751/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (238829119/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (952167932933/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (892091/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (701894522527/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989964463/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (892091/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (107682400329/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (85320687291/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (193417/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (109508340727/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (786797/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (4309/5000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (15230373183/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (3798715293/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (4346490341/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (877482711981/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (64684711191/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (379025945383/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (121513/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (18185743141/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (107909/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 8 2 3 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 1 3 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 8 0 1 4 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,4,8,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms29 : SignedPoly := [((879797/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-1),[(0,1,9),(1,8,9)]), ((-1023/1000),[(0,1,9)]), ((1023/1000),[(0,1,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,3,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,5) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,9) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,4,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (4,7,9) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 4 0 3 5 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 5 1 3 4 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 5 0 2 4 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,3,4,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,3,5,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((-1),[(1,4,9),(0,1,9)]), ((20164/15625),[(1,4,9)]), ((-20164/15625),[(0,4,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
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
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .fan (4,5,9) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 5 0 4 7 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,2,4,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,2,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (4,5,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨3,0,1,5,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 3 7 0 1 4 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,2,3,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,5,7,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def terms67 : SignedPoly := [((1),[(0,3,5),(3,5,9)]), ((-1156/625),[(0,3,5)]), ((-1156/625),[(0,5,9)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 5) (b := 0)
        (c := 1) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   clause67_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 61, 29],⟨areaIndex (0,5,8),false,(3379/5000)⟩⟩, .regular ⟨.polynomial 1,[6, 45, 24],⟨areaIndex (1,4,8),false,(520091/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[72, 62, 70, 64, 23],⟨areaIndex (0,5,9),true,(22819/200000)⟩⟩, .regular ⟨.polynomial 3,[73, 50, 71, 53, 7],⟨areaIndex (0,1,3),true,(51319/250000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 49, 53, 50, 10],⟨areaIndex (1,4,7),true,(128921/1000000)⟩⟩, .regular ⟨.polynomial 5,[48, 41, 47, 44, 6],⟨areaIndex (2,3,7),true,(109339/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 35, 67, 48, 21],⟨areaIndex (2,3,8),true,(114141/1000000)⟩⟩, .regular ⟨.polynomial 7,[62, 30, 53, 45, 7],⟨areaIndex (1,4,8),true,(124477/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 31, 52, 46, 6],⟨areaIndex (2,8,9),true,(49889/500000)⟩⟩, .regular ⟨.polynomial 9,[37, 74, 43, 70, 50, 66, 12],⟨areaIndex (0,8,9),true,(1839/15625)⟩⟩,
   .regular ⟨.polynomial 10,[50, 59, 46, 61, 49, 60, 22],⟨areaIndex (4,5,7),true,(4881/31250)⟩⟩, .regular ⟨.polynomial 11,[47, 59, 44, 61, 46, 60, 23],⟨areaIndex (5,7,8),true,(131267/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(131267/1000000)⟩, ⟨areaIndex (4,5,7),true,(4881/31250)⟩, ⟨areaIndex (0,8,9),true,(1839/15625)⟩,
   ⟨areaIndex (2,8,9),true,(49889/500000)⟩, ⟨areaIndex (1,4,8),true,(124477/1000000)⟩, ⟨areaIndex (2,3,8),true,(114141/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(109339/1000000)⟩, ⟨areaIndex (1,4,7),true,(128921/1000000)⟩, ⟨areaIndex (0,1,3),true,(51319/250000)⟩,
   ⟨areaIndex (0,5,9),true,(22819/200000)⟩, ⟨areaIndex (1,4,8),false,(520091/1000000)⟩, ⟨areaIndex (0,5,8),false,(3379/5000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 49, 57, 55, 59, 51, 23],⟨areaIndex (3,7,9),true,(25153/250000)⟩⟩, .regular ⟨.polynomial 13,[84, 40, 59, 74, 81, 43, 26],⟨areaIndex (1,3,8),true,(22949/200000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 70, 76, 59, 84, 1, 35],⟨areaIndex (5,7,9),true,(121109/1000000)⟩⟩, .regular ⟨.polynomial 15,[73, 5, 38],⟨areaIndex (0,4,9),true,(18981/62500)⟩⟩,
   .regular ⟨.polynomial 16,[70, 65, 10],⟨areaIndex (1,2,3),true,(295339/1000000)⟩⟩, .regular ⟨.polynomial 17,[71, 12, 56],⟨areaIndex (1,2,4),true,(314921/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 10, 48],⟨areaIndex (1,3,4),true,(166111/500000)⟩⟩, .regular ⟨.polynomial 19,[68, 64, 6],⟨areaIndex (1,3,9),true,(71653/250000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 25, 43],⟨areaIndex (1,8,9),false,(337307/500000)⟩⟩, .regular ⟨.polynomial 21,[14, 59, 51],⟨areaIndex (2,3,4),true,(300141/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[61, 58, 11],⟨areaIndex (2,4,5),true,(21387/62500)⟩⟩, .regular ⟨.polynomial 23,[61, 14, 46],⟨areaIndex (2,4,9),true,(142889/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(142889/500000)⟩, ⟨areaIndex (2,4,5),true,(21387/62500)⟩, ⟨areaIndex (2,3,4),true,(300141/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(337307/500000)⟩, ⟨areaIndex (1,3,9),true,(71653/250000)⟩, ⟨areaIndex (1,3,4),true,(166111/500000)⟩,
   ⟨areaIndex (1,2,4),true,(314921/1000000)⟩, ⟨areaIndex (1,2,3),true,(295339/1000000)⟩, ⟨areaIndex (0,4,9),true,(18981/62500)⟩,
   ⟨areaIndex (5,7,9),true,(121109/1000000)⟩, ⟨areaIndex (1,3,8),true,(22949/200000)⟩, ⟨areaIndex (3,7,9),true,(25153/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[60, 57, 12],⟨areaIndex (2,5,8),true,(317267/1000000)⟩⟩, .regular ⟨.polynomial 25,[61, 57, 10],⟨areaIndex (2,5,9),true,(307109/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[89],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 26,[23],⟨areaIndex (0,3,4),false,(198681/250000)⟩⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,9),false,(41113/62500)⟩⟩, .regular ⟨.polynomial 28,[55],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (4,5,9),false,(692891/1000000)⟩⟩, .regular ⟨.polynomial 29,[62],⟨areaIndex (3,5,9),false,(786797/1000000)⟩⟩,
   .support 30 ⟨areaIndex (0,1,9), areaIndex (1,8,9), areaIndex (0,1,8), (1023/1000)⟩ [100, 11] ⟨areaIndex (0,1,8),true,(47507/500000)⟩, .regular ⟨.polynomial 31,[16],⟨areaIndex (1,2,5),true,(295339/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[77],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(295339/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(47507/500000)⟩, ⟨areaIndex (3,5,9),false,(786797/1000000)⟩, ⟨areaIndex (4,5,9),false,(692891/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(41113/62500)⟩, ⟨areaIndex (0,3,4),false,(198681/250000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(307109/1000000)⟩, ⟨areaIndex (2,5,8),true,(317267/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[14],⟨areaIndex (2,4,5),false,(699859/1000000)⟩⟩, .regular ⟨.polynomial 33,[14],⟨areaIndex (2,3,4),false,(41113/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,2, true⟩,[58, 83, 94, 107, 110, 54],⟨areaIndex (0,2,7),false,(84133/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[55, 71, 95, 105, 101, 81, 67],⟨areaIndex (3,5,7),true,(21397/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[56, 72, 96, 106, 101, 33, 67],⟨areaIndex (3,7,8),true,(96227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[57, 73, 97, 107, 100, 18, 67],⟨areaIndex (4,5,7),true,(79717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[14, 72, 100, 103, 111, 91, 37],⟨areaIndex (1,7,8),true,(97203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[15, 73, 101, 104, 111, 23, 89],⟨areaIndex (1,8,9),true,(164227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[16, 74, 102, 105, 108, 85, 20],⟨areaIndex (2,8,9),true,(5493/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[17, 75, 103, 106, 101, 32, 69],⟨areaIndex (7,8,9),true,(14457/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[58, 40, 95, 100, 13, 111, 107],⟨areaIndex (0,7,8),true,(59121/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[57, 80, 4, 101, 27, 88, 74],⟨areaIndex (3,7,9),true,(119379/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(119379/1000000)⟩, ⟨areaIndex (0,7,8),true,(59121/500000)⟩, ⟨areaIndex (7,8,9),true,(14457/125000)⟩,
   ⟨areaIndex (2,8,9),true,(5493/40000)⟩, ⟨areaIndex (1,8,9),true,(164227/500000)⟩, ⟨areaIndex (1,7,8),true,(97203/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(79717/500000)⟩, ⟨areaIndex (3,7,8),true,(96227/1000000)⟩, ⟨areaIndex (3,5,7),true,(21397/62500)⟩,
   ⟨areaIndex (0,2,7),false,(84133/200000)⟩, ⟨areaIndex (2,3,4),false,(41113/62500)⟩, ⟨areaIndex (2,4,5),false,(699859/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[54, 0, 93, 97, 119, 111, 32],⟨areaIndex (0,4,7),true,(156519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[55, 1, 94, 98, 119, 111, 46],⟨areaIndex (0,5,7),true,(120439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,1,4, true⟩,[56, 2, 95, 99, 31, 96],⟨areaIndex (1,4,7),true,(33993/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[56, 74, 7, 43, 17, 14, 21],⟨areaIndex (2,5,8),false,(18977/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[17, 12, 88, 46, 18, 102],⟨areaIndex (1,5,7),true,(86887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[16, 11, 89, 92, 31, 95],⟨areaIndex (2,3,7),true,(26421/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 12, 90, 93, 16, 18],⟨areaIndex (3,4,7),false,(523647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[18, 13, 91, 94, 20, 86],⟨areaIndex (3,5,7),false,(653591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[19, 14, 92, 95, 27, 25],⟨areaIndex (4,7,9),false,(23713/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[28, 80, 12, 95, 68, 66],⟨areaIndex (1,2,8),false,(153951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[29, 81, 13, 96, 40, 104],⟨areaIndex (1,4,8),true,(142639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 47, 92, 95, 100, 87, 86],⟨areaIndex (3,7,9),true,(24297/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(24297/200000)⟩, ⟨areaIndex (1,4,8),true,(142639/1000000)⟩, ⟨areaIndex (1,2,8),false,(153951/250000)⟩,
   ⟨areaIndex (4,7,9),false,(23713/40000)⟩, ⟨areaIndex (3,5,7),false,(653591/1000000)⟩, ⟨areaIndex (3,4,7),false,(523647/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(26421/200000)⟩, ⟨areaIndex (1,5,7),true,(86887/500000)⟩, ⟨areaIndex (2,5,8),false,(18977/31250)⟩,
   ⟨areaIndex (1,4,7),true,(33993/250000)⟩, ⟨areaIndex (0,5,7),true,(120439/1000000)⟩, ⟨areaIndex (0,4,7),true,(156519/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[30, 45, 92, 96, 132, 130, 128],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 86, 20, 91, 123, 120, 11],⟨areaIndex (0,5,8),true,(65453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 50, 21, 91, 104, 8],⟨areaIndex (2,3,8),true,(120973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 17, 86, 88, 134, 2, 131],⟨areaIndex (0,1,8),true,(136173/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 89],⟨areaIndex (1,4,9),true,(697053/1000000)⟩⟩, .regular ⟨.polynomial 35,[98, 24],⟨areaIndex (2,3,5),true,(696077/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 122, 111],⟨areaIndex (0,1,9),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 37,[133, 18, 106],⟨areaIndex (0,2,4),true,(342519/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[134, 21, 101],⟨areaIndex (0,2,8),true,(152121/500000)⟩⟩, .regular ⟨.polynomial 0,[130, 7, 98],⟨areaIndex (0,3,5),true,(158453/500000)⟩⟩,
   .regular ⟨.polynomial 39,[124, 19, 109],⟨areaIndex (1,2,4),true,(80493/250000)⟩⟩, .regular ⟨.polynomial 40,[125, 28, 104],⟨areaIndex (1,2,8),true,(283203/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(283203/1000000)⟩, ⟨areaIndex (1,2,4),true,(80493/250000)⟩, ⟨areaIndex (0,3,5),true,(158453/500000)⟩,
   ⟨areaIndex (0,2,8),true,(152121/500000)⟩, ⟨areaIndex (0,2,4),true,(342519/1000000)⟩, ⟨areaIndex (0,1,9),true,(302991/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(696077/1000000)⟩, ⟨areaIndex (1,4,9),true,(697053/1000000)⟩, ⟨areaIndex (0,1,8),true,(136173/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(120973/1000000)⟩, ⟨areaIndex (0,5,8),true,(65453/500000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[58, 13, 102],⟨areaIndex (1,3,4),true,(21899/62500)⟩⟩, .regular ⟨.polynomial 42,[122, 118, 13],⟨areaIndex (1,3,9),true,(61497/200000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 112, 104],⟨areaIndex (2,3,4),true,(306973/1000000)⟩⟩, .regular ⟨.polynomial 44,[114, 111, 33],⟨areaIndex (2,4,5),true,(172717/500000)⟩⟩,
   .regular ⟨.polynomial 45,[114, 31, 99],⟨areaIndex (2,4,9),true,(12933/40000)⟩⟩, .regular ⟨.polynomial 46,[107, 36, 102],⟨areaIndex (3,4,7),true,(282227/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[103, 101, 32],⟨areaIndex (4,7,9),true,(37707/125000)⟩⟩, .regular ⟨.polynomial 3,[149, 5, 12, 129, 83],⟨areaIndex (0,1,3),true,(111683/500000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 116, 14, 119, 43],⟨areaIndex (2,3,7),true,(133289/1000000)⟩⟩, .regular ⟨.polynomial 48,[15, 40, 0, 110, 25],⟨areaIndex (2,3,8),true,(121447/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 105, 17, 120, 53],⟨areaIndex (1,4,8),true,(36017/250000)⟩⟩, .regular ⟨.polynomial 49,[153, 17, 13, 49, 90],⟨areaIndex (0,2,5),true,(79967/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(79967/500000)⟩, ⟨areaIndex (1,4,8),true,(36017/250000)⟩, ⟨areaIndex (2,3,8),true,(121447/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(133289/1000000)⟩, ⟨areaIndex (0,1,3),true,(111683/500000)⟩, ⟨areaIndex (4,7,9),true,(37707/125000)⟩,
   ⟨areaIndex (3,4,7),true,(282227/1000000)⟩, ⟨areaIndex (2,4,9),true,(12933/40000)⟩, ⟨areaIndex (2,4,5),true,(172717/500000)⟩,
   ⟨areaIndex (2,3,4),true,(306973/1000000)⟩, ⟨areaIndex (1,3,9),true,(61497/200000)⟩, ⟨areaIndex (1,3,4),true,(21899/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[8, 133, 120, 11, 123, 134, 96],⟨areaIndex (4,5,7),true,(8733/50000)⟩⟩, .regular ⟨.polynomial 11,[121, 71, 118, 135, 60, 134, 97],⟨areaIndex (5,7,8),true,(139309/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 124, 115, 18, 147, 10, 48],⟨areaIndex (0,5,8),true,(28413/200000)⟩⟩, .regular ⟨.polynomial 51,[14, 123, 9, 53, 136, 11, 52],⟨areaIndex (1,4,7),true,(32649/200000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 117, 126, 18, 19, 119, 53],⟨areaIndex (0,4,8),true,(9881/100000)⟩⟩, .regular ⟨.polynomial 13,[160, 116, 24, 150, 22, 119, 102],⟨areaIndex (1,3,8),true,(7351/62500)⟩⟩,
   .regular ⟨.polynomial 14,[140, 146, 20, 135, 160, 30, 63],⟨areaIndex (5,7,9),true,(26983/200000)⟩⟩, .regular ⟨.polynomial 53,[152, 2, 121],⟨areaIndex (0,3,4),true,(28481/100000)⟩⟩,
   .regular ⟨.polynomial 54,[153, 5, 121],⟨areaIndex (0,3,5),true,(65613/200000)⟩⟩, .regular ⟨.polynomial 16,[147, 142, 12],⟨areaIndex (1,2,3),true,(319289/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[148, 6, 133],⟨areaIndex (1,2,4),true,(69849/200000)⟩⟩, .regular ⟨.polynomial 21,[13, 133, 125],⟨areaIndex (2,3,4),true,(307447/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(307447/1000000)⟩, ⟨areaIndex (1,2,4),true,(69849/200000)⟩, ⟨areaIndex (1,2,3),true,(319289/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(65613/200000)⟩, ⟨areaIndex (0,3,4),true,(28481/100000)⟩, ⟨areaIndex (5,7,9),true,(26983/200000)⟩,
   ⟨areaIndex (1,3,8),true,(7351/62500)⟩, ⟨areaIndex (0,4,8),true,(9881/100000)⟩, ⟨areaIndex (1,4,7),true,(32649/200000)⟩,
   ⟨areaIndex (0,5,8),true,(28413/200000)⟩, ⟨areaIndex (5,7,8),true,(139309/1000000)⟩, ⟨areaIndex (4,5,7),true,(8733/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[135, 132, 11],⟨areaIndex (2,4,5),true,(18033/50000)⟩⟩, .regular ⟨.polynomial 24,[133, 130, 11],⟨areaIndex (2,5,8),true,(325309/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[134, 130, 7],⟨areaIndex (2,5,9),true,(64183/200000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (0,1,3),false,(71519/100000)⟩⟩,
   .regular ⟨.polynomial 26,[20],⟨areaIndex (0,3,4),false,(388317/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(31967/50000)⟩⟩,
   .regular ⟨.polynomial 27,[25],⟨areaIndex (2,4,5),false,(27067/40000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (4,5,9),false,(135817/200000)⟩⟩,
   .regular ⟨.polynomial 31,[10],⟨areaIndex (1,2,5),true,(319289/1000000)⟩⟩, .regular ⟨.polynomial 32,[39],⟨areaIndex (3,4,5),false,(303923/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9],⟨areaIndex (2,3,4),false,(31967/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[123, 139, 163, 173, 168, 25, 134],⟨areaIndex (3,7,8),true,(48671/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(48671/500000)⟩, ⟨areaIndex (2,3,4),false,(31967/50000)⟩, ⟨areaIndex (3,4,5),false,(303923/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(319289/1000000)⟩, ⟨areaIndex (4,5,9),false,(135817/200000)⟩, ⟨areaIndex (2,4,5),false,(27067/40000)⟩,
   ⟨areaIndex (2,4,9),false,(31967/50000)⟩, ⟨areaIndex (0,3,4),false,(388317/500000)⟩, ⟨areaIndex (0,1,3),false,(71519/100000)⟩,
   ⟨areaIndex (2,5,9),true,(64183/200000)⟩, ⟨areaIndex (2,5,8),true,(325309/1000000)⟩, ⟨areaIndex (2,4,5),true,(18033/50000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[7, 138, 19, 169, 41, 34, 43],⟨areaIndex (1,8,9),true,(1403/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[8, 139, 20, 170, 173, 150, 32],⟨areaIndex (2,8,9),true,(142853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 140, 21, 171, 166, 50, 31],⟨areaIndex (7,8,9),true,(12161/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[126, 140, 24, 172, 50, 160, 58],⟨areaIndex (1,7,8),true,(20861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[124, 31, 161, 166, 183, 44, 20],⟨areaIndex (0,4,7),true,(163053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[125, 32, 162, 167, 183, 29, 20],⟨areaIndex (0,5,7),true,(133469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[126, 33, 163, 168, 50, 45, 175],⟨areaIndex (0,7,8),true,(129599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[57, 148, 3, 169, 41, 156, 142],⟨areaIndex (3,7,9),true,(125391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[121, 139, 7, 33, 11, 13, 86],⟨areaIndex (2,5,8),false,(595123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[14, 32, 153, 156, 21, 51],⟨areaIndex (2,3,7),true,(137921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 33, 154, 157, 11, 12],⟨areaIndex (3,4,7),false,(505373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[16, 34, 155, 158, 84, 150],⟨areaIndex (3,5,7),false,(644909/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(644909/1000000)⟩, ⟨areaIndex (3,4,7),false,(505373/1000000)⟩, ⟨areaIndex (2,3,7),true,(137921/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(595123/1000000)⟩, ⟨areaIndex (3,7,9),true,(125391/1000000)⟩, ⟨areaIndex (0,7,8),true,(129599/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(133469/1000000)⟩, ⟨areaIndex (0,4,7),true,(163053/1000000)⟩, ⟨areaIndex (1,7,8),true,(20861/200000)⟩,
   ⟨areaIndex (7,8,9),true,(12161/100000)⟩, ⟨areaIndex (2,8,9),true,(142853/1000000)⟩, ⟨areaIndex (1,8,9),true,(1403/4000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[17, 35, 156, 159, 18, 16],⟨areaIndex (4,7,9),false,(115099/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[19, 144, 11, 159, 132, 130],⟨areaIndex (1,2,8),false,(152811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[20, 145, 12, 160, 27, 57],⟨areaIndex (1,4,8),true,(152197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[21, 146, 13, 161, 26, 149],⟨areaIndex (4,5,8),true,(46523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 38, 157, 160, 19, 52],⟨areaIndex (1,2,7),true,(94151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[95, 34, 157, 161, 197, 195, 58],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 151, 18, 156, 33, 185, 12],⟨areaIndex (0,5,8),true,(17963/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 41, 19, 156, 61, 9],⟨areaIndex (2,3,8),true,(62477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[7, 17, 151, 153, 199, 2, 61],⟨areaIndex (0,1,8),true,(70701/500000)⟩⟩, .support 55 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [64, 149] ⟨areaIndex (0,4,9),true,(173831/500000)⟩,
   .regular ⟨.polynomial 34,[18, 155],⟨areaIndex (1,4,9),true,(140831/200000)⟩⟩, .regular ⟨.polynomial 35,[164, 23],⟨areaIndex (2,3,5),true,(87149/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(87149/125000)⟩, ⟨areaIndex (1,4,9),true,(140831/200000)⟩, ⟨areaIndex (0,4,9),true,(173831/500000)⟩,
   ⟨areaIndex (0,1,8),true,(70701/500000)⟩, ⟨areaIndex (2,3,8),true,(62477/500000)⟩, ⟨areaIndex (0,5,8),true,(17963/125000)⟩,
   ⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (1,2,7),true,(94151/1000000)⟩, ⟨areaIndex (4,5,8),true,(46523/500000)⟩,
   ⟨areaIndex (1,4,8),true,(152197/1000000)⟩, ⟨areaIndex (1,2,8),false,(152811/250000)⟩, ⟨areaIndex (4,7,9),false,(115099/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 36,[6, 188, 177],⟨areaIndex (0,1,9),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 37,[199, 20, 172],⟨areaIndex (0,2,4),true,(349053/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[200, 19, 167],⟨areaIndex (0,2,8),true,(315599/1000000)⟩⟩, .regular ⟨.polynomial 0,[196, 8, 164],⟨areaIndex (0,3,5),true,(41213/125000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 48, 175],⟨areaIndex (1,2,4),true,(87599/250000)⟩⟩, .regular ⟨.polynomial 40,[12, 25, 170],⟨areaIndex (1,2,8),true,(4554/15625)⟩⟩,
   .regular ⟨.polynomial 41,[48, 15, 168],⟨areaIndex (1,3,4),true,(362813/1000000)⟩⟩, .regular ⟨.polynomial 42,[188, 184, 23],⟨areaIndex (1,3,9),true,(311391/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 178, 170],⟨areaIndex (2,3,4),true,(155477/500000)⟩⟩, .regular ⟨.polynomial 45,[179, 31, 164],⟨areaIndex (2,4,9),true,(328853/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[172, 34, 167],⟨areaIndex (3,4,7),true,(141671/500000)⟩⟩, .regular ⟨.polynomial 56,[19, 166, 165],⟨areaIndex (4,5,9),true,(139523/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(139523/500000)⟩, ⟨areaIndex (3,4,7),true,(141671/500000)⟩, ⟨areaIndex (2,4,9),true,(328853/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(155477/500000)⟩, ⟨areaIndex (1,3,9),true,(311391/1000000)⟩, ⟨areaIndex (1,3,4),true,(362813/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(4554/15625)⟩, ⟨areaIndex (1,2,4),true,(87599/250000)⟩, ⟨areaIndex (0,3,5),true,(41213/125000)⟩,
   ⟨areaIndex (0,2,8),true,(315599/1000000)⟩, ⟨areaIndex (0,2,4),true,(349053/1000000)⟩, ⟨areaIndex (0,1,9),true,(153043/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[169, 167, 33],⟨areaIndex (4,7,9),true,(30761/100000)⟩⟩, .regular ⟨.polynomial 3,[215, 5, 12, 195, 149],⟨areaIndex (0,1,3),true,(225723/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[41, 179, 8, 182, 29],⟨areaIndex (1,2,7),true,(95441/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 183, 15, 186, 44],⟨areaIndex (2,3,7),true,(34639/250000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 40, 0, 177, 28],⟨areaIndex (2,3,8),true,(62607/500000)⟩⟩, .regular ⟨.polynomial 7,[12, 172, 18, 187, 47],⟨areaIndex (1,4,8),true,(153397/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[53, 173, 188, 6, 48],⟨areaIndex (4,5,8),true,(93053/1000000)⟩⟩, .regular ⟨.polynomial 49,[221, 19, 15, 46, 158],⟨areaIndex (0,2,5),true,(85917/500000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 201, 188, 13, 191, 202, 164],⟨areaIndex (4,5,7),true,(89183/500000)⟩⟩, .regular ⟨.polynomial 11,[189, 63, 186, 203, 55, 202, 165],⟨areaIndex (5,7,8),true,(140771/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[18, 192, 183, 20, 215, 57, 47],⟨areaIndex (0,5,8),true,(37799/250000)⟩⟩, .regular ⟨.polynomial 59,[10, 3, 211, 58, 25, 191, 125],⟨areaIndex (0,4,7),true,(41169/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(41169/250000)⟩, ⟨areaIndex (0,5,8),true,(37799/250000)⟩, ⟨areaIndex (5,7,8),true,(140771/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(89183/500000)⟩, ⟨areaIndex (0,2,5),true,(85917/500000)⟩, ⟨areaIndex (4,5,8),true,(93053/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(153397/1000000)⟩, ⟨areaIndex (2,3,8),true,(62607/500000)⟩, ⟨areaIndex (2,3,7),true,(34639/250000)⟩,
   ⟨areaIndex (1,2,7),true,(95441/1000000)⟩, ⟨areaIndex (0,1,3),true,(225723/1000000)⟩, ⟨areaIndex (4,7,9),true,(30761/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 51,[17, 192, 13, 51, 205, 59, 121],⟨areaIndex (1,4,7),true,(86963/500000)⟩⟩, .regular ⟨.polynomial 52,[23, 186, 195, 21, 22, 188, 122],⟨areaIndex (0,4,8),true,(101957/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[229, 185, 27, 219, 25, 188, 171],⟨areaIndex (1,3,8),true,(59349/500000)⟩⟩, .regular ⟨.polynomial 14,[209, 215, 23, 204, 229, 43, 59],⟨areaIndex (5,7,9),true,(138183/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[226, 4, 199],⟨areaIndex (0,2,4),true,(87669/250000)⟩⟩, .regular ⟨.polynomial 53,[222, 3, 191],⟨areaIndex (0,3,4),true,(287957/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[223, 7, 191],⟨areaIndex (0,3,5),true,(84299/250000)⟩⟩, .regular ⟨.polynomial 16,[16, 212, 15],⟨areaIndex (1,2,3),true,(326997/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 7, 203],⟨areaIndex (1,2,4),true,(362367/1000000)⟩⟩, .regular ⟨.polynomial 61,[18, 53, 198],⟨areaIndex (1,2,8),true,(146373/500000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 204, 196],⟨areaIndex (2,3,4),true,(155607/500000)⟩⟩, .regular ⟨.polynomial 22,[206, 203, 14],⟨areaIndex (2,4,5),true,(182183/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(182183/500000)⟩, ⟨areaIndex (2,3,4),true,(155607/500000)⟩, ⟨areaIndex (1,2,8),true,(146373/500000)⟩,
   ⟨areaIndex (1,2,4),true,(362367/1000000)⟩, ⟨areaIndex (1,2,3),true,(326997/1000000)⟩, ⟨areaIndex (0,3,5),true,(84299/250000)⟩,
   ⟨areaIndex (0,3,4),true,(287957/1000000)⟩, ⟨areaIndex (0,2,4),true,(87669/250000)⟩, ⟨areaIndex (5,7,9),true,(138183/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(59349/500000)⟩, ⟨areaIndex (0,4,8),true,(101957/1000000)⟩, ⟨areaIndex (1,4,7),true,(86963/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[204, 201, 14],⟨areaIndex (2,5,8),true,(326771/1000000)⟩⟩, .regular ⟨.polynomial 25,[205, 201, 9],⟨areaIndex (2,5,9),true,(324183/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 193, 192],⟨areaIndex (4,5,9),true,(279053/1000000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (0,1,3),false,(712043/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[26],⟨areaIndex (0,3,4),false,(774277/1000000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,9),false,(317817/500000)⟩⟩,
   .regular ⟨.polynomial 27,[32],⟨areaIndex (2,4,5),false,(671147/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,5,9),false,(720947/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (4,5,9),false,(675817/1000000)⟩⟩, .regular ⟨.polynomial 31,[13],⟨areaIndex (1,2,5),true,(326997/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10],⟨areaIndex (2,3,4),false,(317817/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[195, 211, 235, 245, 240, 30, 206],⟨areaIndex (3,7,8),true,(97917/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(97917/1000000)⟩, ⟨areaIndex (2,3,4),false,(317817/500000)⟩, ⟨areaIndex (1,2,5),true,(326997/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(675817/1000000)⟩, ⟨areaIndex (2,5,9),false,(720947/1000000)⟩, ⟨areaIndex (2,4,5),false,(671147/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(317817/500000)⟩, ⟨areaIndex (0,3,4),false,(774277/1000000)⟩, ⟨areaIndex (0,1,3),false,(712043/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(279053/1000000)⟩, ⟨areaIndex (2,5,9),true,(324183/1000000)⟩, ⟨areaIndex (2,5,8),true,(326771/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 210, 22, 241, 54, 229, 23],⟨areaIndex (1,7,8),true,(105973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 211, 23, 242, 48, 41, 50],⟨areaIndex (1,8,9),true,(354597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 212, 24, 243, 246, 223, 40],⟨areaIndex (2,8,9),true,(143669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 213, 25, 244, 239, 67, 38],⟨areaIndex (7,8,9),true,(61521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[196, 36, 233, 37, 255, 23, 22],⟨areaIndex (0,4,7),true,(165201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[197, 37, 234, 38, 56, 50, 246],⟨areaIndex (0,7,8),true,(33123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[64, 219, 5, 39, 46, 227, 213],⟨areaIndex (3,7,9),true,(126227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[192, 210, 5, 37, 9, 12, 11],⟨areaIndex (2,5,8),false,(118381/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 35, 224, 227, 21, 56],⟨areaIndex (2,3,7),true,(139733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 36, 225, 228, 154, 220],⟨areaIndex (3,5,7),false,(2571/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[15, 37, 226, 229, 16, 13],⟨areaIndex (4,7,9),false,(571491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[17, 214, 8, 229, 202, 200],⟨areaIndex (1,2,8),false,(610297/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(610297/1000000)⟩, ⟨areaIndex (4,7,9),false,(571491/1000000)⟩, ⟨areaIndex (3,5,7),false,(2571/4000)⟩,
   ⟨areaIndex (2,3,7),true,(139733/1000000)⟩, ⟨areaIndex (2,5,8),false,(118381/200000)⟩, ⟨areaIndex (3,7,9),true,(126227/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(33123/250000)⟩, ⟨areaIndex (0,4,7),true,(165201/1000000)⟩, ⟨areaIndex (7,8,9),true,(61521/500000)⟩,
   ⟨areaIndex (2,8,9),true,(143669/1000000)⟩, ⟨areaIndex (1,8,9),true,(354597/1000000)⟩, ⟨areaIndex (1,7,8),true,(105973/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[18, 215, 9, 230, 27, 61],⟨areaIndex (1,4,8),true,(156043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[19, 216, 10, 231, 25, 22],⟨areaIndex (4,5,8),true,(94139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 40, 227, 230, 16, 28],⟨areaIndex (1,2,7),true,(97373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[19, 35, 227, 231, 267, 265, 62],⟨areaIndex (0,1,7),true,(120487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 42, 16, 225, 64, 7],⟨areaIndex (2,3,8),true,(31607/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 13, 220, 222, 268, 1, 64],⟨areaIndex (0,1,8),true,(28441/200000)⟩⟩,
   .support 55 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [67, 218] ⟨areaIndex (0,4,9),true,(87801/250000)⟩, .regular ⟨.polynomial 34,[18, 224],⟨areaIndex (1,4,9),true,(705823/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[233, 20],⟨areaIndex (2,3,5),true,(697767/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 257, 246],⟨areaIndex (0,1,9),true,(306487/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[268, 17, 241],⟨areaIndex (0,2,4),true,(351201/1000000)⟩⟩, .regular ⟨.polynomial 38,[269, 17, 236],⟨areaIndex (0,2,8),true,(79623/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(79623/250000)⟩, ⟨areaIndex (0,2,4),true,(351201/1000000)⟩, ⟨areaIndex (0,1,9),true,(306487/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(697767/1000000)⟩, ⟨areaIndex (1,4,9),true,(705823/1000000)⟩, ⟨areaIndex (0,4,9),true,(87801/250000)⟩,
   ⟨areaIndex (0,1,8),true,(28441/200000)⟩, ⟨areaIndex (2,3,8),true,(31607/250000)⟩, ⟨areaIndex (0,1,7),true,(120487/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(97373/1000000)⟩, ⟨areaIndex (4,5,8),true,(94139/1000000)⟩, ⟨areaIndex (1,4,8),true,(156043/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 39,[9, 47, 243],⟨areaIndex (1,2,4),true,(364299/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 24, 238],⟨areaIndex (1,2,8),true,(148173/500000)⟩⟩,
   .regular ⟨.polynomial 41,[47, 13, 236],⟨areaIndex (1,3,4),true,(367741/1000000)⟩⟩, .regular ⟨.polynomial 42,[256, 252, 20],⟨areaIndex (1,3,9),true,(312227/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 246, 238],⟨areaIndex (2,3,4),true,(78107/250000)⟩⟩, .regular ⟨.polynomial 45,[247, 26, 232],⟨areaIndex (2,4,9),true,(329669/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[240, 30, 235],⟨areaIndex (3,4,7),true,(283917/1000000)⟩⟩, .regular ⟨.polynomial 56,[17, 234, 233],⟨areaIndex (4,5,9),true,(280139/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[237, 235, 28],⟨areaIndex (4,7,9),true,(154521/500000)⟩⟩, .regular ⟨.polynomial 3,[283, 5, 11, 263, 217],⟨areaIndex (0,1,3),true,(11303/50000)⟩⟩,
   .regular ⟨.polynomial 57,[36, 247, 8, 250, 26],⟨areaIndex (1,2,7),true,(97939/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 251, 14, 254, 40],⟨areaIndex (2,3,7),true,(139981/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(139981/1000000)⟩, ⟨areaIndex (1,2,7),true,(97939/1000000)⟩, ⟨areaIndex (0,1,3),true,(11303/50000)⟩,
   ⟨areaIndex (4,7,9),true,(154521/500000)⟩, ⟨areaIndex (4,5,9),true,(280139/1000000)⟩, ⟨areaIndex (3,4,7),true,(283917/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(329669/1000000)⟩, ⟨areaIndex (2,3,4),true,(78107/250000)⟩, ⟨areaIndex (1,3,9),true,(312227/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(367741/1000000)⟩, ⟨areaIndex (1,2,8),true,(148173/500000)⟩, ⟨areaIndex (1,2,4),true,(364299/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 48,[15, 36, 0, 245, 26],⟨areaIndex (2,3,8),true,(15819/125000)⟩⟩, .regular ⟨.polynomial 7,[12, 240, 17, 255, 43],⟨areaIndex (1,4,8),true,(15657/100000)⟩⟩,
   .regular ⟨.polynomial 58,[50, 241, 256, 6, 44],⟨areaIndex (4,5,8),true,(94297/1000000)⟩⟩, .regular ⟨.polynomial 49,[289, 18, 56, 41, 226],⟨areaIndex (0,2,5),true,(176929/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 269, 256, 13, 259, 270, 232],⟨areaIndex (4,5,7),true,(179523/1000000)⟩⟩, .regular ⟨.polynomial 11,[257, 62, 254, 271, 52, 270, 233],⟨areaIndex (5,7,8),true,(17639/125000)⟩⟩,
   .regular ⟨.polynomial 50,[59, 260, 251, 19, 283, 54, 43],⟨areaIndex (0,5,8),true,(15403/100000)⟩⟩, .regular ⟨.polynomial 59,[10, 3, 279, 55, 24, 259, 47],⟨areaIndex (0,4,7),true,(42037/250000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 260, 13, 46, 273, 56, 189],⟨areaIndex (1,4,7),true,(88713/500000)⟩⟩, .regular ⟨.polynomial 52,[22, 254, 263, 62, 21, 256, 190],⟨areaIndex (0,4,8),true,(51621/500000)⟩⟩,
   .regular ⟨.polynomial 13,[297, 253, 26, 287, 24, 256, 239],⟨areaIndex (1,3,8),true,(59459/500000)⟩⟩, .regular ⟨.polynomial 14,[277, 283, 64, 272, 297, 40, 55],⟨areaIndex (5,7,9),true,(139881/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(139881/1000000)⟩, ⟨areaIndex (1,3,8),true,(59459/500000)⟩, ⟨areaIndex (0,4,8),true,(51621/500000)⟩,
   ⟨areaIndex (1,4,7),true,(88713/500000)⟩, ⟨areaIndex (0,4,7),true,(42037/250000)⟩, ⟨areaIndex (0,5,8),true,(15403/100000)⟩,
   ⟨areaIndex (5,7,8),true,(17639/125000)⟩, ⟨areaIndex (4,5,7),true,(179523/1000000)⟩, ⟨areaIndex (0,2,5),true,(176929/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(94297/1000000)⟩, ⟨areaIndex (1,4,8),true,(15657/100000)⟩, ⟨areaIndex (2,3,8),true,(15819/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 60,[294, 4, 267],⟨areaIndex (0,2,4),true,(88537/250000)⟩⟩, .regular ⟨.polynomial 53,[290, 3, 259],⟨areaIndex (0,3,4),true,(144621/500000)⟩⟩,
   .regular ⟨.polynomial 54,[291, 7, 259],⟨areaIndex (0,3,5),true,(34003/100000)⟩⟩, .regular ⟨.polynomial 16,[16, 280, 15],⟨areaIndex (1,2,3),true,(8273/25000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 7, 271],⟨areaIndex (1,2,4),true,(73673/200000)⟩⟩, .regular ⟨.polynomial 61,[18, 52, 266],⟨areaIndex (1,2,8),true,(18557/62500)⟩⟩,
   .regular ⟨.polynomial 21,[17, 272, 264],⟨areaIndex (2,3,4),true,(39069/125000)⟩⟩, .regular ⟨.polynomial 22,[274, 271, 14],⟨areaIndex (2,4,5),true,(365523/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[272, 269, 14],⟨areaIndex (2,5,8),true,(40889/125000)⟩⟩, .regular ⟨.polynomial 25,[273, 269, 9],⟨areaIndex (2,5,9),true,(325881/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 261, 260],⟨areaIndex (4,5,9),true,(280297/1000000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (0,1,3),false,(355379/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(355379/500000)⟩, ⟨areaIndex (4,5,9),true,(280297/1000000)⟩, ⟨areaIndex (2,5,9),true,(325881/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(40889/125000)⟩, ⟨areaIndex (2,4,5),true,(365523/1000000)⟩, ⟨areaIndex (2,3,4),true,(39069/125000)⟩,
   ⟨areaIndex (1,2,8),true,(18557/62500)⟩, ⟨areaIndex (1,2,4),true,(73673/200000)⟩, ⟨areaIndex (1,2,3),true,(8273/25000)⟩,
   ⟨areaIndex (0,3,5),true,(34003/100000)⟩, ⟨areaIndex (0,3,4),true,(144621/500000)⟩, ⟨areaIndex (0,2,4),true,(88537/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 26,[26],⟨areaIndex (0,3,4),false,(38697/50000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,9),false,(634477/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[32],⟨areaIndex (2,4,5),false,(670331/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,5,9),false,(719703/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (4,5,9),false,(674119/1000000)⟩⟩, .regular ⟨.polynomial 31,[13],⟨areaIndex (1,2,5),true,(8273/25000)⟩⟩,
   .regular ⟨.polynomial 33,[10],⟨areaIndex (2,3,4),false,(634477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[263, 279, 303, 313, 308, 30, 274],⟨areaIndex (3,7,8),true,(98121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 278, 22, 309, 52, 297, 23],⟨areaIndex (1,7,8),true,(106447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 279, 23, 310, 47, 41, 49],⟨areaIndex (1,8,9),true,(177619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 280, 24, 311, 314, 291, 40],⟨areaIndex (2,8,9),true,(143789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 281, 25, 312, 307, 64, 38],⟨areaIndex (7,8,9),true,(1928/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(1928/15625)⟩, ⟨areaIndex (2,8,9),true,(143789/1000000)⟩, ⟨areaIndex (1,8,9),true,(177619/500000)⟩,
   ⟨areaIndex (1,7,8),true,(106447/1000000)⟩, ⟨areaIndex (3,7,8),true,(98121/1000000)⟩, ⟨areaIndex (2,3,4),false,(634477/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(8273/25000)⟩, ⟨areaIndex (4,5,9),false,(674119/1000000)⟩, ⟨areaIndex (2,5,9),false,(719703/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(670331/1000000)⟩, ⟨areaIndex (2,4,9),false,(634477/1000000)⟩, ⟨areaIndex (0,3,4),false,(38697/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[264, 36, 301, 37, 54, 48, 313],⟨areaIndex (0,7,8),true,(133141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[61, 286, 4, 38, 45, 294, 280],⟨areaIndex (3,7,9),true,(63203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[259, 277, 4, 36, 8, 11, 10],⟨areaIndex (2,5,8),false,(147629/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 34, 291, 294, 20, 54],⟨areaIndex (2,3,7),true,(140169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 35, 292, 295, 221, 287],⟨areaIndex (3,5,7),false,(160607/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[14, 36, 293, 296, 15, 12],⟨areaIndex (4,7,9),false,(569977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[16, 281, 7, 296, 269, 267],⟨areaIndex (1,2,8),false,(609999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[17, 282, 8, 297, 26, 59],⟨areaIndex (1,4,8),true,(157451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[18, 283, 9, 298, 24, 21],⟨areaIndex (4,5,8),true,(47331/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 39, 294, 297, 15, 27],⟨areaIndex (1,2,7),true,(24719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 34, 294, 298, 334, 332, 60],⟨areaIndex (0,1,7),true,(60293/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 41, 15, 292, 62, 7],⟨areaIndex (2,3,8),true,(7929/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(7929/62500)⟩, ⟨areaIndex (0,1,7),true,(60293/500000)⟩, ⟨areaIndex (1,2,7),true,(24719/250000)⟩,
   ⟨areaIndex (4,5,8),true,(47331/500000)⟩, ⟨areaIndex (1,4,8),true,(157451/1000000)⟩, ⟨areaIndex (1,2,8),false,(609999/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(569977/1000000)⟩, ⟨areaIndex (3,5,7),false,(160607/250000)⟩, ⟨areaIndex (2,3,7),true,(140169/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(147629/250000)⟩, ⟨areaIndex (3,7,9),true,(63203/500000)⟩, ⟨areaIndex (0,7,8),true,(133141/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 12, 287, 289, 335, 1, 62],⟨areaIndex (0,1,8),true,(71189/500000)⟩⟩, .support 55 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [65, 285] ⟨areaIndex (0,4,9),true,(88009/250000)⟩,
   .regular ⟨.polynomial 34,[17, 291],⟨areaIndex (1,4,9),true,(706297/1000000)⟩⟩, .regular ⟨.polynomial 35,[300, 19],⟨areaIndex (2,3,5),true,(697971/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 324, 313],⟨areaIndex (0,1,9),true,(153293/500000)⟩⟩, .regular ⟨.polynomial 38,[335, 16, 302],⟨areaIndex (0,2,8),true,(319141/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 45, 309],⟨areaIndex (1,2,4),true,(184651/500000)⟩⟩, .regular ⟨.polynomial 40,[9, 22, 304],⟨areaIndex (1,2,8),true,(298323/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[45, 12, 302],⟨areaIndex (1,3,4),true,(369369/1000000)⟩⟩, .regular ⟨.polynomial 42,[322, 318, 19],⟨areaIndex (1,3,9),true,(156203/500000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 312, 304],⟨areaIndex (2,3,4),true,(9777/31250)⟩⟩, .regular ⟨.polynomial 45,[313, 24, 298],⟨areaIndex (2,4,9),true,(329789/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(329789/1000000)⟩, ⟨areaIndex (2,3,4),true,(9777/31250)⟩, ⟨areaIndex (1,3,9),true,(156203/500000)⟩,
   ⟨areaIndex (1,3,4),true,(369369/1000000)⟩, ⟨areaIndex (1,2,8),true,(298323/1000000)⟩, ⟨areaIndex (1,2,4),true,(184651/500000)⟩,
   ⟨areaIndex (0,2,8),true,(319141/1000000)⟩, ⟨areaIndex (0,1,9),true,(153293/500000)⟩, ⟨areaIndex (2,3,5),true,(697971/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(706297/1000000)⟩, ⟨areaIndex (0,4,9),true,(88009/250000)⟩, ⟨areaIndex (0,1,8),true,(71189/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 46,[306, 28, 301],⟨areaIndex (3,4,7),true,(284121/1000000)⟩⟩, .regular ⟨.polynomial 56,[16, 300, 299],⟨areaIndex (4,5,9),true,(140331/500000)⟩⟩,
   .regular ⟨.polynomial 47,[303, 301, 26],⟨areaIndex (4,7,9),true,(19337/62500)⟩⟩, .regular ⟨.polynomial 3,[349, 5, 10, 329, 283],⟨areaIndex (0,1,3),true,(226141/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[34, 313, 8, 316, 25],⟨areaIndex (1,2,7),true,(99099/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 317, 13, 320, 38],⟨areaIndex (2,3,7),true,(1753/12500)⟩⟩,
   .regular ⟨.polynomial 48,[14, 34, 0, 311, 25],⟨areaIndex (2,3,8),true,(25381/200000)⟩⟩, .regular ⟨.polynomial 7,[12, 306, 16, 321, 41],⟨areaIndex (1,4,8),true,(78829/500000)⟩⟩,
   .regular ⟨.polynomial 58,[48, 307, 322, 6, 42],⟨areaIndex (4,5,8),true,(23679/250000)⟩⟩, .regular ⟨.polynomial 49,[355, 17, 54, 39, 292],⟨areaIndex (0,2,5),true,(5601/31250)⟩⟩,
   .regular ⟨.polynomial 10,[50, 335, 322, 13, 325, 336, 298],⟨areaIndex (4,5,7),true,(22487/125000)⟩⟩, .regular ⟨.polynomial 11,[323, 60, 320, 337, 50, 336, 299],⟨areaIndex (5,7,8),true,(141187/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(141187/1000000)⟩, ⟨areaIndex (4,5,7),true,(22487/125000)⟩, ⟨areaIndex (0,2,5),true,(5601/31250)⟩,
   ⟨areaIndex (4,5,8),true,(23679/250000)⟩, ⟨areaIndex (1,4,8),true,(78829/500000)⟩, ⟨areaIndex (2,3,8),true,(25381/200000)⟩,
   ⟨areaIndex (2,3,7),true,(1753/12500)⟩, ⟨areaIndex (1,2,7),true,(99099/1000000)⟩, ⟨areaIndex (0,1,3),true,(226141/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(19337/62500)⟩, ⟨areaIndex (4,5,9),true,(140331/500000)⟩, ⟨areaIndex (3,4,7),true,(284121/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 50,[57, 326, 317, 59, 349, 52, 41],⟨areaIndex (0,5,8),true,(2427/15625)⟩⟩, .regular ⟨.polynomial 59,[10, 3, 345, 53, 23, 325, 45],⟨areaIndex (0,4,7),true,(42443/250000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 326, 13, 44, 339, 54, 255],⟨areaIndex (1,4,7),true,(89507/500000)⟩⟩, .regular ⟨.polynomial 52,[62, 320, 329, 60, 21, 322, 256],⟨areaIndex (0,4,8),true,(103901/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[363, 319, 25, 353, 23, 322, 305],⟨areaIndex (1,3,8),true,(118979/1000000)⟩⟩, .regular ⟨.polynomial 14,[343, 349, 62, 338, 363, 39, 53],⟨areaIndex (5,7,9),true,(8783/62500)⟩⟩,
   .regular ⟨.polynomial 60,[360, 4, 333],⟨areaIndex (0,2,4),true,(88943/250000)⟩⟩, .regular ⟨.polynomial 53,[356, 3, 325],⟨areaIndex (0,3,4),true,(289901/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[357, 7, 325],⟨areaIndex (0,3,5),true,(21333/62500)⟩⟩, .regular ⟨.polynomial 16,[16, 346, 15],⟨areaIndex (1,2,3),true,(332339/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 7, 337],⟨areaIndex (1,2,4),true,(371113/1000000)⟩⟩, .regular ⟨.polynomial 61,[18, 50, 332],⟨areaIndex (1,2,8),true,(149273/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(149273/500000)⟩, ⟨areaIndex (1,2,4),true,(371113/1000000)⟩, ⟨areaIndex (1,2,3),true,(332339/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(21333/62500)⟩, ⟨areaIndex (0,3,4),true,(289901/1000000)⟩, ⟨areaIndex (0,2,4),true,(88943/250000)⟩,
   ⟨areaIndex (5,7,9),true,(8783/62500)⟩, ⟨areaIndex (1,3,8),true,(118979/1000000)⟩, ⟨areaIndex (0,4,8),true,(103901/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(89507/500000)⟩, ⟨areaIndex (0,4,7),true,(42443/250000)⟩, ⟨areaIndex (0,5,8),true,(2427/15625)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 21,[17, 338, 330],⟨areaIndex (2,3,4),true,(62581/200000)⟩⟩, .regular ⟨.polynomial 22,[340, 337, 14],⟨areaIndex (2,4,5),true,(45737/125000)⟩⟩,
   .regular ⟨.polynomial 24,[338, 335, 14],⟨areaIndex (2,5,8),true,(327187/1000000)⟩⟩, .regular ⟨.polynomial 25,[339, 335, 9],⟨areaIndex (2,5,9),true,(5102/15625)⟩⟩,
   .regular ⟨.polynomial 62,[19, 327, 326],⟨areaIndex (4,5,9),true,(70179/250000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (0,1,3),false,(710099/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[26],⟨areaIndex (0,3,4),false,(773859/1000000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,9),false,(79263/125000)⟩⟩,
   .regular ⟨.polynomial 27,[32],⟨areaIndex (2,4,5),false,(670211/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,5,9),false,(179821/250000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (4,5,9),false,(10523/15625)⟩⟩, .regular ⟨.polynomial 31,[13],⟨areaIndex (1,2,5),true,(332339/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(332339/1000000)⟩, ⟨areaIndex (4,5,9),false,(10523/15625)⟩, ⟨areaIndex (2,5,9),false,(179821/250000)⟩,
   ⟨areaIndex (2,4,5),false,(670211/1000000)⟩, ⟨areaIndex (2,4,9),false,(79263/125000)⟩, ⟨areaIndex (0,3,4),false,(773859/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(710099/1000000)⟩, ⟨areaIndex (4,5,9),true,(70179/250000)⟩, ⟨areaIndex (2,5,9),true,(5102/15625)⟩,
   ⟨areaIndex (2,5,8),true,(327187/1000000)⟩, ⟨areaIndex (2,4,5),true,(45737/125000)⟩, ⟨areaIndex (2,3,4),true,(62581/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 33,[10],⟨areaIndex (2,3,4),false,(79263/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[329, 345, 369, 379, 374, 30, 340],⟨areaIndex (3,7,8),true,(3927/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 344, 22, 375, 51, 363, 23],⟨areaIndex (1,7,8),true,(26663/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 345, 23, 376, 46, 41, 48],⟨areaIndex (1,8,9),true,(355403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 346, 24, 377, 380, 357, 40],⟨areaIndex (2,8,9),true,(143809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 347, 25, 378, 373, 63, 38],⟨areaIndex (7,8,9),true,(12349/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[330, 36, 367, 37, 53, 48, 379],⟨areaIndex (0,7,8),true,(66641/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[60, 352, 4, 38, 45, 360, 346],⟨areaIndex (3,7,9),true,(2529/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[325, 343, 4, 36, 8, 11, 10],⟨areaIndex (2,5,8),false,(590103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 34, 357, 360, 20, 53],⟨areaIndex (2,3,7),true,(140271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 35, 358, 361, 287, 353],⟨areaIndex (3,5,7),false,(642381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[14, 36, 359, 362, 15, 12],⟨areaIndex (4,7,9),false,(569453/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(569453/1000000)⟩, ⟨areaIndex (3,5,7),false,(642381/1000000)⟩, ⟨areaIndex (2,3,7),true,(140271/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(590103/1000000)⟩, ⟨areaIndex (3,7,9),true,(2529/20000)⟩, ⟨areaIndex (0,7,8),true,(66641/500000)⟩,
   ⟨areaIndex (7,8,9),true,(12349/100000)⟩, ⟨areaIndex (2,8,9),true,(143809/1000000)⟩, ⟨areaIndex (1,8,9),true,(355403/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(26663/250000)⟩, ⟨areaIndex (3,7,8),true,(3927/40000)⟩, ⟨areaIndex (2,3,4),false,(79263/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[16, 347, 7, 362, 335, 333],⟨areaIndex (1,2,8),false,(609903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[17, 348, 8, 363, 26, 58],⟨areaIndex (1,4,8),true,(2469/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[18, 349, 9, 364, 24, 21],⟨areaIndex (4,5,8),true,(47417/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 39, 360, 363, 15, 27],⟨areaIndex (1,2,7),true,(99427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 34, 360, 364, 400, 398, 59],⟨areaIndex (0,1,7),true,(24123/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 41, 15, 358, 61, 7],⟨areaIndex (2,3,8),true,(63489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 12, 353, 355, 401, 1, 61],⟨areaIndex (0,1,8),true,(14243/100000)⟩⟩, .support 55 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [64, 351] ⟨areaIndex (0,4,9),true,(352273/1000000)⟩,
   .regular ⟨.polynomial 34,[17, 357],⟨areaIndex (1,4,9),true,(353251/500000)⟩⟩, .regular ⟨.polynomial 35,[366, 19],⟨areaIndex (2,3,5),true,(27921/40000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 390, 379],⟨areaIndex (0,1,9),true,(61323/200000)⟩⟩, .regular ⟨.polynomial 38,[401, 16, 368],⟨areaIndex (0,2,8),true,(159641/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(159641/500000)⟩, ⟨areaIndex (0,1,9),true,(61323/200000)⟩, ⟨areaIndex (2,3,5),true,(27921/40000)⟩,
   ⟨areaIndex (1,4,9),true,(353251/500000)⟩, ⟨areaIndex (0,4,9),true,(352273/1000000)⟩, ⟨areaIndex (0,1,8),true,(14243/100000)⟩,
   ⟨areaIndex (2,3,8),true,(63489/500000)⟩, ⟨areaIndex (0,1,7),true,(24123/200000)⟩, ⟨areaIndex (1,2,7),true,(99427/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(47417/500000)⟩, ⟨areaIndex (1,4,8),true,(2469/15625)⟩, ⟨areaIndex (1,2,8),false,(609903/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 39,[8, 45, 375],⟨areaIndex (1,2,4),true,(371441/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 22, 370],⟨areaIndex (1,2,8),true,(299079/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[45, 12, 368],⟨areaIndex (1,3,4),true,(73999/200000)⟩⟩, .regular ⟨.polynomial 42,[388, 384, 19],⟨areaIndex (1,3,9),true,(6249/20000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 378, 370],⟨areaIndex (2,3,4),true,(156489/500000)⟩⟩, .regular ⟨.polynomial 45,[379, 24, 364],⟨areaIndex (2,4,9),true,(329809/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[372, 28, 367],⟨areaIndex (3,4,7),true,(11367/40000)⟩⟩, .regular ⟨.polynomial 56,[16, 366, 365],⟨areaIndex (4,5,9),true,(140417/500000)⟩⟩,
   .regular ⟨.polynomial 47,[369, 367, 26],⟨areaIndex (4,7,9),true,(30949/100000)⟩⟩, .regular ⟨.polynomial 3,[415, 5, 10, 395, 349],⟨areaIndex (0,1,3),true,(56541/250000)⟩⟩,
   .regular ⟨.polynomial 57,[34, 379, 8, 382, 25],⟨areaIndex (1,2,7),true,(99511/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 383, 13, 386, 38],⟨areaIndex (2,3,7),true,(140289/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(140289/1000000)⟩, ⟨areaIndex (1,2,7),true,(99511/1000000)⟩, ⟨areaIndex (0,1,3),true,(56541/250000)⟩,
   ⟨areaIndex (4,7,9),true,(30949/100000)⟩, ⟨areaIndex (4,5,9),true,(140417/500000)⟩, ⟨areaIndex (3,4,7),true,(11367/40000)⟩,
   ⟨areaIndex (2,4,9),true,(329809/1000000)⟩, ⟨areaIndex (2,3,4),true,(156489/500000)⟩, ⟨areaIndex (1,3,9),true,(6249/20000)⟩,
   ⟨areaIndex (1,3,4),true,(73999/200000)⟩, ⟨areaIndex (1,2,8),true,(299079/1000000)⟩, ⟨areaIndex (1,2,4),true,(371441/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 48,[14, 34, 0, 377, 25],⟨areaIndex (2,3,8),true,(126989/1000000)⟩⟩, .regular ⟨.polynomial 7,[12, 372, 16, 387, 41],⟨areaIndex (1,4,8),true,(31619/200000)⟩⟩,
   .regular ⟨.polynomial 58,[48, 373, 388, 6, 42],⟨areaIndex (4,5,8),true,(94851/1000000)⟩⟩, .regular ⟨.polynomial 49,[421, 17, 54, 39, 358],⟨areaIndex (0,2,5),true,(563/3125)⟩⟩,
   .regular ⟨.polynomial 10,[50, 401, 388, 13, 391, 402, 364],⟨areaIndex (4,5,7),true,(18003/100000)⟩⟩, .regular ⟨.polynomial 11,[389, 60, 386, 403, 50, 402, 365],⟨areaIndex (5,7,8),true,(70603/500000)⟩⟩,
   .regular ⟨.polynomial 50,[57, 392, 383, 59, 415, 52, 41],⟨areaIndex (0,5,8),true,(77951/500000)⟩⟩, .regular ⟨.polynomial 59,[10, 3, 411, 53, 23, 391, 45],⟨areaIndex (0,4,7),true,(85187/500000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 392, 13, 44, 405, 54, 321],⟨areaIndex (1,4,7),true,(179581/1000000)⟩⟩, .regular ⟨.polynomial 52,[62, 386, 395, 60, 21, 388, 322],⟨areaIndex (0,4,8),true,(20843/200000)⟩⟩,
   .regular ⟨.polynomial 13,[429, 385, 25, 419, 23, 388, 371],⟨areaIndex (1,3,8),true,(119003/1000000)⟩⟩, .regular ⟨.polynomial 14,[409, 415, 62, 404, 429, 39, 53],⟨areaIndex (5,7,9),true,(28167/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(28167/200000)⟩, ⟨areaIndex (1,3,8),true,(119003/1000000)⟩, ⟨areaIndex (0,4,8),true,(20843/200000)⟩,
   ⟨areaIndex (1,4,7),true,(179581/1000000)⟩, ⟨areaIndex (0,4,7),true,(85187/500000)⟩, ⟨areaIndex (0,5,8),true,(77951/500000)⟩,
   ⟨areaIndex (5,7,8),true,(70603/500000)⟩, ⟨areaIndex (4,5,7),true,(18003/100000)⟩, ⟨areaIndex (0,2,5),true,(563/3125)⟩,
   ⟨areaIndex (4,5,8),true,(94851/1000000)⟩, ⟨areaIndex (1,4,8),true,(31619/200000)⟩, ⟨areaIndex (2,3,8),true,(126989/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 60,[426, 4, 399],⟨areaIndex (0,2,4),true,(178187/500000)⟩⟩, .regular ⟨.polynomial 53,[422, 3, 391],⟨areaIndex (0,3,4),true,(58043/200000)⟩⟩,
   .regular ⟨.polynomial 54,[423, 7, 391],⟨areaIndex (0,3,5),true,(170951/500000)⟩⟩, .regular ⟨.polynomial 16,[16, 412, 15],⟨areaIndex (1,2,3),true,(208/625)⟩⟩,
   .regular ⟨.polynomial 17,[17, 7, 403],⟨areaIndex (1,2,4),true,(93023/250000)⟩⟩, .regular ⟨.polynomial 61,[18, 50, 398],⟨areaIndex (1,2,8),true,(299163/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 404, 396],⟨areaIndex (2,3,4),true,(312989/1000000)⟩⟩, .regular ⟨.polynomial 22,[406, 403, 14],⟨areaIndex (2,4,5),true,(36603/100000)⟩⟩,
   .regular ⟨.polynomial 24,[404, 401, 14],⟨areaIndex (2,5,8),true,(163603/500000)⟩⟩, .regular ⟨.polynomial 25,[405, 401, 9],⟨areaIndex (2,5,9),true,(65367/200000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 393, 392],⟨areaIndex (4,5,9),true,(280851/1000000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (0,1,3),false,(141957/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(141957/200000)⟩, ⟨areaIndex (4,5,9),true,(280851/1000000)⟩, ⟨areaIndex (2,5,9),true,(65367/200000)⟩,
   ⟨areaIndex (2,5,8),true,(163603/500000)⟩, ⟨areaIndex (2,4,5),true,(36603/100000)⟩, ⟨areaIndex (2,3,4),true,(312989/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(299163/1000000)⟩, ⟨areaIndex (1,2,4),true,(93023/250000)⟩, ⟨areaIndex (1,2,3),true,(208/625)⟩,
   ⟨areaIndex (0,3,5),true,(170951/500000)⟩, ⟨areaIndex (0,3,4),true,(58043/200000)⟩, ⟨areaIndex (0,2,4),true,(178187/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 26,[26],⟨areaIndex (0,3,4),false,(193459/250000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,9),false,(63397/100000)⟩⟩,
   .regular ⟨.polynomial 27,[32],⟨areaIndex (2,4,5),false,(670191/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,5,9),false,(719149/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (4,5,9),false,(134633/200000)⟩⟩, .regular ⟨.polynomial 31,[13],⟨areaIndex (1,2,5),true,(208/625)⟩⟩,
   .regular ⟨.polynomial 33,[10],⟨areaIndex (2,3,4),false,(63397/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[395, 411, 435, 445, 440, 30, 406],⟨areaIndex (3,7,8),true,(24547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 410, 22, 441, 51, 429, 23],⟨areaIndex (1,7,8),true,(26681/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 411, 23, 442, 46, 41, 48],⟨areaIndex (1,8,9),true,(355459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 412, 24, 443, 446, 423, 40],⟨areaIndex (2,8,9),true,(143813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 413, 25, 444, 439, 63, 38],⟨areaIndex (7,8,9),true,(61761/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(61761/500000)⟩, ⟨areaIndex (2,8,9),true,(143813/1000000)⟩, ⟨areaIndex (1,8,9),true,(355459/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(26681/250000)⟩, ⟨areaIndex (3,7,8),true,(24547/250000)⟩, ⟨areaIndex (2,3,4),false,(63397/100000)⟩,
   ⟨areaIndex (1,2,5),true,(208/625)⟩, ⟨areaIndex (4,5,9),false,(134633/200000)⟩, ⟨areaIndex (2,5,9),false,(719149/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(670191/1000000)⟩, ⟨areaIndex (2,4,9),false,(63397/100000)⟩, ⟨areaIndex (0,3,4),false,(193459/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[396, 36, 433, 37, 53, 48, 445],⟨areaIndex (0,7,8),true,(26663/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[60, 418, 4, 38, 45, 426, 412],⟨areaIndex (3,7,9),true,(63231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[391, 409, 4, 36, 8, 11, 10],⟨areaIndex (2,5,8),false,(589977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 34, 423, 426, 20, 53],⟨areaIndex (2,3,7),true,(70147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 35, 424, 427, 353, 419],⟨areaIndex (3,5,7),false,(642373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[14, 36, 425, 428, 15, 12],⟨areaIndex (4,7,9),false,(71153/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[16, 413, 7, 428, 401, 399],⟨areaIndex (1,2,8),false,(152467/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[17, 414, 8, 429, 26, 58],⟨areaIndex (1,4,8),true,(158223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[18, 415, 9, 430, 24, 21],⟨areaIndex (4,5,8),true,(94893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 39, 426, 429, 15, 27],⟨areaIndex (1,2,7),true,(49809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 34, 426, 430, 466, 464, 59],⟨areaIndex (0,1,7),true,(7539/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 41, 15, 424, 61, 7],⟨areaIndex (2,3,8),true,(25401/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(25401/200000)⟩, ⟨areaIndex (0,1,7),true,(7539/62500)⟩, ⟨areaIndex (1,2,7),true,(49809/500000)⟩,
   ⟨areaIndex (4,5,8),true,(94893/1000000)⟩, ⟨areaIndex (1,4,8),true,(158223/1000000)⟩, ⟨areaIndex (1,2,8),false,(152467/250000)⟩,
   ⟨areaIndex (4,7,9),false,(71153/125000)⟩, ⟨areaIndex (3,5,7),false,(642373/1000000)⟩, ⟨areaIndex (2,3,7),true,(70147/500000)⟩,
   ⟨areaIndex (2,5,8),false,(589977/1000000)⟩, ⟨areaIndex (3,7,9),true,(63231/500000)⟩, ⟨areaIndex (0,7,8),true,(26663/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 12, 419, 421, 467, 1, 61],⟨areaIndex (0,1,8),true,(142451/1000000)⟩⟩, .support 55 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [64, 417] ⟨areaIndex (0,4,9),true,(2819/8000)⟩,
   .regular ⟨.polynomial 34,[17, 423],⟨areaIndex (1,4,9),true,(353287/500000)⟩⟩, .regular ⟨.polynomial 35,[432, 19],⟨areaIndex (2,3,5),true,(349019/500000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 456, 445],⟨areaIndex (0,1,9),true,(4791/15625)⟩⟩, .regular ⟨.polynomial 38,[467, 16, 434],⟨areaIndex (0,2,8),true,(63863/200000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 45, 441],⟨areaIndex (1,2,4),true,(372199/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 22, 436],⟨areaIndex (1,2,8),true,(149671/500000)⟩⟩,
   .regular ⟨.polynomial 41,[45, 12, 434],⟨areaIndex (1,3,4),true,(185113/500000)⟩⟩, .regular ⟨.polynomial 42,[454, 450, 19],⟨areaIndex (1,3,9),true,(156231/500000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 444, 436],⟨areaIndex (2,3,4),true,(62601/200000)⟩⟩, .regular ⟨.polynomial 45,[445, 24, 430],⟨areaIndex (2,4,9),true,(329813/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(329813/1000000)⟩, ⟨areaIndex (2,3,4),true,(62601/200000)⟩, ⟨areaIndex (1,3,9),true,(156231/500000)⟩,
   ⟨areaIndex (1,3,4),true,(185113/500000)⟩, ⟨areaIndex (1,2,8),true,(149671/500000)⟩, ⟨areaIndex (1,2,4),true,(372199/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(63863/200000)⟩, ⟨areaIndex (0,1,9),true,(4791/15625)⟩, ⟨areaIndex (2,3,5),true,(349019/500000)⟩,
   ⟨areaIndex (1,4,9),true,(353287/500000)⟩, ⟨areaIndex (0,4,9),true,(2819/8000)⟩, ⟨areaIndex (0,1,8),true,(142451/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 46,[438, 28, 433],⟨areaIndex (3,4,7),true,(71047/250000)⟩⟩, .regular ⟨.polynomial 56,[16, 432, 431],⟨areaIndex (4,5,9),true,(280893/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[435, 433, 26],⟨areaIndex (4,7,9),true,(154761/500000)⟩⟩, .regular ⟨.polynomial 3,[481, 5, 10, 461, 415],⟨areaIndex (0,1,3),true,(226171/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[34, 445, 8, 448, 25],⟨areaIndex (1,2,7),true,(49823/500000)⟩⟩, .regular ⟨.polynomial 5,[6, 449, 13, 452, 38],⟨areaIndex (2,3,7),true,(70149/500000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 34, 0, 443, 25],⟨areaIndex (2,3,8),true,(3969/31250)⟩⟩, .regular ⟨.polynomial 7,[12, 438, 16, 453, 41],⟨areaIndex (1,4,8),true,(633/4000)⟩⟩,
   .regular ⟨.polynomial 58,[48, 439, 454, 6, 42],⟨areaIndex (4,5,8),true,(949/10000)⟩⟩, .regular ⟨.polynomial 49,[487, 17, 54, 39, 424],⟨areaIndex (0,2,5),true,(90257/500000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 467, 454, 13, 457, 468, 430],⟨areaIndex (4,5,7),true,(180079/1000000)⟩⟩, .regular ⟨.polynomial 11,[455, 60, 452, 469, 50, 468, 431],⟨areaIndex (5,7,8),true,(141211/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(141211/1000000)⟩, ⟨areaIndex (4,5,7),true,(180079/1000000)⟩, ⟨areaIndex (0,2,5),true,(90257/500000)⟩,
   ⟨areaIndex (4,5,8),true,(949/10000)⟩, ⟨areaIndex (1,4,8),true,(633/4000)⟩, ⟨areaIndex (2,3,8),true,(3969/31250)⟩,
   ⟨areaIndex (2,3,7),true,(70149/500000)⟩, ⟨areaIndex (1,2,7),true,(49823/500000)⟩, ⟨areaIndex (0,1,3),true,(226171/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(154761/500000)⟩, ⟨areaIndex (4,5,9),true,(280893/1000000)⟩, ⟨areaIndex (3,4,7),true,(71047/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 50,[57, 458, 449, 59, 481, 52, 41],⟨areaIndex (0,5,8),true,(156127/1000000)⟩⟩, .regular ⟨.polynomial 59,[10, 3, 477, 53, 23, 457, 45],⟨areaIndex (0,4,7),true,(170597/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 458, 13, 44, 471, 54, 387],⟨areaIndex (1,4,7),true,(179767/1000000)⟩⟩, .regular ⟨.polynomial 52,[62, 452, 461, 60, 21, 454, 388],⟨areaIndex (0,4,8),true,(104339/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[495, 451, 25, 485, 23, 454, 437],⟨areaIndex (1,3,8),true,(29753/250000)⟩⟩, .regular ⟨.polynomial 14,[475, 481, 62, 470, 495, 39, 53],⟨areaIndex (5,7,9),true,(70487/500000)⟩⟩,
   .regular ⟨.polynomial 60,[492, 4, 465],⟨areaIndex (0,2,4),true,(356597/1000000)⟩⟩, .regular ⟨.polynomial 53,[488, 3, 457],⟨areaIndex (0,3,4),true,(290339/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[489, 7, 457],⟨areaIndex (0,3,5),true,(342127/1000000)⟩⟩, .regular ⟨.polynomial 16,[16, 478, 15],⟨areaIndex (1,2,3),true,(20809/62500)⟩⟩,
   .regular ⟨.polynomial 17,[17, 7, 469],⟨areaIndex (1,2,4),true,(372413/1000000)⟩⟩, .regular ⟨.polynomial 61,[18, 50, 464],⟨areaIndex (1,2,8),true,(29937/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(29937/100000)⟩, ⟨areaIndex (1,2,4),true,(372413/1000000)⟩, ⟨areaIndex (1,2,3),true,(20809/62500)⟩,
   ⟨areaIndex (0,3,5),true,(342127/1000000)⟩, ⟨areaIndex (0,3,4),true,(290339/1000000)⟩, ⟨areaIndex (0,2,4),true,(356597/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(70487/500000)⟩, ⟨areaIndex (1,3,8),true,(29753/250000)⟩, ⟨areaIndex (0,4,8),true,(104339/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(179767/1000000)⟩, ⟨areaIndex (0,4,7),true,(170597/1000000)⟩, ⟨areaIndex (0,5,8),true,(156127/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 21,[17, 470, 462],⟨areaIndex (2,3,4),true,(19563/62500)⟩⟩, .regular ⟨.polynomial 22,[472, 469, 14],⟨areaIndex (2,4,5),true,(366079/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[470, 467, 14],⟨areaIndex (2,5,8),true,(327211/1000000)⟩⟩, .regular ⟨.polynomial 25,[471, 467, 9],⟨areaIndex (2,5,9),true,(163487/500000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 459, 458],⟨areaIndex (4,5,9),true,(2809/10000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (0,1,3),false,(709661/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[26],⟨areaIndex (0,3,4),false,(773829/1000000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,9),false,(633921/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[32],⟨areaIndex (2,4,5),false,(670187/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,5,9),false,(7191/10000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (4,5,9),false,(336513/500000)⟩⟩, .regular ⟨.polynomial 31,[13],⟨areaIndex (1,2,5),true,(20809/62500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(20809/62500)⟩, ⟨areaIndex (4,5,9),false,(336513/500000)⟩, ⟨areaIndex (2,5,9),false,(7191/10000)⟩,
   ⟨areaIndex (2,4,5),false,(670187/1000000)⟩, ⟨areaIndex (2,4,9),false,(633921/1000000)⟩, ⟨areaIndex (0,3,4),false,(773829/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(709661/1000000)⟩, ⟨areaIndex (4,5,9),true,(2809/10000)⟩, ⟨areaIndex (2,5,9),true,(163487/500000)⟩,
   ⟨areaIndex (2,5,8),true,(327211/1000000)⟩, ⟨areaIndex (2,4,5),true,(366079/1000000)⟩, ⟨areaIndex (2,3,4),true,(19563/62500)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 33,[10],⟨areaIndex (2,3,4),false,(633921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[461, 477, 501, 511, 506, 30, 472],⟨areaIndex (3,7,8),true,(98191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 476, 22, 507, 51, 495, 23],⟨areaIndex (1,7,8),true,(106747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 477, 23, 508, 46, 41, 48],⟨areaIndex (1,8,9),true,(355477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[9, 478, 24, 509, 512, 489, 40],⟨areaIndex (2,8,9),true,(71907/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 479, 25, 510, 505, 63, 38],⟨areaIndex (7,8,9),true,(123533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[462, 36, 499, 37, 53, 48, 511],⟨areaIndex (0,7,8),true,(33331/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[60, 484, 4, 38, 45, 492, 478],⟨areaIndex (3,7,9),true,(63233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[457, 475, 4, 36, 8, 11, 10],⟨areaIndex (2,5,8),false,(117987/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 34, 489, 492, 20, 53],⟨areaIndex (2,3,7),true,(1403/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 35, 490, 493, 419, 485],⟨areaIndex (3,5,7),false,(642371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[14, 36, 491, 494, 15, 12],⟨areaIndex (4,7,9),false,(4553/8000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(4553/8000)⟩, ⟨areaIndex (3,5,7),false,(642371/1000000)⟩, ⟨areaIndex (2,3,7),true,(1403/10000)⟩,
   ⟨areaIndex (2,5,8),false,(117987/200000)⟩, ⟨areaIndex (3,7,9),true,(63233/500000)⟩, ⟨areaIndex (0,7,8),true,(33331/250000)⟩,
   ⟨areaIndex (7,8,9),true,(123533/1000000)⟩, ⟨areaIndex (2,8,9),true,(71907/500000)⟩, ⟨areaIndex (1,8,9),true,(355477/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(106747/1000000)⟩, ⟨areaIndex (3,7,8),true,(98191/1000000)⟩, ⟨areaIndex (2,3,4),false,(633921/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[16, 479, 7, 494, 467, 465],⟨areaIndex (1,2,8),false,(9529/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[17, 480, 8, 495, 26, 58],⟨areaIndex (1,4,8),true,(158293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[18, 481, 9, 496, 24, 21],⟨areaIndex (4,5,8),true,(18983/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 39, 492, 495, 15, 27],⟨areaIndex (1,2,7),true,(623/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 34, 492, 496, 532, 530, 59],⟨areaIndex (0,1,7),true,(120627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 41, 15, 490, 61, 7],⟨areaIndex (2,3,8),true,(31753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[6, 12, 485, 487, 533, 1, 61],⟨areaIndex (0,1,8),true,(142459/1000000)⟩⟩, .support 55 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [64, 483] ⟨areaIndex (0,4,9),true,(352411/1000000)⟩,
   .regular ⟨.polynomial 34,[17, 489],⟨areaIndex (1,4,9),true,(706597/1000000)⟩⟩, .regular ⟨.polynomial 35,[498, 19],⟨areaIndex (2,3,5),true,(698041/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 522, 511],⟨areaIndex (0,1,9),true,(306627/1000000)⟩⟩, .regular ⟨.polynomial 38,[533, 16, 500],⟨areaIndex (0,2,8),true,(79831/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(79831/250000)⟩, ⟨areaIndex (0,1,9),true,(306627/1000000)⟩, ⟨areaIndex (2,3,5),true,(698041/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(706597/1000000)⟩, ⟨areaIndex (0,4,9),true,(352411/1000000)⟩, ⟨areaIndex (0,1,8),true,(142459/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(31753/250000)⟩, ⟨areaIndex (0,1,7),true,(120627/1000000)⟩, ⟨areaIndex (1,2,7),true,(623/6250)⟩,
   ⟨areaIndex (4,5,8),true,(18983/200000)⟩, ⟨areaIndex (1,4,8),true,(158293/1000000)⟩, ⟨areaIndex (1,2,8),false,(9529/15625)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 39,[8, 45, 507],⟨areaIndex (1,2,4),true,(372447/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 22, 502],⟨areaIndex (1,2,8),true,(299427/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[45, 12, 500],⟨areaIndex (1,3,4),true,(74061/200000)⟩⟩, .regular ⟨.polynomial 42,[520, 516, 19],⟨areaIndex (1,3,9),true,(156233/500000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 510, 502],⟨areaIndex (2,3,4),true,(78253/250000)⟩⟩, .regular ⟨.polynomial 45,[511, 24, 496],⟨areaIndex (2,4,9),true,(164907/500000)⟩⟩,
   .regular ⟨.polynomial 46,[504, 28, 499],⟨areaIndex (3,4,7),true,(284191/1000000)⟩⟩, .regular ⟨.polynomial 56,[16, 498, 497],⟨areaIndex (4,5,9),true,(56183/200000)⟩⟩,
   .regular ⟨.polynomial 47,[501, 499, 26],⟨areaIndex (4,7,9),true,(309533/1000000)⟩⟩, .regular ⟨.polynomial 3,[547, 5, 10, 527, 481],⟨areaIndex (0,1,3),true,(226173/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[34, 511, 8, 514, 25],⟨areaIndex (1,2,7),true,(99689/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 515, 13, 518, 38],⟨areaIndex (2,3,7),true,(140301/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(140301/1000000)⟩, ⟨areaIndex (1,2,7),true,(99689/1000000)⟩, ⟨areaIndex (0,1,3),true,(226173/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(309533/1000000)⟩, ⟨areaIndex (4,5,9),true,(56183/200000)⟩, ⟨areaIndex (3,4,7),true,(284191/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(164907/500000)⟩, ⟨areaIndex (2,3,4),true,(78253/250000)⟩, ⟨areaIndex (1,3,9),true,(156233/500000)⟩,
   ⟨areaIndex (1,3,4),true,(74061/200000)⟩, ⟨areaIndex (1,2,8),true,(299427/1000000)⟩, ⟨areaIndex (1,2,4),true,(372447/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 7,[11, 503, 15, 518, 40],⟨areaIndex (1,4,8),true,(79151/500000)⟩⟩, .regular ⟨.polynomial 58,[47, 504, 519, 5, 41],⟨areaIndex (4,5,8),true,(94917/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[552, 16, 53, 38, 489],⟨areaIndex (0,2,5),true,(180639/1000000)⟩⟩, .regular ⟨.polynomial 10,[49, 532, 519, 12, 522, 533, 495],⟨areaIndex (4,5,7),true,(2814/15625)⟩⟩,
   .regular ⟨.polynomial 11,[520, 59, 517, 534, 49, 533, 496],⟨areaIndex (5,7,8),true,(141213/1000000)⟩⟩, .regular ⟨.polynomial 50,[56, 523, 514, 58, 546, 51, 40],⟨areaIndex (0,5,8),true,(39053/250000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 3, 542, 52, 22, 522, 44],⟨areaIndex (0,4,7),true,(42669/250000)⟩⟩, .regular ⟨.polynomial 51,[16, 523, 12, 43, 536, 53, 452],⟨areaIndex (1,4,7),true,(179827/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[61, 517, 526, 59, 20, 519, 453],⟨areaIndex (0,4,8),true,(52193/500000)⟩⟩, .regular ⟨.polynomial 13,[560, 516, 24, 550, 22, 519, 502],⟨areaIndex (1,3,8),true,(23803/200000)⟩⟩,
   .regular ⟨.polynomial 14,[540, 546, 61, 535, 560, 38, 52],⟨areaIndex (5,7,9),true,(35257/250000)⟩⟩, .regular ⟨.polynomial 60,[557, 4, 530],⟨areaIndex (0,2,4),true,(89169/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(89169/250000)⟩, ⟨areaIndex (5,7,9),true,(35257/250000)⟩, ⟨areaIndex (1,3,8),true,(23803/200000)⟩,
   ⟨areaIndex (0,4,8),true,(52193/500000)⟩, ⟨areaIndex (1,4,7),true,(179827/1000000)⟩, ⟨areaIndex (0,4,7),true,(42669/250000)⟩,
   ⟨areaIndex (0,5,8),true,(39053/250000)⟩, ⟨areaIndex (5,7,8),true,(141213/1000000)⟩, ⟨areaIndex (4,5,7),true,(2814/15625)⟩,
   ⟨areaIndex (0,2,5),true,(180639/1000000)⟩, ⟨areaIndex (4,5,8),true,(94917/1000000)⟩, ⟨areaIndex (1,4,8),true,(79151/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 53,[553, 3, 522],⟨areaIndex (0,3,4),true,(145193/500000)⟩⟩, .regular ⟨.polynomial 54,[554, 7, 522],⟨areaIndex (0,3,5),true,(85553/250000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 543, 14],⟨areaIndex (1,2,3),true,(33299/100000)⟩⟩, .regular ⟨.polynomial 17,[16, 7, 534],⟨areaIndex (1,2,4),true,(93129/250000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 49, 529],⟨areaIndex (1,2,8),true,(74859/250000)⟩⟩, .regular ⟨.polynomial 22,[536, 533, 13],⟨areaIndex (2,4,5),true,(22881/62500)⟩⟩,
   .regular ⟨.polynomial 24,[534, 531, 13],⟨areaIndex (2,5,8),true,(327213/1000000)⟩⟩, .regular ⟨.polynomial 25,[535, 531, 8],⟨areaIndex (2,5,9),true,(81757/250000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 523, 522],⟨areaIndex (4,5,9),true,(280917/1000000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (0,1,3),false,(354807/500000)⟩⟩,
   .regular ⟨.polynomial 26,[24],⟨areaIndex (0,3,4),false,(773827/1000000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,9),false,(39619/62500)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(39619/62500)⟩, ⟨areaIndex (0,3,4),false,(773827/1000000)⟩, ⟨areaIndex (0,1,3),false,(354807/500000)⟩,
   ⟨areaIndex (4,5,9),true,(280917/1000000)⟩, ⟨areaIndex (2,5,9),true,(81757/250000)⟩, ⟨areaIndex (2,5,8),true,(327213/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(22881/62500)⟩, ⟨areaIndex (1,2,8),true,(74859/250000)⟩, ⟨areaIndex (1,2,4),true,(93129/250000)⟩,
   ⟨areaIndex (1,2,3),true,(33299/100000)⟩, ⟨areaIndex (0,3,5),true,(85553/250000)⟩, ⟨areaIndex (0,3,4),true,(145193/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 27,[30],⟨areaIndex (2,4,5),false,(335093/500000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,5,9),false,(719083/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (4,5,9),false,(168243/250000)⟩⟩, .regular ⟨.polynomial 31,[12],⟨areaIndex (1,2,5),true,(33299/100000)⟩⟩,
   .regular ⟨.polynomial 33,[10],⟨areaIndex (2,3,4),false,(39619/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[525, 541, 565, 575, 570, 47, 536],⟨areaIndex (3,7,8),true,(6137/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 540, 21, 571, 49, 559, 22],⟨areaIndex (1,7,8),true,(21351/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 541, 22, 572, 44, 39, 46],⟨areaIndex (1,8,9),true,(355483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[9, 542, 23, 573, 568, 60, 35],⟨areaIndex (7,8,9),true,(123537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[525, 33, 562, 34, 50, 45, 574],⟨areaIndex (0,7,8),true,(133327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[57, 547, 3, 35, 42, 555, 541],⟨areaIndex (3,7,9),true,(126467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[520, 538, 3, 34, 7, 10, 9],⟨areaIndex (2,5,8),false,(589921/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(589921/1000000)⟩, ⟨areaIndex (3,7,9),true,(126467/1000000)⟩, ⟨areaIndex (0,7,8),true,(133327/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(123537/1000000)⟩, ⟨areaIndex (1,8,9),true,(355483/1000000)⟩, ⟨areaIndex (1,7,8),true,(21351/200000)⟩,
   ⟨areaIndex (3,7,8),true,(6137/62500)⟩, ⟨areaIndex (2,3,4),false,(39619/62500)⟩, ⟨areaIndex (1,2,5),true,(33299/100000)⟩,
   ⟨areaIndex (4,5,9),false,(168243/250000)⟩, ⟨areaIndex (2,5,9),false,(719083/1000000)⟩, ⟨areaIndex (2,4,5),false,(335093/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 32, 552, 555, 11],⟨areaIndex (4,5,7),false,(242093/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[12, 33, 553, 556, 13, 10],⟨areaIndex (4,7,9),false,(569087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[14, 541, 69, 556, 22, 53],⟨areaIndex (1,4,8),true,(39579/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[15, 542, 70, 557, 21, 18],⟨areaIndex (4,5,8),true,(94923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 35, 553, 556, 12, 23],⟨areaIndex (1,2,7),true,(997/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[15, 30, 553, 557, 593, 591, 54],⟨areaIndex (0,1,7),true,(30157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[4, 9, 545, 547, 593, 0, 55],⟨areaIndex (0,1,8),true,(142461/1000000)⟩⟩, .support 55 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [58, 543] ⟨areaIndex (0,4,9),true,(176211/500000)⟩,
   .regular ⟨.polynomial 34,[13, 549],⟨areaIndex (1,4,9),true,(141321/200000)⟩⟩, .regular ⟨.polynomial 35,[558, 15],⟨areaIndex (2,3,5),true,(349021/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 582, 571],⟨areaIndex (0,1,9),true,(76657/250000)⟩⟩, .regular ⟨.polynomial 38,[593, 13, 560],⟨areaIndex (0,2,8),true,(319327/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(319327/1000000)⟩, ⟨areaIndex (0,1,9),true,(76657/250000)⟩, ⟨areaIndex (2,3,5),true,(349021/500000)⟩,
   ⟨areaIndex (1,4,9),true,(141321/200000)⟩, ⟨areaIndex (0,4,9),true,(176211/500000)⟩, ⟨areaIndex (0,1,8),true,(142461/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(30157/250000)⟩, ⟨areaIndex (1,2,7),true,(997/10000)⟩, ⟨areaIndex (4,5,8),true,(94923/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(39579/250000)⟩, ⟨areaIndex (4,7,9),false,(569087/1000000)⟩, ⟨areaIndex (4,5,7),false,(242093/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 39,[7, 40, 567],⟨areaIndex (1,2,4),true,(372527/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 18, 562],⟨areaIndex (1,2,8),true,(59891/200000)⟩⟩,
   .regular ⟨.polynomial 41,[40, 11, 560],⟨areaIndex (1,3,4),true,(370331/1000000)⟩⟩, .regular ⟨.polynomial 42,[580, 576, 16],⟨areaIndex (1,3,9),true,(312467/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[562, 22, 557],⟨areaIndex (3,4,7),true,(8881/31250)⟩⟩, .regular ⟨.polynomial 56,[13, 556, 555],⟨areaIndex (4,5,9),true,(280923/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[559, 557, 21],⟨areaIndex (4,7,9),true,(309537/1000000)⟩⟩, .regular ⟨.polynomial 3,[605, 3, 8, 585, 539],⟨areaIndex (0,1,3),true,(113087/500000)⟩⟩,
   .regular ⟨.polynomial 57,[28, 569, 6, 572, 20],⟨areaIndex (1,2,7),true,(99703/1000000)⟩⟩, .regular ⟨.polynomial 48,[11, 27, 57, 566, 82],⟨areaIndex (2,3,8),true,(63507/500000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 561, 13, 576, 34],⟨areaIndex (1,4,8),true,(158319/1000000)⟩⟩, .regular ⟨.polynomial 58,[41, 562, 577, 5, 35],⟨areaIndex (4,5,8),true,(23731/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(23731/250000)⟩, ⟨areaIndex (1,4,8),true,(158319/1000000)⟩, ⟨areaIndex (2,3,8),true,(63507/500000)⟩,
   ⟨areaIndex (1,2,7),true,(99703/1000000)⟩, ⟨areaIndex (0,1,3),true,(113087/500000)⟩, ⟨areaIndex (4,7,9),true,(309537/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(280923/1000000)⟩, ⟨areaIndex (3,4,7),true,(8881/31250)⟩, ⟨areaIndex (1,3,9),true,(312467/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(370331/1000000)⟩, ⟨areaIndex (1,2,8),true,(59891/200000)⟩, ⟨areaIndex (1,2,4),true,(372527/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 49,[610, 14, 46, 32, 547],⟨areaIndex (0,2,5),true,(45171/250000)⟩⟩, .regular ⟨.polynomial 10,[43, 590, 577, 10, 580, 591, 553],⟨areaIndex (4,5,7),true,(90051/500000)⟩⟩,
   .regular ⟨.polynomial 11,[578, 52, 575, 592, 43, 591, 554],⟨areaIndex (5,7,8),true,(70607/500000)⟩⟩, .regular ⟨.polynomial 50,[49, 581, 572, 51, 604, 45, 34],⟨areaIndex (0,5,8),true,(156243/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 3, 600, 46, 20, 580, 38],⟨areaIndex (0,4,7),true,(10669/62500)⟩⟩, .regular ⟨.polynomial 51,[14, 581, 12, 37, 594, 47, 510],⟨areaIndex (1,4,7),true,(89923/500000)⟩⟩,
   .regular ⟨.polynomial 52,[54, 575, 584, 52, 18, 577, 511],⟨areaIndex (0,4,8),true,(104403/1000000)⟩⟩, .regular ⟨.polynomial 13,[618, 574, 22, 608, 20, 577, 560],⟨areaIndex (1,3,8),true,(14877/125000)⟩⟩,
   .regular ⟨.polynomial 14,[598, 604, 54, 593, 618, 33, 46],⟨areaIndex (5,7,9),true,(141049/1000000)⟩⟩, .regular ⟨.polynomial 60,[615, 4, 588],⟨areaIndex (0,2,4),true,(11147/31250)⟩⟩,
   .regular ⟨.polynomial 53,[611, 3, 580],⟨areaIndex (0,3,4),true,(290403/1000000)⟩⟩, .regular ⟨.polynomial 54,[612, 7, 580],⟨areaIndex (0,3,5),true,(342243/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(342243/1000000)⟩, ⟨areaIndex (0,3,4),true,(290403/1000000)⟩, ⟨areaIndex (0,2,4),true,(11147/31250)⟩,
   ⟨areaIndex (5,7,9),true,(141049/1000000)⟩, ⟨areaIndex (1,3,8),true,(14877/125000)⟩, ⟨areaIndex (0,4,8),true,(104403/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(89923/500000)⟩, ⟨areaIndex (0,4,7),true,(10669/62500)⟩, ⟨areaIndex (0,5,8),true,(156243/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(70607/500000)⟩, ⟨areaIndex (4,5,7),true,(90051/500000)⟩, ⟨areaIndex (0,2,5),true,(45171/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 16,[15, 601, 72],⟨areaIndex (1,2,3),true,(83251/250000)⟩⟩, .regular ⟨.polynomial 17,[16, 7, 592],⟨areaIndex (1,2,4),true,(372549/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 43, 587],⟨areaIndex (1,2,8),true,(149729/500000)⟩⟩, .regular ⟨.polynomial 21,[17, 593, 585],⟨areaIndex (2,3,4),true,(156507/500000)⟩⟩,
   .regular ⟨.polynomial 22,[595, 592, 14],⟨areaIndex (2,4,5),true,(183051/500000)⟩⟩, .regular ⟨.polynomial 24,[593, 590, 14],⟨areaIndex (2,5,8),true,(163607/500000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 581, 580],⟨areaIndex (4,5,9),true,(70231/250000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (0,1,3),false,(709597/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[24],⟨areaIndex (0,3,4),false,(386913/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(316949/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,5,9),false,(179769/250000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (1,2,5),true,(83251/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(83251/250000)⟩, ⟨areaIndex (2,5,9),false,(179769/250000)⟩, ⟨areaIndex (2,4,9),false,(316949/500000)⟩,
   ⟨areaIndex (0,3,4),false,(386913/500000)⟩, ⟨areaIndex (0,1,3),false,(709597/1000000)⟩, ⟨areaIndex (4,5,9),true,(70231/250000)⟩,
   ⟨areaIndex (2,5,8),true,(163607/500000)⟩, ⟨areaIndex (2,4,5),true,(183051/500000)⟩, ⟨areaIndex (2,3,4),true,(156507/500000)⟩,
   ⟨areaIndex (1,2,8),true,(149729/500000)⟩, ⟨areaIndex (1,2,4),true,(372549/1000000)⟩, ⟨areaIndex (1,2,3),true,(83251/250000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 32,[38],⟨areaIndex (3,4,5),false,(150979/500000)⟩⟩, .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(316949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[582, 598, 622, 632, 14, 40, 594],⟨areaIndex (3,5,7),true,(352623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[6, 597, 20, 628, 45, 616, 21],⟨areaIndex (1,7,8),true,(106757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[7, 598, 21, 629, 41, 36, 43],⟨areaIndex (1,8,9),true,(71097/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 599, 22, 630, 625, 54, 34],⟨areaIndex (7,8,9),true,(123539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[582, 90, 619, 33, 47, 42, 631],⟨areaIndex (0,7,8),true,(8333/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[576, 594, 2, 32, 7, 66, 8],⟨areaIndex (2,5,8),false,(147479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[537, 5, 608, 92, 8, 622],⟨areaIndex (1,5,7),true,(95881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[538, 602, 15, 35, 575, 541],⟨areaIndex (3,8,9),false,(464187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[12, 597, 125, 612, 20, 49],⟨areaIndex (1,4,8),true,(39581/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[13, 598, 126, 613, 18, 16],⟨areaIndex (4,5,8),true,(47463/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(47463/500000)⟩, ⟨areaIndex (1,4,8),true,(39581/250000)⟩, ⟨areaIndex (3,8,9),false,(464187/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(95881/500000)⟩, ⟨areaIndex (2,5,8),false,(147479/250000)⟩, ⟨areaIndex (0,7,8),true,(8333/62500)⟩,
   ⟨areaIndex (7,8,9),true,(123539/1000000)⟩, ⟨areaIndex (1,8,9),true,(71097/200000)⟩, ⟨areaIndex (1,7,8),true,(106757/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(352623/1000000)⟩, ⟨areaIndex (2,3,4),false,(316949/500000)⟩, ⟨areaIndex (3,4,5),false,(150979/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 33, 609, 612, 12, 21],⟨areaIndex (1,2,7),true,(99707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,9, false⟩,[5, 34, 610, 613, 14, 599],⟨areaIndex (5,7,9),false,(477691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[15, 29, 610, 614, 650, 648, 51],⟨areaIndex (0,1,7),true,(120629/1000000)⟩⟩, .support 55 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [54, 599] ⟨areaIndex (0,4,9),true,(176213/500000)⟩,
   .regular ⟨.polynomial 34,[12, 605],⟨areaIndex (1,4,9),true,(706607/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 637, 626],⟨areaIndex (0,1,9),true,(306629/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[648, 11, 615],⟨areaIndex (0,2,8),true,(9979/31250)⟩⟩, .regular ⟨.polynomial 40,[6, 15, 616],⟨areaIndex (1,2,8),true,(37433/125000)⟩⟩,
   .regular ⟨.polynomial 41,[36, 9, 614],⟨areaIndex (1,3,4),true,(18517/50000)⟩⟩, .regular ⟨.polynomial 56,[9, 608, 607],⟨areaIndex (4,5,9),true,(140463/500000)⟩⟩,
   .regular ⟨.polynomial 47,[611, 609, 16],⟨areaIndex (4,7,9),true,(309539/1000000)⟩⟩, .regular ⟨.polynomial 57,[23, 620, 3, 623, 15],⟨areaIndex (1,2,7),true,(24927/250000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24927/250000)⟩, ⟨areaIndex (4,7,9),true,(309539/1000000)⟩, ⟨areaIndex (4,5,9),true,(140463/500000)⟩,
   ⟨areaIndex (1,3,4),true,(18517/50000)⟩, ⟨areaIndex (1,2,8),true,(37433/125000)⟩, ⟨areaIndex (0,2,8),true,(9979/31250)⟩,
   ⟨areaIndex (0,1,9),true,(306629/1000000)⟩, ⟨areaIndex (1,4,9),true,(706607/1000000)⟩, ⟨areaIndex (0,4,9),true,(176213/500000)⟩,
   ⟨areaIndex (0,1,7),true,(120629/1000000)⟩, ⟨areaIndex (5,7,9),false,(477691/1000000)⟩, ⟨areaIndex (1,2,7),true,(99707/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 63,[52, 616, 36, 56, 595],⟨areaIndex (0,3,9),true,(34353/200000)⟩⟩, .regular ⟨.polynomial 49,[659, 63, 37, 25, 596],⟨areaIndex (0,2,5),true,(180699/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 639, 626, 5, 629, 640, 602],⟨areaIndex (4,5,7),true,(22513/125000)⟩⟩, .regular ⟨.polynomial 50,[39, 629, 620, 41, 652, 34, 25],⟨areaIndex (0,5,8),true,(78127/500000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 2, 648, 35, 12, 628, 29],⟨areaIndex (0,4,7),true,(85357/500000)⟩⟩, .regular ⟨.polynomial 51,[8, 629, 60, 29, 642, 36, 558],⟨areaIndex (1,4,7),true,(44963/250000)⟩⟩,
   .regular ⟨.polynomial 52,[44, 623, 632, 42, 11, 625, 559],⟨areaIndex (0,4,8),true,(104409/1000000)⟩⟩, .regular ⟨.polynomial 64,[666, 80, 15, 644, 13, 62, 600],⟨areaIndex (0,3,7),true,(3743/25000)⟩⟩,
   .regular ⟨.polynomial 14,[646, 652, 44, 641, 666, 81, 36],⟨areaIndex (5,7,9),true,(2204/15625)⟩⟩, .regular ⟨.polynomial 65,[663, 1, 117],⟨areaIndex (0,2,3),true,(383021/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[664, 5, 637],⟨areaIndex (0,2,4),true,(178357/500000)⟩⟩, .regular ⟨.polynomial 53,[660, 4, 629],⟨areaIndex (0,3,4),true,(290409/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(290409/1000000)⟩, ⟨areaIndex (0,2,4),true,(178357/500000)⟩, ⟨areaIndex (0,2,3),true,(383021/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(2204/15625)⟩, ⟨areaIndex (0,3,7),true,(3743/25000)⟩, ⟨areaIndex (0,4,8),true,(104409/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(44963/250000)⟩, ⟨areaIndex (0,4,7),true,(85357/500000)⟩, ⟨areaIndex (0,5,8),true,(78127/500000)⟩,
   ⟨areaIndex (4,5,7),true,(22513/125000)⟩, ⟨areaIndex (0,2,5),true,(180699/1000000)⟩, ⟨areaIndex (0,3,9),true,(34353/200000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 54,[661, 8, 629],⟨areaIndex (0,3,5),true,(171127/500000)⟩⟩, .regular ⟨.polynomial 16,[13, 650, 121],⟨areaIndex (1,2,3),true,(333009/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 8, 641],⟨areaIndex (1,2,4),true,(4657/12500)⟩⟩, .regular ⟨.polynomial 66,[30, 648, 6],⟨areaIndex (1,5,9),true,(212909/500000)⟩⟩,
   .regular ⟨.polynomial 22,[643, 640, 13],⟨areaIndex (2,4,5),true,(45763/125000)⟩⟩, .regular ⟨.polynomial 25,[641, 637, 8],⟨areaIndex (2,5,9),true,(20441/62500)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (2,4,9),false,(79237/125000)⟩⟩, .regular ⟨.polynomial 28,[21],⟨areaIndex (2,5,9),false,(359537/500000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (4,5,9),false,(42059/62500)⟩⟩, .regular ⟨.polynomial 31,[7],⟨areaIndex (1,2,5),true,(333009/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5],⟨areaIndex (2,3,4),false,(79237/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[627, 643, 667, 677, 10, 85, 639],⟨areaIndex (3,5,7),true,(2821/8000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(2821/8000)⟩, ⟨areaIndex (2,3,4),false,(79237/125000)⟩, ⟨areaIndex (1,2,5),true,(333009/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(42059/62500)⟩, ⟨areaIndex (2,5,9),false,(359537/500000)⟩, ⟨areaIndex (2,4,9),false,(79237/125000)⟩,
   ⟨areaIndex (2,5,9),true,(20441/62500)⟩, ⟨areaIndex (2,4,5),true,(45763/125000)⟩, ⟨areaIndex (1,5,9),true,(212909/500000)⟩,
   ⟨areaIndex (1,2,4),true,(4657/12500)⟩, ⟨areaIndex (1,2,3),true,(333009/1000000)⟩, ⟨areaIndex (0,3,5),true,(171127/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[51, 642, 17, 673, 30, 80, 31],⟨areaIndex (1,8,9),true,(177743/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[625, 133, 662, 25, 683, 23, 12],⟨areaIndex (0,5,7),true,(70281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[619, 637, 1, 39, 4, 109, 6],⟨areaIndex (2,5,8),false,(294957/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[580, 3, 651, 135, 580],⟨areaIndex (2,3,7),false,(3691/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[111, 25, 652, 655, 5, 51],⟨areaIndex (3,4,7),false,(49987/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[10, 640, 168, 655, 6, 658],⟨areaIndex (2,3,8),false,(108563/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[11, 641, 169, 656, 11],⟨areaIndex (2,8,9),false,(55987/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,5,7, true⟩,[12, 642, 170, 657, 655, 102, 41],⟨areaIndex (5,7,8),false,(199277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,5,9, true⟩,[13, 643, 171, 658, 14, 11],⟨areaIndex (5,8,9),false,(26719/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[6, 78, 654, 657, 640, 20, 682],⟨areaIndex (0,3,7),false,(106439/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[7, 79, 655, 658, 639, 621],⟨areaIndex (0,5,7),false,(39171/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[8, 80, 656, 659, 5, 652],⟨areaIndex (3,7,8),false,(282671/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(282671/1000000)⟩, ⟨areaIndex (0,5,7),false,(39171/62500)⟩, ⟨areaIndex (0,3,7),false,(106439/200000)⟩,
   ⟨areaIndex (5,8,9),false,(26719/62500)⟩, ⟨areaIndex (5,7,8),false,(199277/500000)⟩, ⟨areaIndex (2,8,9),false,(55987/125000)⟩,
   ⟨areaIndex (2,3,8),false,(108563/250000)⟩, ⟨areaIndex (3,4,7),false,(49987/100000)⟩, ⟨areaIndex (2,3,7),false,(3691/8000)⟩,
   ⟨areaIndex (2,5,8),false,(294957/500000)⟩, ⟨areaIndex (0,5,7),true,(70281/500000)⟩, ⟨areaIndex (1,8,9),true,(177743/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,5,9, false⟩,[9, 81, 657, 660, 16, 646],⟨areaIndex (5,7,9),false,(477689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,4, true⟩,[8, 650, 115, 655, 8],⟨areaIndex (3,4,8),false,(154339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[9, 651, 116, 656, 61, 109],⟨areaIndex (4,5,8),false,(88793/250000)⟩⟩, .support 67 ⟨areaIndex (0,3,5), areaIndex (3,5,9), areaIndex (0,5,9), (1156/625)⟩ [26, 595] ⟨areaIndex (0,5,9),true,(196663/1000000)⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(196663/1000000)⟩, ⟨areaIndex (4,5,8),false,(88793/250000)⟩, ⟨areaIndex (3,4,8),false,(154339/500000)⟩,
   ⟨areaIndex (5,7,9),false,(477689/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(306629/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(383021/1000000)⟩, ⟨areaIndex (0,2,4),true,(178357/500000)⟩, ⟨areaIndex (0,2,4),false,(4346490341/5000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,7),false,(84133/200000)⟩, ⟨areaIndex (0,3,4),true,(290409/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(386913/500000)⟩, ⟨areaIndex (0,3,5),true,(171127/500000)⟩, ⟨areaIndex (0,3,5),false,(4309/5000)⟩,
   ⟨areaIndex (0,3,7),true,(3743/25000)⟩, ⟨areaIndex (0,3,7),false,(106439/200000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(34353/200000)⟩, ⟨areaIndex (0,3,9),false,(786797/1000000)⟩, ⟨areaIndex (0,4,7),true,(85357/500000)⟩,
   ⟨areaIndex (0,5,7),true,(70281/500000)⟩, ⟨areaIndex (0,5,7),false,(39171/62500)⟩, ⟨areaIndex (0,5,8),true,(78127/500000)⟩,
   ⟨areaIndex (0,5,9),true,(196663/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(333009/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(4657/12500)⟩, ⟨areaIndex (1,2,4),false,(193417/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(18517/50000)⟩, ⟨areaIndex (1,3,4),false,(892091/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(121513/200000)⟩, ⟨areaIndex (1,3,5),false,(989964463/1000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(312467/1000000)⟩, ⟨areaIndex (1,3,9),false,(701894522527/1000000000000)⟩, ⟨areaIndex (1,5,9),true,(212909/500000)⟩,
   ⟨areaIndex (1,5,9),false,(952167932933/1000000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(156507/500000)⟩,
   ⟨areaIndex (2,3,4),false,(79237/125000)⟩, ⟨areaIndex (2,3,5),true,(349021/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(140301/1000000)⟩, ⟨areaIndex (2,3,7),false,(3691/8000)⟩, ⟨areaIndex (2,3,8),true,(63507/500000)⟩,
   ⟨areaIndex (2,3,8),false,(108563/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(102191554751/250000000000)⟩,
   ⟨areaIndex (2,4,5),true,(45763/125000)⟩, ⟨areaIndex (2,4,5),false,(335093/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(164907/500000)⟩, ⟨areaIndex (2,4,9),false,(79237/125000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(20441/62500)⟩, ⟨areaIndex (2,5,9),false,(359537/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(71907/500000)⟩, ⟨areaIndex (2,8,9),false,(55987/125000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(154339/500000)⟩,
   ⟨areaIndex (3,5,7),true,(2821/8000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),false,(786797/1000000)⟩, ⟨areaIndex (3,7,8),true,(6137/62500)⟩, ⟨areaIndex (3,7,8),false,(282671/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(126467/1000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),false,(464187/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(242093/500000)⟩, ⟨areaIndex (4,5,8),false,(88793/250000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(309539/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(70607/500000)⟩,
   ⟨areaIndex (5,7,8),false,(199277/500000)⟩, ⟨areaIndex (5,7,9),false,(477689/1000000)⟩, ⟨areaIndex (5,8,9),false,(26719/62500)⟩,
   ⟨areaIndex (7,8,9),true,(123539/1000000)⟩]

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
  have hsub : exported.all (state52.contains) = true := by decide +kernel
  intro e he
  exact hb53 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmpmStage2
