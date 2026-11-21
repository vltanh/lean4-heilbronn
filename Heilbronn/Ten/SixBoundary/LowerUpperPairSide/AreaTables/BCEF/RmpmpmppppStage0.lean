module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((8251/62500),(635211/1000000)), ((13393/125000),(8009/20000)), ((259141/500000),(20287/25000)), ((607037/1000000),(907/1000)), ((34727/250000),(797363/1000000)), ((607037/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((15947/40000),(705863/1000000)), ((149733/1000000),(11401/25000)), ((142389/500000),(20287/25000)), ((45187/100000),(220129/250000)), ((84053/100000),(1)), ((82737/200000),(356973/500000))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(212935840193/250000000000)⟩, ⟨areaIndex (2,4,5),false,(802910458671/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(475899887/500000000)⟩,
   ⟨areaIndex (1,3,5),false,(123754451/125000000)⟩, ⟨areaIndex (1,2,9),false,(15714308433/31250000000)⟩, ⟨areaIndex (1,2,4),false,(44021/62500)⟩,
   ⟨areaIndex (1,2,3),false,(39927047/62500000)⟩, ⟨areaIndex (0,3,5),false,(54249/62500)⟩, ⟨areaIndex (0,3,4),false,(200499945733/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(50601020633/62500000000)⟩, ⟨areaIndex (0,2,3),false,(21394058443/25000000000)⟩,
   ⟨areaIndex (0,1,3),false,(14880978101/20000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(43280500121/100000000000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(607037/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(189105416961/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(17642818977/125000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(1739646191/15625000000)⟩, ⟨areaIndex (0,1,3),true,(22863956253/125000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (212935840193/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (802910458671/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (475899887/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (123754451/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (15714308433/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (44021/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (39927047/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (54249/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (200499945733/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (50601020633/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (21394058443/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (14880978101/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (43280500121/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (607037/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (189105416961/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (17642818977/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1739646191/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (22863956253/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 7 0 2 3 5

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 7 2 3 5 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 9 0 2 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 9 0 2 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 9 2 4 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 9 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 0 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 1 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 0 1 2 3

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 1 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,2,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[(1,2,8),(1,2,9)]), ((-1023/1000),[(1,2,8)]), ((-1023/1000),[(1,8,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 8) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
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

def relation31 : Relation := .fan (0,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,4,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,3,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,7,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 4 0 1 7 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 4 0 3 5 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 4 0 3 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 1 3 7 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 5 1 4 7 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 5 0 2 4 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 4 8 1 3 5 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,2,3,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,4,8,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,2,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,2,4) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,5,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,2,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (0,4,9) 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 4 8 1 2 3 5

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 1 3 2 5 7 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨3,1,2,8,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (1,2,7,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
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
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 43, 40],⟨areaIndex (2,3,7),false,(452833/1000000)⟩⟩, .regular ⟨.polynomial 1,[64, 42, 61, 46, 13],⟨areaIndex (1,2,5),true,(110747/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 30, 35, 32, 3],⟨areaIndex (2,3,7),true,(112701/1000000)⟩⟩, .regular ⟨.polynomial 3,[59, 24, 54, 36, 10],⟨areaIndex (2,3,8),true,(114881/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 37, 56, 2, 7],⟨areaIndex (0,2,5),true,(241/2500)⟩⟩, .regular ⟨.polynomial 5,[38, 64, 57, 48, 0, 45, 16],⟨areaIndex (1,5,7),true,(116217/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 42, 26, 49, 38, 0, 6],⟨areaIndex (1,3,7),true,(4931/50000)⟩⟩, .regular ⟨.polynomial 7,[62, 43, 37, 64, 61, 45, 11],⟨areaIndex (0,4,7),true,(129301/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 43, 34, 65, 61, 44, 12],⟨areaIndex (0,7,8),true,(47451/500000)⟩⟩, .regular ⟨.polynomial 9,[40, 45, 37, 47, 39, 46, 13],⟨areaIndex (4,5,7),true,(91621/500000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 45, 36, 47, 37, 46, 14],⟨areaIndex (5,7,8),true,(74421/500000)⟩⟩, .regular ⟨.polynomial 11,[63, 37, 32, 65, 62, 39, 10],⟨areaIndex (0,5,8),true,(47749/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(47749/500000)⟩, ⟨areaIndex (5,7,8),true,(74421/500000)⟩, ⟨areaIndex (4,5,7),true,(91621/500000)⟩,
   ⟨areaIndex (0,7,8),true,(47451/500000)⟩, ⟨areaIndex (0,4,7),true,(129301/1000000)⟩, ⟨areaIndex (1,3,7),true,(4931/50000)⟩,
   ⟨areaIndex (1,5,7),true,(116217/1000000)⟩, ⟨areaIndex (0,2,5),true,(241/2500)⟩, ⟨areaIndex (2,3,8),true,(114881/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(112701/1000000)⟩, ⟨areaIndex (1,2,5),true,(110747/1000000)⟩, ⟨areaIndex (2,3,7),false,(452833/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 33, 41, 53, 54, 36, 14],⟨areaIndex (1,4,8),true,(22767/200000)⟩⟩, .regular ⟨.polynomial 13,[76, 31, 69, 49, 75, 38, 19],⟨areaIndex (0,7,9),true,(3809/40000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 50, 55, 39, 12, 32, 20],⟨areaIndex (5,7,9),true,(51381/250000)⟩⟩, .regular ⟨.polynomial 15,[69, 7, 45],⟨areaIndex (0,2,4),true,(315301/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 7, 42],⟨areaIndex (0,2,8),true,(140451/500000)⟩⟩, .regular ⟨.polynomial 17,[71, 3, 42],⟨areaIndex (0,2,9),true,(11249/40000)⟩⟩,
   .regular ⟨.polynomial 18,[69, 6, 39],⟨areaIndex (0,3,5),true,(140749/500000)⟩⟩, .regular ⟨.polynomial 19,[62, 12, 16],⟨areaIndex (1,2,3),true,(304321/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 49, 43],⟨areaIndex (2,3,4),true,(300881/1000000)⟩⟩, .regular ⟨.polynomial 21,[51, 49, 11],⟨areaIndex (2,4,5),true,(184621/500000)⟩⟩,
   .regular ⟨.polynomial 22,[50, 48, 11],⟨areaIndex (2,5,8),true,(167421/500000)⟩⟩, .regular ⟨.polynomial 23,[51, 48, 8],⟨areaIndex (2,5,9),true,(97881/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(97881/250000)⟩, ⟨areaIndex (2,5,8),true,(167421/500000)⟩, ⟨areaIndex (2,4,5),true,(184621/500000)⟩,
   ⟨areaIndex (2,3,4),true,(300881/1000000)⟩, ⟨areaIndex (1,2,3),true,(304321/1000000)⟩, ⟨areaIndex (0,3,5),true,(140749/500000)⟩,
   ⟨areaIndex (0,2,9),true,(11249/40000)⟩, ⟨areaIndex (0,2,8),true,(140451/500000)⟩, ⟨areaIndex (0,2,4),true,(315301/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(51381/250000)⟩, ⟨areaIndex (0,7,9),true,(3809/40000)⟩, ⟨areaIndex (1,4,8),true,(22767/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[45, 43, 13],⟨areaIndex (3,5,7),true,(167421/500000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,9),false,(315379/500000)⟩⟩,
   .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [68, 30] ⟨areaIndex (1,8,9),true,(4433/31250)⟩, .regular ⟨.polynomial 27,[7],⟨areaIndex (1,2,5),true,(304321/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[62],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[9],⟨areaIndex (2,4,5),false,(699119/1000000)⟩⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (2,3,4),false,(315379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[40, 55, 80, 83, 18, 50, 46],⟨areaIndex (7,8,9),true,(57413/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[40, 54, 21, 84, 92, 26, 27],⟨areaIndex (1,7,8),true,(19221/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[41, 55, 22, 85, 16, 66, 10],⟨areaIndex (2,8,9),true,(2268/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[41, 32, 28, 78, 95, 30, 16],⟨areaIndex (0,5,7),true,(60483/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(60483/500000)⟩, ⟨areaIndex (2,8,9),true,(2268/15625)⟩, ⟨areaIndex (1,7,8),true,(19221/200000)⟩,
   ⟨areaIndex (7,8,9),true,(57413/500000)⟩, ⟨areaIndex (2,3,4),false,(315379/500000)⟩, ⟨areaIndex (2,4,5),false,(699119/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(304321/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(4433/31250)⟩, ⟨areaIndex (2,4,9),false,(315379/500000)⟩, ⟨areaIndex (3,5,7),true,(167421/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[40, 61, 72, 79, 98, 92, 86],⟨areaIndex (0,3,7),true,(20297/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[41, 62, 73, 80, 98, 21, 84],⟨areaIndex (0,4,7),true,(180067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[42, 63, 74, 81, 96, 21, 84],⟨areaIndex (0,7,8),true,(127751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[43, 64, 75, 82, 78, 35, 56],⟨areaIndex (3,7,8),true,(48523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 15, 68, 37, 103, 102, 100],⟨areaIndex (0,1,7),true,(102219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 62, 18, 37, 104, 103, 101],⟨areaIndex (0,1,8),true,(126193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 32, 70, 72, 21, 75],⟨areaIndex (2,3,7),true,(132343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 33, 71, 73, 11, 13],⟨areaIndex (3,4,7),false,(503651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 34, 72, 74, 15, 68],⟨areaIndex (3,5,7),false,(653323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[19, 58, 10, 74, 55, 54],⟨areaIndex (0,2,8),false,(673199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[20, 59, 11, 75, 14, 78],⟨areaIndex (2,3,8),false,(215523/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 62, 7, 70, 28, 96, 11],⟨areaIndex (0,5,8),true,(13297/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(13297/100000)⟩, ⟨areaIndex (2,3,8),false,(215523/500000)⟩, ⟨areaIndex (0,2,8),false,(673199/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(653323/1000000)⟩, ⟨areaIndex (3,4,7),false,(503651/1000000)⟩, ⟨areaIndex (2,3,7),true,(132343/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(126193/1000000)⟩, ⟨areaIndex (0,1,7),true,(102219/1000000)⟩, ⟨areaIndex (3,7,8),true,(48523/500000)⟩,
   ⟨areaIndex (0,7,8),true,(127751/1000000)⟩, ⟨areaIndex (0,4,7),true,(180067/1000000)⟩, ⟨areaIndex (0,3,7),true,(20297/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 37, 8, 69, 81, 5],⟨areaIndex (2,3,8),true,(121927/1000000)⟩⟩, .regular ⟨.polynomial 30,[75, 9],⟨areaIndex (2,3,5),true,(10889/15625)⟩⟩,
   .regular ⟨.polynomial 31,[104, 13, 7],⟨areaIndex (0,2,3),true,(387719/1000000)⟩⟩, .regular ⟨.polynomial 32,[105, 13, 81],⟨areaIndex (0,2,4),true,(366067/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[106, 13, 78],⟨areaIndex (0,2,8),true,(313751/1000000)⟩⟩, .regular ⟨.polynomial 34,[104, 5, 74],⟨areaIndex (0,3,5),true,(31897/100000)⟩⟩,
   .regular ⟨.polynomial 35,[97, 20, 80],⟨areaIndex (1,2,8),true,(56421/200000)⟩⟩, .regular ⟨.polynomial 36,[42, 28, 68],⟨areaIndex (1,4,9),true,(348691/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 85, 79],⟨areaIndex (2,3,4),true,(307927/1000000)⟩⟩, .regular ⟨.polynomial 38,[86, 22, 70],⟨areaIndex (2,4,9),true,(20697/62500)⟩⟩,
   .regular ⟨.polynomial 39,[79, 18, 47],⟨areaIndex (3,5,7),true,(42361/125000)⟩⟩, .regular ⟨.polynomial 40,[74, 72, 26],⟨areaIndex (4,7,9),true,(150413/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(150413/500000)⟩, ⟨areaIndex (3,5,7),true,(42361/125000)⟩, ⟨areaIndex (2,4,9),true,(20697/62500)⟩,
   ⟨areaIndex (2,3,4),true,(307927/1000000)⟩, ⟨areaIndex (1,4,9),true,(348691/1000000)⟩, ⟨areaIndex (1,2,8),true,(56421/200000)⟩,
   ⟨areaIndex (0,3,5),true,(31897/100000)⟩, ⟨areaIndex (0,2,8),true,(313751/1000000)⟩, ⟨areaIndex (0,2,4),true,(366067/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(387719/1000000)⟩, ⟨areaIndex (2,3,5),true,(10889/15625)⟩, ⟨areaIndex (2,3,8),true,(121927/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[3, 88, 10, 90, 29],⟨areaIndex (2,3,7),true,(66833/500000)⟩⟩, .regular ⟨.polynomial 41,[91, 37, 3, 89, 30],⟨areaIndex (2,7,9),true,(96133/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 79, 113, 94, 15],⟨areaIndex (0,3,9),true,(103717/1000000)⟩⟩, .regular ⟨.polynomial 43,[104, 81, 56, 83, 18],⟨areaIndex (1,3,9),true,(100449/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 86, 96, 88, 32],⟨areaIndex (3,5,9),true,(116463/1000000)⟩⟩, .regular ⟨.polynomial 45,[15, 25, 4, 86, 20],⟨areaIndex (2,3,8),true,(24509/200000)⟩⟩,
   .regular ⟨.polynomial 46,[38, 7, 107, 94, 37],⟨areaIndex (1,5,7),true,(43987/250000)⟩⟩, .regular ⟨.polynomial 9,[45, 103, 95, 11, 97, 104, 71],⟨areaIndex (4,5,7),true,(10641/50000)⟩⟩,
   .regular ⟨.polynomial 10,[96, 41, 94, 105, 45, 104, 72],⟨areaIndex (5,7,8),true,(84103/500000)⟩⟩, .regular ⟨.polynomial 47,[28, 11, 105, 17, 126, 99, 74],⟨areaIndex (0,7,9),true,(115031/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 99, 91, 18, 121, 48, 38],⟨areaIndex (0,5,8),true,(38861/250000)⟩⟩, .regular ⟨.polynomial 49,[122, 13, 88, 19, 8, 100, 39],⟨areaIndex (0,8,9),true,(118091/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(118091/1000000)⟩, ⟨areaIndex (0,5,8),true,(38861/250000)⟩, ⟨areaIndex (0,7,9),true,(115031/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(84103/500000)⟩, ⟨areaIndex (4,5,7),true,(10641/50000)⟩, ⟨areaIndex (1,5,7),true,(43987/250000)⟩,
   ⟨areaIndex (2,3,8),true,(24509/200000)⟩, ⟨areaIndex (3,5,9),true,(116463/1000000)⟩, ⟨areaIndex (1,3,9),true,(100449/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(103717/1000000)⟩, ⟨areaIndex (2,7,9),true,(96133/1000000)⟩, ⟨areaIndex (2,3,7),true,(66833/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[90, 44, 108, 22, 8, 100, 72],⟨areaIndex (1,3,7),true,(3759/31250)⟩⟩, .regular ⟨.polynomial 51,[13, 45, 109, 51, 17, 101, 73],⟨areaIndex (1,4,7),true,(11617/62500)⟩⟩,
   .regular ⟨.polynomial 52,[22, 95, 103, 20, 21, 98, 45],⟨areaIndex (0,4,8),true,(102411/1000000)⟩⟩, .regular ⟨.polynomial 53,[116, 90, 8, 98, 2, 91, 30],⟨areaIndex (1,4,8),true,(6429/50000)⟩⟩,
   .regular ⟨.polynomial 14,[26, 112, 117, 14, 48, 94, 82],⟨areaIndex (5,7,9),true,(237103/1000000)⟩⟩, .regular ⟨.polynomial 54,[131, 40, 16],⟨areaIndex (0,2,3),true,(194521/500000)⟩⟩,
   .regular ⟨.polynomial 17,[132, 8, 16],⟨areaIndex (0,2,9),true,(76041/250000)⟩⟩, .regular ⟨.polynomial 18,[130, 8, 100],⟨areaIndex (0,3,5),true,(85361/250000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 8, 93],⟨areaIndex (0,4,9),true,(156751/500000)⟩⟩, .regular ⟨.polynomial 19,[124, 8, 20],⟨areaIndex (1,2,3),true,(173477/500000)⟩⟩,
   .regular ⟨.polynomial 56,[125, 8, 112],⟨areaIndex (1,2,4),true,(11621/31250)⟩⟩, .regular ⟨.polynomial 20,[17, 112, 106],⟨areaIndex (2,3,4),true,(61709/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(61709/200000)⟩, ⟨areaIndex (1,2,4),true,(11621/31250)⟩, ⟨areaIndex (1,2,3),true,(173477/500000)⟩,
   ⟨areaIndex (0,4,9),true,(156751/500000)⟩, ⟨areaIndex (0,3,5),true,(85361/250000)⟩, ⟨areaIndex (0,2,9),true,(76041/250000)⟩,
   ⟨areaIndex (0,2,3),true,(194521/500000)⟩, ⟨areaIndex (5,7,9),true,(237103/1000000)⟩, ⟨areaIndex (1,4,8),true,(6429/50000)⟩,
   ⟨areaIndex (0,4,8),true,(102411/1000000)⟩, ⟨areaIndex (1,4,7),true,(11617/62500)⟩, ⟨areaIndex (1,3,7),true,(3759/31250)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[114, 112, 16],⟨areaIndex (2,4,5),true,(19941/50000)⟩⟩, .regular ⟨.polynomial 22,[113, 111, 16],⟨areaIndex (2,5,8),true,(177103/500000)⟩⟩,
   .regular ⟨.polynomial 23,[114, 24, 9],⟨areaIndex (2,5,9),true,(106559/250000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,9),false,(30059/50000)⟩⟩,
   .regular ⟨.polynomial 25,[30],⟨areaIndex (2,4,5),false,(41803/62500)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [34, 93] ⟨areaIndex (1,8,9),true,(28687/200000)⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (1,2,5),true,(173477/500000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(30059/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[46, 118, 53, 146, 29, 124, 109],⟨areaIndex (3,7,9),true,(1181/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[101, 116, 18, 144, 52, 20, 19],⟨areaIndex (1,7,8),true,(57113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[102, 117, 19, 145, 24, 1, 34],⟨areaIndex (7,8,9),true,(120791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[102, 116, 24, 146, 16, 127, 8],⟨areaIndex (2,8,9),true,(151329/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(151329/1000000)⟩, ⟨areaIndex (7,8,9),true,(120791/1000000)⟩, ⟨areaIndex (1,7,8),true,(57113/500000)⟩,
   ⟨areaIndex (3,7,9),true,(1181/12500)⟩, ⟨areaIndex (2,3,4),false,(30059/50000)⟩, ⟨areaIndex (1,2,5),true,(173477/500000)⟩,
   ⟨areaIndex (1,8,9),true,(28687/200000)⟩, ⟨areaIndex (2,4,5),false,(41803/62500)⟩, ⟨areaIndex (2,4,9),false,(30059/50000)⟩,
   ⟨areaIndex (2,5,9),true,(106559/250000)⟩, ⟨areaIndex (2,5,8),true,(177103/500000)⟩, ⟨areaIndex (2,4,5),true,(19941/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[100, 34, 132, 139, 158, 18, 33],⟨areaIndex (0,3,7),true,(1373/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[101, 35, 133, 140, 158, 45, 16],⟨areaIndex (0,4,7),true,(48959/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[102, 36, 134, 141, 56, 45, 26],⟨areaIndex (0,7,8),true,(6233/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[103, 37, 135, 142, 138, 33, 116],⟨areaIndex (3,7,8),true,(3077/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[71, 121, 14, 34, 163, 162, 160],⟨areaIndex (0,1,8),true,(8007/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[12, 33, 129, 131, 18, 10],⟨areaIndex (1,2,7),true,(99949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 34, 130, 132, 18, 52],⟨areaIndex (2,3,7),true,(139801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[14, 35, 131, 133, 45, 16],⟨areaIndex (2,7,9),true,(105311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 36, 132, 134, 75, 128],⟨areaIndex (3,5,7),false,(320921/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 37, 133, 135, 137, 127, 40],⟨areaIndex (3,7,9),true,(48131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[18, 119, 10, 135, 14, 138],⟨areaIndex (2,3,8),false,(200397/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 38, 7, 128, 57, 4],⟨areaIndex (2,3,8),true,(63583/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(63583/500000)⟩, ⟨areaIndex (2,3,8),false,(200397/500000)⟩, ⟨areaIndex (3,7,9),true,(48131/500000)⟩,
   ⟨areaIndex (3,5,7),false,(320921/500000)⟩, ⟨areaIndex (2,7,9),true,(105311/1000000)⟩, ⟨areaIndex (2,3,7),true,(139801/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(99949/1000000)⟩, ⟨areaIndex (0,1,8),true,(8007/62500)⟩, ⟨areaIndex (3,7,8),true,(3077/31250)⟩,
   ⟨areaIndex (0,7,8),true,(6233/40000)⟩, ⟨areaIndex (0,4,7),true,(48959/250000)⟩, ⟨areaIndex (0,3,7),true,(1373/8000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[134, 8],⟨areaIndex (2,3,5),true,(349157/500000)⟩⟩, .regular ⟨.polynomial 31,[163, 12, 6],⟨areaIndex (0,2,3),true,(202213/500000)⟩⟩,
   .regular ⟨.polynomial 32,[164, 12, 140],⟨areaIndex (0,2,4),true,(95459/250000)⟩⟩, .regular ⟨.polynomial 33,[165, 12, 137],⟨areaIndex (0,2,8),true,(13673/40000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 38, 142],⟨areaIndex (1,2,4),true,(378821/1000000)⟩⟩, .regular ⟨.polynomial 36,[37, 23, 126],⟨areaIndex (1,4,9),true,(73003/200000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 143, 137],⟨areaIndex (2,3,4),true,(156583/500000)⟩⟩, .regular ⟨.polynomial 38,[144, 19, 128],⟨areaIndex (2,4,9),true,(337329/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[144, 12, 39],⟨areaIndex (2,5,9),true,(217707/500000)⟩⟩, .regular ⟨.polynomial 39,[138, 17, 48],⟨areaIndex (3,5,7),true,(35967/100000)⟩⟩,
   .regular ⟨.polynomial 40,[133, 131, 23],⟨areaIndex (4,7,9),true,(306791/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 147, 28, 149, 30],⟨areaIndex (1,2,7),true,(20183/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(20183/200000)⟩, ⟨areaIndex (4,7,9),true,(306791/1000000)⟩, ⟨areaIndex (3,5,7),true,(35967/100000)⟩,
   ⟨areaIndex (2,5,9),true,(217707/500000)⟩, ⟨areaIndex (2,4,9),true,(337329/1000000)⟩, ⟨areaIndex (2,3,4),true,(156583/500000)⟩,
   ⟨areaIndex (1,4,9),true,(73003/200000)⟩, ⟨areaIndex (1,2,4),true,(378821/1000000)⟩, ⟨areaIndex (0,2,8),true,(13673/40000)⟩,
   ⟨areaIndex (0,2,4),true,(95459/250000)⟩, ⟨areaIndex (0,2,3),true,(202213/500000)⟩, ⟨areaIndex (2,3,5),true,(349157/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 2,[5, 148, 11, 150, 31],⟨areaIndex (2,3,7),true,(140641/1000000)⟩⟩, .regular ⟨.polynomial 41,[151, 4, 5, 149, 32],⟨areaIndex (2,7,9),true,(53723/500000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 139, 173, 154, 15],⟨areaIndex (0,3,9),true,(57711/500000)⟩⟩, .regular ⟨.polynomial 43,[164, 17, 50, 58, 18],⟨areaIndex (1,3,9),true,(28217/250000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 146, 156, 148, 32],⟨areaIndex (3,5,9),true,(30603/250000)⟩⟩, .regular ⟨.polynomial 45,[16, 25, 4, 146, 20],⟨areaIndex (2,3,8),true,(25501/200000)⟩⟩,
   .regular ⟨.polynomial 46,[35, 8, 167, 154, 97],⟨areaIndex (1,5,7),true,(199827/1000000)⟩⟩, .regular ⟨.polynomial 9,[42, 163, 155, 13, 157, 164, 131],⟨areaIndex (4,5,7),true,(22131/100000)⟩⟩,
   .regular ⟨.polynomial 10,[156, 38, 154, 165, 42, 164, 132],⟨areaIndex (5,7,8),true,(172079/1000000)⟩⟩, .regular ⟨.polynomial 47,[88, 13, 165, 18, 186, 159, 134],⟨areaIndex (0,7,9),true,(118009/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[50, 159, 151, 19, 181, 45, 38],⟨areaIndex (0,5,8),true,(10849/62500)⟩⟩, .regular ⟨.polynomial 49,[182, 15, 148, 20, 8, 160, 39],⟨areaIndex (0,8,9),true,(129107/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(129107/1000000)⟩, ⟨areaIndex (0,5,8),true,(10849/62500)⟩, ⟨areaIndex (0,7,9),true,(118009/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(172079/1000000)⟩, ⟨areaIndex (4,5,7),true,(22131/100000)⟩, ⟨areaIndex (1,5,7),true,(199827/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(25501/200000)⟩, ⟨areaIndex (3,5,9),true,(30603/250000)⟩, ⟨areaIndex (1,3,9),true,(28217/250000)⟩,
   ⟨areaIndex (0,3,9),true,(57711/500000)⟩, ⟨areaIndex (2,7,9),true,(53723/500000)⟩, ⟨areaIndex (2,3,7),true,(140641/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 50,[26, 41, 168, 23, 8, 160, 132],⟨areaIndex (1,3,7),true,(127783/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 42, 169, 48, 19, 161, 133],⟨areaIndex (1,4,7),true,(208371/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 155, 163, 54, 22, 158, 105],⟨areaIndex (0,4,8),true,(109211/1000000)⟩⟩, .regular ⟨.polynomial 53,[176, 150, 8, 158, 2, 151, 30],⟨areaIndex (1,4,8),true,(67713/500000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 172, 177, 14, 45, 30, 142],⟨areaIndex (5,7,9),true,(256037/1000000)⟩⟩, .regular ⟨.polynomial 54,[191, 40, 16],⟨areaIndex (0,2,3),true,(202633/500000)⟩⟩,
   .regular ⟨.polynomial 17,[192, 8, 16],⟨areaIndex (0,2,9),true,(63691/200000)⟩⟩, .regular ⟨.polynomial 18,[190, 8, 160],⟨areaIndex (0,3,5),true,(11237/31250)⟩⟩,
   .regular ⟨.polynomial 55,[5, 8, 153],⟨areaIndex (0,4,9),true,(165659/500000)⟩⟩, .regular ⟨.polynomial 19,[21, 8, 20],⟨areaIndex (1,2,3),true,(369339/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[22, 8, 172],⟨areaIndex (1,2,4),true,(201143/500000)⟩⟩, .regular ⟨.polynomial 60,[23, 49, 169],⟨areaIndex (1,2,8),true,(308141/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(308141/1000000)⟩, ⟨areaIndex (1,2,4),true,(201143/500000)⟩, ⟨areaIndex (1,2,3),true,(369339/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(165659/500000)⟩, ⟨areaIndex (0,3,5),true,(11237/31250)⟩, ⟨areaIndex (0,2,9),true,(63691/200000)⟩,
   ⟨areaIndex (0,2,3),true,(202633/500000)⟩, ⟨areaIndex (5,7,9),true,(256037/1000000)⟩, ⟨areaIndex (1,4,8),true,(67713/500000)⟩,
   ⟨areaIndex (0,4,8),true,(109211/1000000)⟩, ⟨areaIndex (1,4,7),true,(208371/1000000)⟩, ⟨areaIndex (1,3,7),true,(127783/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[18, 173, 167],⟨areaIndex (2,3,4),true,(62701/200000)⟩⟩, .regular ⟨.polynomial 21,[175, 173, 17],⟨areaIndex (2,4,5),true,(40731/100000)⟩⟩,
   .regular ⟨.polynomial 22,[174, 172, 17],⟨areaIndex (2,5,8),true,(358079/1000000)⟩⟩, .regular ⟨.polynomial 23,[175, 25, 10],⟨areaIndex (2,5,9),true,(456483/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,9),false,(59269/100000)⟩⟩, .regular ⟨.polynomial 25,[33],⟨areaIndex (2,4,5),false,(662671/1000000)⟩⟩,
   .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [6, 154] ⟨areaIndex (1,8,9),true,(156673/1000000)⟩, .regular ⟨.polynomial 27,[9],⟨areaIndex (1,2,5),true,(369339/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(59269/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[161, 176, 18, 204, 112, 20, 19],⟨areaIndex (1,7,8),true,(118009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[162, 177, 19, 205, 24, 48, 35],⟨areaIndex (7,8,9),true,(30799/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[162, 176, 24, 206, 16, 187, 7],⟨areaIndex (2,8,9),true,(156101/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(156101/1000000)⟩, ⟨areaIndex (7,8,9),true,(30799/250000)⟩, ⟨areaIndex (1,7,8),true,(118009/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(59269/100000)⟩, ⟨areaIndex (1,2,5),true,(369339/1000000)⟩, ⟨areaIndex (1,8,9),true,(156673/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(662671/1000000)⟩, ⟨areaIndex (2,4,9),false,(59269/100000)⟩, ⟨areaIndex (2,5,9),true,(456483/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(358079/1000000)⟩, ⟨areaIndex (2,4,5),true,(40731/100000)⟩, ⟨areaIndex (2,3,4),true,(62701/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[160, 34, 192, 36, 218, 18, 33],⟨areaIndex (0,3,7),true,(183447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[161, 35, 193, 37, 218, 46, 16],⟨areaIndex (0,4,7),true,(20551/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[162, 36, 194, 38, 57, 46, 26],⟨areaIndex (0,7,8),true,(41959/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[163, 37, 195, 39, 198, 33, 176],⟨areaIndex (3,7,8),true,(99381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[131, 181, 13, 34, 223, 222, 220],⟨areaIndex (0,1,8),true,(8031/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 33, 189, 191, 18, 9],⟨areaIndex (1,2,7),true,(10829/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 34, 190, 192, 17, 53],⟨areaIndex (2,3,7),true,(141999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[13, 35, 191, 193, 47, 15],⟨areaIndex (2,7,9),true,(27851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 36, 192, 194, 135, 188],⟨areaIndex (3,5,7),false,(63937/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 37, 193, 195, 197, 187, 40],⟨areaIndex (3,7,9),true,(97127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[17, 179, 10, 195, 55, 25],⟨areaIndex (0,4,8),true,(55951/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[18, 180, 11, 196, 14, 199],⟨areaIndex (2,3,8),false,(196049/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(196049/500000)⟩, ⟨areaIndex (0,4,8),true,(55951/500000)⟩, ⟨areaIndex (3,7,9),true,(97127/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(63937/100000)⟩, ⟨areaIndex (2,7,9),true,(27851/250000)⟩, ⟨areaIndex (2,3,7),true,(141999/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(10829/100000)⟩, ⟨areaIndex (0,1,8),true,(8031/62500)⟩, ⟨areaIndex (3,7,8),true,(99381/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(41959/250000)⟩, ⟨areaIndex (0,4,7),true,(20551/100000)⟩, ⟨areaIndex (0,3,7),true,(183447/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 39, 8, 189, 59, 5],⟨areaIndex (2,3,8),true,(129197/1000000)⟩⟩, .regular ⟨.polynomial 30,[195, 9],⟨areaIndex (2,3,5),true,(699231/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[224, 13, 7],⟨areaIndex (0,2,3),true,(209223/500000)⟩⟩, .regular ⟨.polynomial 32,[225, 13, 201],⟨areaIndex (0,2,4),true,(39151/100000)⟩⟩,
   .regular ⟨.polynomial 33,[226, 13, 198],⟨areaIndex (0,2,8),true,(88459/250000)⟩⟩, .regular ⟨.polynomial 61,[6, 41, 186],⟨areaIndex (0,4,9),true,(334009/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[12, 41, 11],⟨areaIndex (1,2,3),true,(47259/125000)⟩⟩, .regular ⟨.polynomial 57,[13, 41, 205],⟨areaIndex (1,2,4),true,(409661/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 25, 189],⟨areaIndex (1,4,9),true,(385099/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 206, 200],⟨areaIndex (2,3,4),true,(315197/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[207, 22, 191],⟨areaIndex (2,4,9),true,(342101/1000000)⟩⟩, .regular ⟨.polynomial 58,[207, 15, 42],⟨areaIndex (2,5,9),true,(460441/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(460441/1000000)⟩, ⟨areaIndex (2,4,9),true,(342101/1000000)⟩, ⟨areaIndex (2,3,4),true,(315197/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(385099/1000000)⟩, ⟨areaIndex (1,2,4),true,(409661/1000000)⟩, ⟨areaIndex (1,2,3),true,(47259/125000)⟩,
   ⟨areaIndex (0,4,9),true,(334009/1000000)⟩, ⟨areaIndex (0,2,8),true,(88459/250000)⟩, ⟨areaIndex (0,2,4),true,(39151/100000)⟩,
   ⟨areaIndex (0,2,3),true,(209223/500000)⟩, ⟨areaIndex (2,3,5),true,(699231/1000000)⟩, ⟨areaIndex (2,3,8),true,(129197/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[195, 193, 25],⟨areaIndex (4,7,9),true,(77299/250000)⟩⟩, .regular ⟨.polynomial 59,[5, 209, 29, 211, 31],⟨areaIndex (1,2,7),true,(4373/40000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 210, 12, 212, 32],⟨areaIndex (2,3,7),true,(28473/200000)⟩⟩, .regular ⟨.polynomial 41,[213, 3, 4, 211, 33],⟨areaIndex (2,7,9),true,(112629/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 201, 235, 216, 16],⟨areaIndex (0,3,9),true,(121307/1000000)⟩⟩, .regular ⟨.polynomial 43,[226, 19, 52, 60, 20],⟨areaIndex (1,3,9),true,(2917/25000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 208, 218, 210, 33],⟨areaIndex (3,5,9),true,(12431/100000)⟩⟩, .regular ⟨.polynomial 45,[17, 27, 4, 208, 22],⟨areaIndex (2,3,8),true,(129393/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[16, 201, 14, 217, 39],⟨areaIndex (0,4,8),true,(56921/500000)⟩⟩, .regular ⟨.polynomial 9,[43, 225, 217, 12, 219, 226, 193],⟨areaIndex (4,5,7),true,(113297/500000)⟩⟩,
   .regular ⟨.polynomial 10,[218, 39, 216, 227, 43, 226, 194],⟨areaIndex (5,7,8),true,(175243/1000000)⟩⟩, .regular ⟨.polynomial 47,[150, 12, 227, 19, 248, 221, 196],⟨areaIndex (0,7,9),true,(119979/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(119979/1000000)⟩, ⟨areaIndex (5,7,8),true,(175243/1000000)⟩, ⟨areaIndex (4,5,7),true,(113297/500000)⟩,
   ⟨areaIndex (0,4,8),true,(56921/500000)⟩, ⟨areaIndex (2,3,8),true,(129393/1000000)⟩, ⟨areaIndex (3,5,9),true,(12431/100000)⟩,
   ⟨areaIndex (1,3,9),true,(2917/25000)⟩, ⟨areaIndex (0,3,9),true,(121307/1000000)⟩, ⟨areaIndex (2,7,9),true,(112629/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(28473/200000)⟩, ⟨areaIndex (1,2,7),true,(4373/40000)⟩, ⟨areaIndex (4,7,9),true,(77299/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 48,[52, 221, 213, 20, 243, 46, 39],⟨areaIndex (0,5,8),true,(181767/1000000)⟩⟩, .regular ⟨.polynomial 49,[244, 14, 210, 21, 8, 222, 40],⟨areaIndex (0,8,9),true,(67073/500000)⟩⟩,
   .regular ⟨.polynomial 50,[28, 42, 230, 24, 8, 222, 194],⟨areaIndex (1,3,7),true,(32801/250000)⟩⟩, .regular ⟨.polynomial 51,[14, 43, 231, 49, 18, 223, 195],⟨areaIndex (1,4,7),true,(220597/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[21, 212, 237, 225, 44, 219, 167],⟨areaIndex (1,4,8),true,(138879/1000000)⟩⟩, .regular ⟨.polynomial 14,[27, 233, 238, 13, 45, 31, 203],⟨areaIndex (5,7,9),true,(264969/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[252, 41, 15],⟨areaIndex (0,2,3),true,(104703/250000)⟩⟩, .regular ⟨.polynomial 17,[253, 7, 15],⟨areaIndex (0,2,9),true,(40701/125000)⟩⟩,
   .regular ⟨.polynomial 18,[251, 7, 221],⟨areaIndex (0,3,5),true,(367767/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 7, 214],⟨areaIndex (0,4,9),true,(85247/250000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 7, 19],⟨areaIndex (1,2,3),true,(191447/500000)⟩⟩, .regular ⟨.polynomial 56,[21, 7, 233],⟨areaIndex (1,2,4),true,(211461/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(211461/500000)⟩, ⟨areaIndex (1,2,3),true,(191447/500000)⟩, ⟨areaIndex (0,4,9),true,(85247/250000)⟩,
   ⟨areaIndex (0,3,5),true,(367767/1000000)⟩, ⟨areaIndex (0,2,9),true,(40701/125000)⟩, ⟨areaIndex (0,2,3),true,(104703/250000)⟩,
   ⟨areaIndex (5,7,9),true,(264969/1000000)⟩, ⟨areaIndex (1,4,8),true,(138879/1000000)⟩, ⟨areaIndex (1,4,7),true,(220597/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(32801/250000)⟩, ⟨areaIndex (0,8,9),true,(67073/500000)⟩, ⟨areaIndex (0,5,8),true,(181767/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 60,[22, 50, 230],⟨areaIndex (1,2,8),true,(160167/500000)⟩⟩, .regular ⟨.polynomial 20,[17, 234, 228],⟨areaIndex (2,3,4),true,(315393/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[236, 234, 16],⟨areaIndex (2,4,5),true,(206297/500000)⟩⟩, .regular ⟨.polynomial 22,[235, 233, 16],⟨areaIndex (2,5,8),true,(361243/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[236, 24, 10],⟨areaIndex (2,5,9),true,(235299/500000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,9),false,(293703/500000)⟩⟩,
   .regular ⟨.polynomial 25,[31],⟨areaIndex (2,4,5),false,(657899/1000000)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [6, 215] ⟨areaIndex (1,8,9),true,(162873/1000000)⟩,
   .regular ⟨.polynomial 27,[9],⟨areaIndex (1,2,5),true,(191447/500000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(293703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[222, 237, 25, 265, 173, 19, 18],⟨areaIndex (1,7,8),true,(6003/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[223, 238, 26, 266, 23, 49, 34],⟨areaIndex (7,8,9),true,(7773/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(7773/62500)⟩, ⟨areaIndex (1,7,8),true,(6003/50000)⟩, ⟨areaIndex (2,3,4),false,(293703/500000)⟩,
   ⟨areaIndex (1,2,5),true,(191447/500000)⟩, ⟨areaIndex (1,8,9),true,(162873/1000000)⟩, ⟨areaIndex (2,4,5),false,(657899/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(293703/500000)⟩, ⟨areaIndex (2,5,9),true,(235299/500000)⟩, ⟨areaIndex (2,5,8),true,(361243/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(206297/500000)⟩, ⟨areaIndex (2,3,4),true,(315393/1000000)⟩, ⟨areaIndex (1,2,8),true,(160167/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[223, 237, 23, 267, 16, 248, 7],⟨areaIndex (2,8,9),true,(7919/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[221, 33, 253, 35, 279, 18, 32],⟨areaIndex (0,3,7),true,(95063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[222, 34, 254, 36, 279, 46, 16],⟨areaIndex (0,4,7),true,(213081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[223, 35, 255, 37, 58, 46, 25],⟨areaIndex (0,7,8),true,(171399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[224, 36, 256, 38, 259, 32, 237],⟨areaIndex (3,7,8),true,(9973/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[192, 242, 13, 33, 284, 283, 281],⟨areaIndex (0,1,8),true,(12881/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 32, 250, 252, 18, 9],⟨areaIndex (1,2,7),true,(113909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 33, 251, 253, 17, 53],⟨areaIndex (2,3,7),true,(71713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[13, 34, 252, 254, 45, 15],⟨areaIndex (2,7,9),true,(57441/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 35, 253, 255, 196, 249],⟨areaIndex (3,5,7),false,(637429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 36, 254, 256, 258, 248, 39],⟨areaIndex (3,7,9),true,(3897/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[17, 240, 10, 256, 237, 236],⟨areaIndex (0,2,8),false,(663131/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(663131/1000000)⟩, ⟨areaIndex (3,7,9),true,(3897/40000)⟩, ⟨areaIndex (3,5,7),false,(637429/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(57441/500000)⟩, ⟨areaIndex (2,3,7),true,(71713/500000)⟩, ⟨areaIndex (1,2,7),true,(113909/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(12881/100000)⟩, ⟨areaIndex (3,7,8),true,(9973/100000)⟩, ⟨areaIndex (0,7,8),true,(171399/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(213081/1000000)⟩, ⟨areaIndex (0,3,7),true,(95063/500000)⟩, ⟨areaIndex (2,8,9),true,(7919/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[18, 241, 11, 257, 56, 26],⟨areaIndex (0,4,8),true,(115971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[19, 242, 12, 258, 15, 261],⟨areaIndex (2,3,8),false,(193341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 39, 9, 251, 60, 6],⟨areaIndex (2,3,8),true,(32581/250000)⟩⟩, .regular ⟨.polynomial 30,[257, 10],⟨areaIndex (2,3,5),true,(34979/50000)⟩⟩,
   .regular ⟨.polynomial 31,[286, 14, 8],⟨areaIndex (0,2,3),true,(53319/125000)⟩⟩, .regular ⟨.polynomial 32,[287, 14, 263],⟨areaIndex (0,2,4),true,(399081/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[288, 14, 260],⟨areaIndex (0,2,8),true,(357399/1000000)⟩⟩, .regular ⟨.polynomial 61,[6, 41, 248],⟨areaIndex (0,4,9),true,(343117/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 41, 12],⟨areaIndex (1,2,3),true,(388539/1000000)⟩⟩, .regular ⟨.polynomial 57,[14, 41, 267],⟨areaIndex (1,2,4),true,(213753/500000)⟩⟩,
   .regular ⟨.polynomial 36,[41, 26, 251],⟨areaIndex (1,4,9),true,(6168/15625)⟩⟩, .regular ⟨.polynomial 37,[8, 268, 262],⟨areaIndex (2,3,4),true,(79081/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(79081/250000)⟩, ⟨areaIndex (1,4,9),true,(6168/15625)⟩, ⟨areaIndex (1,2,4),true,(213753/500000)⟩,
   ⟨areaIndex (1,2,3),true,(388539/1000000)⟩, ⟨areaIndex (0,4,9),true,(343117/1000000)⟩, ⟨areaIndex (0,2,8),true,(357399/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(399081/1000000)⟩, ⟨areaIndex (0,2,3),true,(53319/125000)⟩, ⟨areaIndex (2,3,5),true,(34979/50000)⟩,
   ⟨areaIndex (2,3,8),true,(32581/250000)⟩, ⟨areaIndex (2,3,8),false,(193341/500000)⟩, ⟨areaIndex (0,4,8),true,(115971/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[269, 23, 253],⟨areaIndex (2,4,9),true,(17219/50000)⟩⟩, .regular ⟨.polynomial 58,[269, 16, 43],⟨areaIndex (2,5,9),true,(472851/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[257, 255, 26],⟨areaIndex (4,7,9),true,(9699/31250)⟩⟩, .regular ⟨.polynomial 59,[5, 271, 30, 273, 32],⟨areaIndex (1,2,7),true,(114557/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 272, 12, 274, 33],⟨areaIndex (2,3,7),true,(143607/1000000)⟩⟩, .regular ⟨.polynomial 41,[275, 3, 4, 273, 34],⟨areaIndex (2,7,9),true,(115523/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 263, 297, 278, 16],⟨areaIndex (0,3,9),true,(31239/250000)⟩⟩, .regular ⟨.polynomial 43,[288, 20, 52, 60, 21],⟨areaIndex (1,3,9),true,(59183/500000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 270, 280, 272, 34],⟨areaIndex (3,5,9),true,(125483/1000000)⟩⟩, .regular ⟨.polynomial 45,[17, 28, 4, 270, 23],⟨areaIndex (2,3,8),true,(26081/200000)⟩⟩,
   .regular ⟨.polynomial 62,[16, 263, 14, 279, 40],⟨areaIndex (0,4,8),true,(117507/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 287, 279, 12, 281, 288, 255],⟨areaIndex (4,5,7),true,(229357/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(229357/1000000)⟩, ⟨areaIndex (0,4,8),true,(117507/1000000)⟩, ⟨areaIndex (2,3,8),true,(26081/200000)⟩,
   ⟨areaIndex (3,5,9),true,(125483/1000000)⟩, ⟨areaIndex (1,3,9),true,(59183/500000)⟩, ⟨areaIndex (0,3,9),true,(31239/250000)⟩,
   ⟨areaIndex (2,7,9),true,(115523/1000000)⟩, ⟨areaIndex (2,3,7),true,(143607/1000000)⟩, ⟨areaIndex (1,2,7),true,(114557/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(9699/31250)⟩, ⟨areaIndex (2,5,9),true,(472851/1000000)⟩, ⟨areaIndex (2,4,9),true,(17219/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 10,[280, 40, 278, 289, 44, 288, 256],⟨areaIndex (5,7,8),true,(7079/40000)⟩⟩, .regular ⟨.polynomial 47,[212, 12, 289, 19, 310, 283, 258],⟨areaIndex (0,7,9),true,(121309/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[53, 283, 275, 20, 305, 47, 40],⟨areaIndex (0,5,8),true,(186733/1000000)⟩⟩, .regular ⟨.polynomial 49,[306, 14, 272, 21, 8, 284, 41],⟨areaIndex (0,8,9),true,(13749/100000)⟩⟩,
   .regular ⟨.polynomial 50,[29, 43, 292, 24, 8, 284, 256],⟨areaIndex (1,3,7),true,(66553/500000)⟩⟩, .regular ⟨.polynomial 51,[14, 44, 293, 50, 18, 285, 257],⟨areaIndex (1,4,7),true,(9107/40000)⟩⟩,
   .regular ⟨.polynomial 63,[21, 274, 299, 287, 45, 281, 229],⟨areaIndex (1,4,8),true,(70671/500000)⟩⟩, .regular ⟨.polynomial 14,[27, 295, 300, 13, 46, 32, 265],⟨areaIndex (5,7,9),true,(270009/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[314, 42, 15],⟨areaIndex (0,2,3),true,(426733/1000000)⟩⟩, .regular ⟨.polynomial 17,[315, 7, 15],⟨areaIndex (0,2,9),true,(41229/125000)⟩⟩,
   .regular ⟨.polynomial 18,[313, 7, 283],⟨areaIndex (0,3,5),true,(372733/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 7, 276],⟨areaIndex (0,4,9),true,(347997/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(347997/1000000)⟩, ⟨areaIndex (0,3,5),true,(372733/1000000)⟩, ⟨areaIndex (0,2,9),true,(41229/125000)⟩,
   ⟨areaIndex (0,2,3),true,(426733/1000000)⟩, ⟨areaIndex (5,7,9),true,(270009/1000000)⟩, ⟨areaIndex (1,4,8),true,(70671/500000)⟩,
   ⟨areaIndex (1,4,7),true,(9107/40000)⟩, ⟨areaIndex (1,3,7),true,(66553/500000)⟩, ⟨areaIndex (0,8,9),true,(13749/100000)⟩,
   ⟨areaIndex (0,5,8),true,(186733/1000000)⟩, ⟨areaIndex (0,7,9),true,(121309/1000000)⟩, ⟨areaIndex (5,7,8),true,(7079/40000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 19,[20, 7, 19],⟨areaIndex (1,2,3),true,(39127/100000)⟩⟩, .regular ⟨.polynomial 56,[21, 7, 295],⟨areaIndex (1,2,4),true,(13601/31250)⟩⟩,
   .regular ⟨.polynomial 60,[22, 51, 292],⟨areaIndex (1,2,8),true,(327617/1000000)⟩⟩, .regular ⟨.polynomial 20,[17, 296, 290],⟨areaIndex (2,3,4),true,(63281/200000)⟩⟩,
   .regular ⟨.polynomial 21,[298, 296, 16],⟨areaIndex (2,4,5),true,(415357/1000000)⟩⟩, .regular ⟨.polynomial 22,[297, 295, 16],⟨areaIndex (2,5,8),true,(14519/40000)⟩⟩,
   .regular ⟨.polynomial 23,[298, 24, 10],⟨areaIndex (2,5,9),true,(119633/250000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,9),false,(584643/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[31],⟨areaIndex (2,4,5),false,(32781/50000)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [6, 277] ⟨areaIndex (1,8,9),true,(10411/62500)⟩,
   .regular ⟨.polynomial 27,[9],⟨areaIndex (1,2,5),true,(39127/100000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(584643/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(584643/1000000)⟩, ⟨areaIndex (1,2,5),true,(39127/100000)⟩, ⟨areaIndex (1,8,9),true,(10411/62500)⟩,
   ⟨areaIndex (2,4,5),false,(32781/50000)⟩, ⟨areaIndex (2,4,9),false,(584643/1000000)⟩, ⟨areaIndex (2,5,9),true,(119633/250000)⟩,
   ⟨areaIndex (2,5,8),true,(14519/40000)⟩, ⟨areaIndex (2,4,5),true,(415357/1000000)⟩, ⟨areaIndex (2,3,4),true,(63281/200000)⟩,
   ⟨areaIndex (1,2,8),true,(327617/1000000)⟩, ⟨areaIndex (1,2,4),true,(13601/31250)⟩, ⟨areaIndex (1,2,3),true,(39127/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[48, 302, 56, 330, 29, 308, 293],⟨areaIndex (3,7,9),true,(97481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[285, 300, 26, 328, 236, 20, 19],⟨areaIndex (1,7,8),true,(30323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[286, 301, 27, 329, 24, 1, 35],⟨areaIndex (7,8,9),true,(12493/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[286, 300, 24, 330, 17, 311, 8],⟨areaIndex (2,8,9),true,(159683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[284, 34, 316, 36, 342, 19, 33],⟨areaIndex (0,3,7),true,(194081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[285, 35, 317, 37, 342, 47, 17],⟨areaIndex (0,4,7),true,(218467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[286, 36, 318, 38, 60, 47, 26],⟨areaIndex (0,7,8),true,(173063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[287, 37, 319, 39, 322, 33, 300],⟨areaIndex (3,7,8),true,(99917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[255, 305, 14, 34, 347, 346, 344],⟨areaIndex (0,1,8),true,(64491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[12, 33, 313, 315, 19, 10],⟨areaIndex (1,2,7),true,(117239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 34, 314, 316, 18, 54],⟨areaIndex (2,3,7),true,(144117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[14, 35, 315, 317, 46, 16],⟨areaIndex (2,7,9),true,(11673/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(11673/100000)⟩, ⟨areaIndex (2,3,7),true,(144117/1000000)⟩, ⟨areaIndex (1,2,7),true,(117239/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(64491/500000)⟩, ⟨areaIndex (3,7,8),true,(99917/1000000)⟩, ⟨areaIndex (0,7,8),true,(173063/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(218467/1000000)⟩, ⟨areaIndex (0,3,7),true,(194081/1000000)⟩, ⟨areaIndex (2,8,9),true,(159683/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(12493/100000)⟩, ⟨areaIndex (1,7,8),true,(30323/250000)⟩, ⟨areaIndex (3,7,9),true,(97481/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 36, 316, 318, 259, 312],⟨areaIndex (3,5,7),false,(159123/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 37, 317, 319, 321, 311, 40],⟨areaIndex (3,7,9),true,(97607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[18, 303, 10, 319, 300, 299],⟨areaIndex (0,2,8),false,(662439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[19, 304, 11, 320, 57, 27],⟨areaIndex (0,4,8),true,(59419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[20, 305, 12, 321, 16, 324],⟨areaIndex (2,3,8),false,(7677/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 40, 9, 314, 61, 6],⟨areaIndex (2,3,8),true,(65439/500000)⟩⟩,
   .regular ⟨.polynomial 30,[320, 10],⟨areaIndex (2,3,5),true,(699767/1000000)⟩⟩, .regular ⟨.polynomial 31,[349, 14, 8],⟨areaIndex (0,2,3),true,(215599/500000)⟩⟩,
   .regular ⟨.polynomial 32,[350, 14, 326],⟨areaIndex (0,2,4),true,(404467/1000000)⟩⟩, .regular ⟨.polynomial 33,[351, 14, 323],⟨areaIndex (0,2,8),true,(359063/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[6, 42, 311],⟨areaIndex (0,4,9),true,(21833/62500)⟩⟩, .regular ⟨.polynomial 0,[13, 42, 12],⟨areaIndex (1,2,3),true,(197231/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(197231/500000)⟩, ⟨areaIndex (0,4,9),true,(21833/62500)⟩, ⟨areaIndex (0,2,8),true,(359063/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(404467/1000000)⟩, ⟨areaIndex (0,2,3),true,(215599/500000)⟩, ⟨areaIndex (2,3,5),true,(699767/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(65439/500000)⟩, ⟨areaIndex (2,3,8),false,(7677/20000)⟩, ⟨areaIndex (0,4,8),true,(59419/500000)⟩,
   ⟨areaIndex (0,2,8),false,(662439/1000000)⟩, ⟨areaIndex (3,7,9),true,(97607/1000000)⟩, ⟨areaIndex (3,5,7),false,(159123/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 57,[14, 42, 330],⟨areaIndex (1,2,4),true,(218957/500000)⟩⟩, .regular ⟨.polynomial 36,[42, 27, 314],⟨areaIndex (1,4,9),true,(200459/500000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 331, 325],⟨areaIndex (2,3,4),true,(158439/500000)⟩⟩, .regular ⟨.polynomial 38,[332, 23, 316],⟨areaIndex (2,4,9),true,(345683/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[332, 16, 44],⟨areaIndex (2,5,9),true,(479739/1000000)⟩⟩, .regular ⟨.polynomial 40,[320, 318, 26],⟨areaIndex (4,7,9),true,(31093/100000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 334, 31, 336, 33],⟨areaIndex (1,2,7),true,(5881/50000)⟩⟩, .regular ⟨.polynomial 2,[4, 335, 12, 337, 34],⟨areaIndex (2,3,7),true,(144211/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[338, 3, 4, 336, 35],⟨areaIndex (2,7,9),true,(58543/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 326, 360, 341, 16],⟨areaIndex (0,3,9),true,(127003/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[351, 20, 53, 61, 21],⟨areaIndex (1,3,9),true,(119331/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 333, 343, 335, 35],⟨areaIndex (3,5,9),true,(63053/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(63053/500000)⟩, ⟨areaIndex (1,3,9),true,(119331/1000000)⟩, ⟨areaIndex (0,3,9),true,(127003/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(58543/500000)⟩, ⟨areaIndex (2,3,7),true,(144211/1000000)⟩, ⟨areaIndex (1,2,7),true,(5881/50000)⟩,
   ⟨areaIndex (4,7,9),true,(31093/100000)⟩, ⟨areaIndex (2,5,9),true,(479739/1000000)⟩, ⟨areaIndex (2,4,9),true,(345683/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(158439/500000)⟩, ⟨areaIndex (1,4,9),true,(200459/500000)⟩, ⟨areaIndex (1,2,4),true,(218957/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 45,[17, 28, 4, 333, 23],⟨areaIndex (2,3,8),true,(130921/1000000)⟩⟩, .regular ⟨.polynomial 62,[16, 326, 14, 342, 41],⟨areaIndex (0,4,8),true,(119907/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[45, 350, 342, 12, 344, 351, 318],⟨areaIndex (4,5,7),true,(7219/31250)⟩⟩, .regular ⟨.polynomial 10,[343, 41, 341, 352, 45, 351, 319],⟨areaIndex (5,7,8),true,(8899/50000)⟩⟩,
   .regular ⟨.polynomial 47,[275, 12, 352, 19, 373, 346, 321],⟨areaIndex (0,7,9),true,(12221/100000)⟩⟩, .regular ⟨.polynomial 48,[54, 346, 338, 20, 368, 48, 41],⟨areaIndex (0,5,8),true,(189701/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[369, 14, 335, 21, 8, 347, 42],⟨areaIndex (0,8,9),true,(139529/1000000)⟩⟩, .regular ⟨.polynomial 50,[29, 44, 355, 24, 8, 347, 319],⟨areaIndex (1,3,7),true,(134273/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 45, 356, 51, 18, 348, 320],⟨areaIndex (1,4,7),true,(5799/25000)⟩⟩, .regular ⟨.polynomial 63,[21, 337, 362, 350, 46, 344, 292],⟨areaIndex (1,4,8),true,(17851/125000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 358, 363, 13, 47, 32, 328],⟨areaIndex (5,7,9),true,(272911/1000000)⟩⟩, .regular ⟨.polynomial 54,[377, 42, 15],⟨areaIndex (0,2,3),true,(107823/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(107823/250000)⟩, ⟨areaIndex (5,7,9),true,(272911/1000000)⟩, ⟨areaIndex (1,4,8),true,(17851/125000)⟩,
   ⟨areaIndex (1,4,7),true,(5799/25000)⟩, ⟨areaIndex (1,3,7),true,(134273/1000000)⟩, ⟨areaIndex (0,8,9),true,(139529/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(189701/1000000)⟩, ⟨areaIndex (0,7,9),true,(12221/100000)⟩, ⟨areaIndex (5,7,8),true,(8899/50000)⟩,
   ⟨areaIndex (4,5,7),true,(7219/31250)⟩, ⟨areaIndex (0,4,8),true,(119907/1000000)⟩, ⟨areaIndex (2,3,8),true,(130921/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 17,[378, 7, 15],⟨areaIndex (0,2,9),true,(41537/125000)⟩⟩, .regular ⟨.polynomial 18,[376, 7, 346],⟨areaIndex (0,3,5),true,(375701/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[12, 7, 339],⟨areaIndex (0,4,9),true,(88109/250000)⟩⟩, .regular ⟨.polynomial 19,[20, 7, 19],⟨areaIndex (1,2,3),true,(49513/125000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 7, 358],⟨areaIndex (1,2,4),true,(22129/50000)⟩⟩, .regular ⟨.polynomial 60,[22, 51, 355],⟨areaIndex (1,2,8),true,(41489/125000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 359, 353],⟨areaIndex (2,3,4),true,(316921/1000000)⟩⟩, .regular ⟨.polynomial 21,[361, 359, 16],⟨areaIndex (2,4,5),true,(26063/62500)⟩⟩,
   .regular ⟨.polynomial 22,[360, 358, 16],⟨areaIndex (2,5,8),true,(18199/50000)⟩⟩, .regular ⟨.polynomial 23,[361, 24, 10],⟨areaIndex (2,5,9),true,(482997/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,9),false,(36437/62500)⟩⟩, .regular ⟨.polynomial 25,[31],⟨areaIndex (2,4,5),false,(654317/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(654317/1000000)⟩, ⟨areaIndex (2,4,9),false,(36437/62500)⟩, ⟨areaIndex (2,5,9),true,(482997/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(18199/50000)⟩, ⟨areaIndex (2,4,5),true,(26063/62500)⟩, ⟨areaIndex (2,3,4),true,(316921/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(41489/125000)⟩, ⟨areaIndex (1,2,4),true,(22129/50000)⟩, ⟨areaIndex (1,2,3),true,(49513/125000)⟩,
   ⟨areaIndex (0,4,9),true,(88109/250000)⟩, ⟨areaIndex (0,3,5),true,(375701/1000000)⟩, ⟨areaIndex (0,2,9),true,(41537/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [6, 340] ⟨areaIndex (1,8,9),true,(168759/1000000)⟩, .regular ⟨.polynomial 27,[9],⟨areaIndex (1,2,5),true,(49513/125000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(36437/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[48, 365, 56, 393, 29, 371, 356],⟨areaIndex (3,7,9),true,(97773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[348, 363, 26, 391, 299, 20, 19],⟨areaIndex (1,7,8),true,(15257/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[349, 364, 27, 392, 24, 1, 35],⟨areaIndex (7,8,9),true,(31331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[349, 363, 24, 393, 17, 374, 8],⟨areaIndex (2,8,9),true,(6417/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[347, 34, 379, 36, 405, 19, 33],⟨areaIndex (0,3,7),true,(24537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[348, 35, 380, 37, 405, 47, 17],⟨areaIndex (0,4,7),true,(221943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[349, 36, 381, 38, 60, 47, 26],⟨areaIndex (0,7,8),true,(87/500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[350, 37, 382, 39, 385, 33, 363],⟨areaIndex (3,7,8),true,(100013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[318, 368, 14, 34, 410, 409, 407],⟨areaIndex (0,1,8),true,(129081/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(129081/1000000)⟩, ⟨areaIndex (3,7,8),true,(100013/1000000)⟩, ⟨areaIndex (0,7,8),true,(87/500)⟩,
   ⟨areaIndex (0,4,7),true,(221943/1000000)⟩, ⟨areaIndex (0,3,7),true,(24537/125000)⟩, ⟨areaIndex (2,8,9),true,(6417/40000)⟩,
   ⟨areaIndex (7,8,9),true,(31331/250000)⟩, ⟨areaIndex (1,7,8),true,(15257/125000)⟩, ⟨areaIndex (3,7,9),true,(97773/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(36437/62500)⟩, ⟨areaIndex (1,2,5),true,(49513/125000)⟩, ⟨areaIndex (1,8,9),true,(168759/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[12, 33, 376, 378, 19, 10],⟨areaIndex (1,2,7),true,(29801/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 34, 377, 379, 18, 54],⟨areaIndex (2,3,7),true,(18063/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[14, 35, 378, 380, 46, 16],⟨areaIndex (2,7,9),true,(58891/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 36, 379, 381, 322, 375],⟨areaIndex (3,5,7),false,(635953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[17, 365, 9, 381, 362, 361],⟨areaIndex (0,2,8),false,(331011/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[18, 366, 10, 382, 56, 26],⟨areaIndex (0,4,8),true,(60371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[19, 367, 11, 383, 15, 386],⟨areaIndex (2,3,8),false,(382157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 39, 8, 376, 60, 5],⟨areaIndex (2,3,8),true,(6559/50000)⟩⟩,
   .regular ⟨.polynomial 30,[382, 9],⟨areaIndex (2,3,5),true,(699863/1000000)⟩⟩, .regular ⟨.polynomial 31,[411, 13, 7],⟨areaIndex (0,2,3),true,(2169/5000)⟩⟩,
   .regular ⟨.polynomial 32,[412, 13, 388],⟨areaIndex (0,2,4),true,(407943/1000000)⟩⟩, .regular ⟨.polynomial 33,[413, 13, 385],⟨areaIndex (0,2,8),true,(9/25)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(9/25)⟩, ⟨areaIndex (0,2,4),true,(407943/1000000)⟩, ⟨areaIndex (0,2,3),true,(2169/5000)⟩,
   ⟨areaIndex (2,3,5),true,(699863/1000000)⟩, ⟨areaIndex (2,3,8),true,(6559/50000)⟩, ⟨areaIndex (2,3,8),false,(382157/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(60371/500000)⟩, ⟨areaIndex (0,2,8),false,(331011/500000)⟩, ⟨areaIndex (3,5,7),false,(635953/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(58891/500000)⟩, ⟨areaIndex (2,3,7),true,(18063/125000)⟩, ⟨areaIndex (1,2,7),true,(29801/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 61,[6, 41, 373],⟨areaIndex (0,4,9),true,(353271/1000000)⟩⟩, .regular ⟨.polynomial 0,[12, 41, 11],⟨areaIndex (1,2,3),true,(397981/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[13, 41, 392],⟨areaIndex (1,2,4),true,(111041/250000)⟩⟩, .regular ⟨.polynomial 36,[41, 26, 376],⟨areaIndex (1,4,9),true,(404567/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 393, 387],⟨areaIndex (2,3,4),true,(15859/50000)⟩⟩, .regular ⟨.polynomial 38,[394, 22, 378],⟨areaIndex (2,4,9),true,(13857/40000)⟩⟩,
   .regular ⟨.polynomial 58,[394, 15, 43],⟨areaIndex (2,5,9),true,(483693/1000000)⟩⟩, .regular ⟨.polynomial 39,[388, 20, 51],⟨areaIndex (3,5,7),true,(370993/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[383, 381, 26],⟨areaIndex (4,7,9),true,(77831/250000)⟩⟩, .regular ⟨.polynomial 59,[6, 397, 31, 399, 33],⟨areaIndex (1,2,7),true,(119429/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 398, 13, 400, 34],⟨areaIndex (2,3,7),true,(28911/200000)⟩⟩, .regular ⟨.polynomial 41,[401, 4, 5, 399, 35],⟨areaIndex (2,7,9),true,(117987/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(117987/1000000)⟩, ⟨areaIndex (2,3,7),true,(28911/200000)⟩, ⟨areaIndex (1,2,7),true,(119429/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(77831/250000)⟩, ⟨areaIndex (3,5,7),true,(370993/1000000)⟩, ⟨areaIndex (2,5,9),true,(483693/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(13857/40000)⟩, ⟨areaIndex (2,3,4),true,(15859/50000)⟩, ⟨areaIndex (1,4,9),true,(404567/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(111041/250000)⟩, ⟨areaIndex (1,2,3),true,(397981/1000000)⟩, ⟨areaIndex (0,4,9),true,(353271/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 42,[14, 389, 423, 404, 17],⟨areaIndex (0,3,9),true,(128199/1000000)⟩⟩, .regular ⟨.polynomial 43,[414, 33, 53, 61, 21],⟨areaIndex (1,3,9),true,(7497/62500)⟩⟩,
   .regular ⟨.polynomial 44,[17, 396, 406, 398, 35],⟨areaIndex (3,5,9),true,(126479/1000000)⟩⟩, .regular ⟨.polynomial 45,[18, 28, 4, 396, 23],⟨areaIndex (2,3,8),true,(131203/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 389, 15, 405, 41],⟨areaIndex (0,4,8),true,(12143/100000)⟩⟩, .regular ⟨.polynomial 46,[39, 9, 418, 405, 348],⟨areaIndex (1,5,7),true,(112131/500000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 414, 406, 14, 408, 415, 382],⟨areaIndex (4,5,7),true,(57997/250000)⟩⟩, .regular ⟨.polynomial 10,[407, 42, 405, 416, 46, 415, 383],⟨areaIndex (5,7,8),true,(17857/100000)⟩⟩,
   .regular ⟨.polynomial 47,[339, 14, 416, 21, 437, 410, 385],⟨areaIndex (0,7,9),true,(15347/125000)⟩⟩, .regular ⟨.polynomial 48,[55, 410, 402, 22, 432, 49, 42],⟨areaIndex (0,5,8),true,(19153/100000)⟩⟩,
   .regular ⟨.polynomial 49,[433, 16, 399, 23, 9, 411, 43],⟨areaIndex (0,8,9),true,(35197/250000)⟩⟩, .regular ⟨.polynomial 50,[43, 45, 419, 26, 9, 411, 383],⟨areaIndex (1,3,7),true,(134983/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(134983/1000000)⟩, ⟨areaIndex (0,8,9),true,(35197/250000)⟩, ⟨areaIndex (0,5,8),true,(19153/100000)⟩,
   ⟨areaIndex (0,7,9),true,(15347/125000)⟩, ⟨areaIndex (5,7,8),true,(17857/100000)⟩, ⟨areaIndex (4,5,7),true,(57997/250000)⟩,
   ⟨areaIndex (1,5,7),true,(112131/500000)⟩, ⟨areaIndex (0,4,8),true,(12143/100000)⟩, ⟨areaIndex (2,3,8),true,(131203/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(126479/1000000)⟩, ⟨areaIndex (1,3,9),true,(7497/62500)⟩, ⟨areaIndex (0,3,9),true,(128199/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 51,[15, 46, 420, 52, 20, 412, 384],⟨areaIndex (1,4,7),true,(234487/1000000)⟩⟩, .regular ⟨.polynomial 63,[23, 401, 426, 414, 47, 408, 356],⟨areaIndex (1,4,8),true,(28733/200000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 422, 427, 14, 48, 46, 392],⟨areaIndex (5,7,9),true,(137311/500000)⟩⟩, .regular ⟨.polynomial 54,[441, 43, 16],⟨areaIndex (0,2,3),true,(433851/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[442, 7, 16],⟨areaIndex (0,2,9),true,(333763/1000000)⟩⟩, .regular ⟨.polynomial 18,[440, 7, 410],⟨areaIndex (0,3,5),true,(37753/100000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 7, 403],⟨areaIndex (0,4,9),true,(177609/500000)⟩⟩, .regular ⟨.polynomial 19,[21, 7, 20],⟨areaIndex (1,2,3),true,(398967/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[22, 7, 422],⟨areaIndex (1,2,4),true,(111729/250000)⟩⟩, .regular ⟨.polynomial 60,[23, 52, 419],⟨areaIndex (1,2,8),true,(66897/200000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 423, 417],⟨areaIndex (2,3,4),true,(317203/1000000)⟩⟩, .regular ⟨.polynomial 21,[425, 423, 16],⟨areaIndex (2,4,5),true,(104497/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(104497/250000)⟩, ⟨areaIndex (2,3,4),true,(317203/1000000)⟩, ⟨areaIndex (1,2,8),true,(66897/200000)⟩,
   ⟨areaIndex (1,2,4),true,(111729/250000)⟩, ⟨areaIndex (1,2,3),true,(398967/1000000)⟩, ⟨areaIndex (0,4,9),true,(177609/500000)⟩,
   ⟨areaIndex (0,3,5),true,(37753/100000)⟩, ⟨areaIndex (0,2,9),true,(333763/1000000)⟩, ⟨areaIndex (0,2,3),true,(433851/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(137311/500000)⟩, ⟨areaIndex (1,4,8),true,(28733/200000)⟩, ⟨areaIndex (1,4,7),true,(234487/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 22,[424, 422, 16],⟨areaIndex (2,5,8),true,(36457/100000)⟩⟩, .regular ⟨.polynomial 23,[425, 25, 10],⟨areaIndex (2,5,9),true,(485609/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,9),false,(145503/250000)⟩⟩, .regular ⟨.polynomial 25,[33],⟨areaIndex (2,4,5),false,(26143/40000)⟩⟩,
   .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [6, 404] ⟨areaIndex (1,8,9),true,(42517/250000)⟩, .regular ⟨.polynomial 27,[9],⟨areaIndex (1,2,5),true,(398967/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(145503/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[50, 429, 57, 457, 30, 435, 420],⟨areaIndex (3,7,9),true,(12243/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[412, 427, 27, 455, 23, 0, 35],⟨areaIndex (7,8,9),true,(125567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[412, 426, 23, 456, 364, 21, 27],⟨areaIndex (1,7,8),true,(4901/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[413, 427, 24, 457, 17, 438, 8],⟨areaIndex (2,8,9),true,(80431/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[411, 35, 443, 37, 469, 19, 34],⟨areaIndex (0,3,7),true,(49391/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(49391/250000)⟩, ⟨areaIndex (2,8,9),true,(80431/500000)⟩, ⟨areaIndex (1,7,8),true,(4901/40000)⟩,
   ⟨areaIndex (7,8,9),true,(125567/1000000)⟩, ⟨areaIndex (3,7,9),true,(12243/125000)⟩, ⟨areaIndex (2,3,4),false,(145503/250000)⟩,
   ⟨areaIndex (1,2,5),true,(398967/1000000)⟩, ⟨areaIndex (1,8,9),true,(42517/250000)⟩, ⟨areaIndex (2,4,5),false,(26143/40000)⟩,
   ⟨areaIndex (2,4,9),false,(145503/250000)⟩, ⟨areaIndex (2,5,9),true,(485609/1000000)⟩, ⟨areaIndex (2,5,8),true,(36457/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[412, 36, 444, 38, 469, 49, 17],⟨areaIndex (0,4,7),true,(112057/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[413, 37, 445, 39, 61, 49, 26],⟨areaIndex (0,7,8),true,(21821/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[414, 38, 446, 40, 449, 34, 427],⟨areaIndex (3,7,8),true,(20013/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[382, 432, 14, 35, 474, 473, 471],⟨areaIndex (0,1,8),true,(6457/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[12, 33, 440, 442, 19, 10],⟨areaIndex (1,2,7),true,(30091/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 34, 441, 443, 18, 56],⟨areaIndex (2,3,7),true,(72361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[14, 35, 442, 444, 48, 16],⟨areaIndex (2,7,9),true,(118393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 36, 443, 445, 386, 439],⟨areaIndex (3,5,7),false,(127129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[17, 429, 9, 445, 426, 425],⟨areaIndex (0,2,8),false,(661773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[18, 430, 10, 446, 58, 26],⟨areaIndex (0,4,8),true,(24389/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[19, 431, 11, 447, 15, 450],⟨areaIndex (2,3,8),false,(11911/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 39, 8, 440, 62, 5],⟨areaIndex (2,3,8),true,(32837/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(32837/250000)⟩, ⟨areaIndex (2,3,8),false,(11911/31250)⟩, ⟨areaIndex (0,4,8),true,(24389/200000)⟩,
   ⟨areaIndex (0,2,8),false,(661773/1000000)⟩, ⟨areaIndex (3,5,7),false,(127129/200000)⟩, ⟨areaIndex (2,7,9),true,(118393/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(72361/500000)⟩, ⟨areaIndex (1,2,7),true,(30091/250000)⟩, ⟨areaIndex (0,1,8),true,(6457/50000)⟩,
   ⟨areaIndex (3,7,8),true,(20013/200000)⟩, ⟨areaIndex (0,7,8),true,(21821/125000)⟩, ⟨areaIndex (0,4,7),true,(112057/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 30,[446, 9],⟨areaIndex (2,3,5),true,(139983/200000)⟩⟩, .regular ⟨.polynomial 31,[475, 13, 7],⟨areaIndex (0,2,3),true,(217643/500000)⟩⟩,
   .regular ⟨.polynomial 32,[476, 13, 452],⟨areaIndex (0,2,4),true,(205057/500000)⟩⟩, .regular ⟨.polynomial 33,[477, 13, 449],⟨areaIndex (0,2,8),true,(45071/125000)⟩⟩,
   .regular ⟨.polynomial 61,[6, 41, 437],⟨areaIndex (0,4,9),true,(355733/1000000)⟩⟩, .regular ⟨.polynomial 0,[12, 41, 11],⟨areaIndex (1,2,3),true,(400069/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[13, 41, 456],⟨areaIndex (1,2,4),true,(447851/1000000)⟩⟩, .regular ⟨.polynomial 36,[41, 26, 440],⟨areaIndex (1,4,9),true,(406733/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 457, 451],⟨areaIndex (2,3,4),true,(79337/250000)⟩⟩, .regular ⟨.polynomial 38,[458, 22, 442],⟨areaIndex (2,4,9),true,(173431/500000)⟩⟩,
   .regular ⟨.polynomial 58,[458, 15, 43],⟨areaIndex (2,5,9),true,(97203/200000)⟩⟩, .regular ⟨.polynomial 39,[452, 20, 51],⟨areaIndex (3,5,7),true,(74327/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(74327/200000)⟩, ⟨areaIndex (2,5,9),true,(97203/200000)⟩, ⟨areaIndex (2,4,9),true,(173431/500000)⟩,
   ⟨areaIndex (2,3,4),true,(79337/250000)⟩, ⟨areaIndex (1,4,9),true,(406733/1000000)⟩, ⟨areaIndex (1,2,4),true,(447851/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(400069/1000000)⟩, ⟨areaIndex (0,4,9),true,(355733/1000000)⟩, ⟨areaIndex (0,2,8),true,(45071/125000)⟩,
   ⟨areaIndex (0,2,4),true,(205057/500000)⟩, ⟨areaIndex (0,2,3),true,(217643/500000)⟩, ⟨areaIndex (2,3,5),true,(139983/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 40,[447, 445, 27],⟨areaIndex (4,7,9),true,(311567/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 461, 31, 463, 33],⟨areaIndex (1,2,7),true,(120497/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 462, 13, 464, 34],⟨areaIndex (2,3,7),true,(579/4000)⟩⟩, .regular ⟨.polynomial 41,[465, 4, 5, 463, 35],⟨areaIndex (2,7,9),true,(118513/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 453, 487, 468, 17],⟨areaIndex (0,3,9),true,(1289/10000)⟩⟩, .regular ⟨.polynomial 43,[478, 33, 53, 62, 21],⟨areaIndex (1,3,9),true,(60197/500000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 27, 3, 459, 22],⟨areaIndex (2,3,8),true,(821/6250)⟩⟩, .regular ⟨.polynomial 62,[16, 452, 14, 468, 40],⟨areaIndex (0,4,8),true,(979/8000)⟩⟩,
   .regular ⟨.polynomial 46,[38, 8, 481, 468, 411],⟨areaIndex (1,5,7),true,(56429/250000)⟩⟩, .regular ⟨.polynomial 64,[469, 480, 467, 482, 44, 57, 447],⟨areaIndex (5,7,8),true,(89471/500000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 478, 470, 14, 472, 479, 446],⟨areaIndex (4,5,7),true,(23257/100000)⟩⟩, .regular ⟨.polynomial 47,[402, 13, 479, 20, 500, 473, 448],⟨areaIndex (0,7,9),true,(61563/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(61563/500000)⟩, ⟨areaIndex (4,5,7),true,(23257/100000)⟩, ⟨areaIndex (5,7,8),true,(89471/500000)⟩,
   ⟨areaIndex (1,5,7),true,(56429/250000)⟩, ⟨areaIndex (0,4,8),true,(979/8000)⟩, ⟨areaIndex (2,3,8),true,(821/6250)⟩,
   ⟨areaIndex (1,3,9),true,(60197/500000)⟩, ⟨areaIndex (0,3,9),true,(1289/10000)⟩, ⟨areaIndex (2,7,9),true,(118513/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(579/4000)⟩, ⟨areaIndex (1,2,7),true,(120497/1000000)⟩, ⟨areaIndex (4,7,9),true,(311567/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 48,[54, 473, 465, 21, 495, 48, 41],⟨areaIndex (0,5,8),true,(24081/125000)⟩⟩, .regular ⟨.polynomial 49,[496, 15, 462, 22, 8, 474, 42],⟨areaIndex (0,8,9),true,(70777/500000)⟩⟩,
   .regular ⟨.polynomial 50,[42, 44, 482, 25, 8, 474, 446],⟨areaIndex (1,3,7),true,(27089/200000)⟩⟩, .regular ⟨.polynomial 51,[14, 45, 483, 51, 19, 475, 447],⟨areaIndex (1,4,7),true,(235991/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[22, 464, 489, 477, 46, 471, 419],⟨areaIndex (1,4,8),true,(36043/250000)⟩⟩, .regular ⟨.polynomial 14,[28, 485, 490, 13, 47, 45, 455],⟨areaIndex (5,7,9),true,(11027/40000)⟩⟩,
   .regular ⟨.polynomial 54,[504, 42, 15],⟨areaIndex (0,2,3),true,(217657/500000)⟩⟩, .regular ⟨.polynomial 17,[505, 7, 15],⟨areaIndex (0,2,9),true,(334639/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[503, 7, 473],⟨areaIndex (0,3,5),true,(47331/125000)⟩⟩, .regular ⟨.polynomial 55,[13, 7, 466],⟨areaIndex (0,4,9),true,(356929/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 7, 19],⟨areaIndex (1,2,3),true,(100173/250000)⟩⟩, .regular ⟨.polynomial 56,[21, 7, 485],⟨areaIndex (1,2,4),true,(28093/62500)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(28093/62500)⟩, ⟨areaIndex (1,2,3),true,(100173/250000)⟩, ⟨areaIndex (0,4,9),true,(356929/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(47331/125000)⟩, ⟨areaIndex (0,2,9),true,(334639/1000000)⟩, ⟨areaIndex (0,2,3),true,(217657/500000)⟩,
   ⟨areaIndex (5,7,9),true,(11027/40000)⟩, ⟨areaIndex (1,4,8),true,(36043/250000)⟩, ⟨areaIndex (1,4,7),true,(235991/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(27089/200000)⟩, ⟨areaIndex (0,8,9),true,(70777/500000)⟩, ⟨areaIndex (0,5,8),true,(24081/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 60,[22, 50, 482],⟨areaIndex (1,2,8),true,(168011/500000)⟩⟩, .regular ⟨.polynomial 20,[18, 486, 480],⟨areaIndex (2,3,4),true,(3967/12500)⟩⟩,
   .regular ⟨.polynomial 21,[488, 486, 15],⟨areaIndex (2,4,5),true,(41857/100000)⟩⟩, .regular ⟨.polynomial 22,[487, 485, 17],⟨areaIndex (2,5,8),true,(182471/500000)⟩⟩,
   .regular ⟨.polynomial 23,[488, 24, 10],⟨areaIndex (2,5,9),true,(121797/250000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,9),false,(58143/100000)⟩⟩,
   .regular ⟨.polynomial 25,[32],⟨areaIndex (2,4,5),false,(326569/500000)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [6, 467] ⟨areaIndex (1,8,9),true,(170849/1000000)⟩,
   .regular ⟨.polynomial 27,[9],⟨areaIndex (1,2,5),true,(100173/250000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(58143/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[49, 492, 56, 520, 29, 498, 483],⟨areaIndex (3,7,9),true,(19609/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[475, 490, 27, 518, 23, 0, 34],⟨areaIndex (7,8,9),true,(125713/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(125713/1000000)⟩, ⟨areaIndex (3,7,9),true,(19609/200000)⟩, ⟨areaIndex (2,3,4),false,(58143/100000)⟩,
   ⟨areaIndex (1,2,5),true,(100173/250000)⟩, ⟨areaIndex (1,8,9),true,(170849/1000000)⟩, ⟨areaIndex (2,4,5),false,(326569/500000)⟩,
   ⟨areaIndex (2,4,9),false,(58143/100000)⟩, ⟨areaIndex (2,5,9),true,(121797/250000)⟩, ⟨areaIndex (2,5,8),true,(182471/500000)⟩,
   ⟨areaIndex (2,4,5),true,(41857/100000)⟩, ⟨areaIndex (2,3,4),true,(3967/12500)⟩, ⟨areaIndex (1,2,8),true,(168011/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[475, 489, 23, 519, 427, 21, 27],⟨areaIndex (1,7,8),true,(4913/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[476, 490, 24, 520, 17, 501, 8],⟨areaIndex (2,8,9),true,(1289/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[474, 34, 506, 36, 532, 19, 33],⟨areaIndex (0,3,7),true,(99149/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[475, 35, 507, 37, 532, 48, 17],⟨areaIndex (0,4,7),true,(225443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[476, 36, 508, 38, 60, 48, 26],⟨areaIndex (0,7,8),true,(34983/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[477, 37, 509, 39, 512, 34, 490],⟨areaIndex (3,7,8),true,(50047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 31, 502, 504, 18, 9],⟨areaIndex (1,2,7),true,(3783/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 32, 503, 505, 17, 54],⟨areaIndex (2,3,7),true,(144849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[13, 33, 504, 506, 46, 15],⟨areaIndex (2,7,9),true,(118759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 34, 505, 507, 448, 501],⟨areaIndex (3,5,7),false,(79433/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[16, 491, 8, 507, 488, 487],⟨areaIndex (0,2,8),false,(5293/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[17, 492, 9, 508, 56, 25],⟨areaIndex (0,4,8),true,(1917/15625)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(1917/15625)⟩, ⟨areaIndex (0,2,8),false,(5293/8000)⟩, ⟨areaIndex (3,5,7),false,(79433/125000)⟩,
   ⟨areaIndex (2,7,9),true,(118759/1000000)⟩, ⟨areaIndex (2,3,7),true,(144849/1000000)⟩, ⟨areaIndex (1,2,7),true,(3783/31250)⟩,
   ⟨areaIndex (3,7,8),true,(50047/500000)⟩, ⟨areaIndex (0,7,8),true,(34983/200000)⟩, ⟨areaIndex (0,4,7),true,(225443/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(99149/500000)⟩, ⟨areaIndex (2,8,9),true,(1289/8000)⟩, ⟨areaIndex (1,7,8),true,(4913/40000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[18, 493, 10, 509, 14, 512],⟨areaIndex (2,3,8),false,(76111/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 39, 7, 502, 60, 5],⟨areaIndex (2,3,8),true,(32861/250000)⟩⟩,
   .regular ⟨.polynomial 30,[508, 8],⟨areaIndex (2,3,5),true,(87493/125000)⟩⟩, .regular ⟨.polynomial 31,[537, 12, 7],⟨areaIndex (0,2,3),true,(436147/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[538, 12, 514],⟨areaIndex (0,2,4),true,(411443/1000000)⟩⟩, .regular ⟨.polynomial 61,[5, 39, 498],⟨areaIndex (0,4,9),true,(178621/500000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 39, 10],⟨areaIndex (1,2,3),true,(8027/20000)⟩⟩, .regular ⟨.polynomial 57,[12, 39, 517],⟨areaIndex (1,2,4),true,(450047/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[39, 24, 501],⟨areaIndex (1,4,9),true,(408021/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 518, 512],⟨areaIndex (2,3,4),true,(79361/250000)⟩⟩,
   .regular ⟨.polynomial 38,[519, 20, 503],⟨areaIndex (2,4,9),true,(2777/8000)⟩⟩, .regular ⟨.polynomial 58,[519, 14, 41],⟨areaIndex (2,5,9),true,(243717/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(243717/500000)⟩, ⟨areaIndex (2,4,9),true,(2777/8000)⟩, ⟨areaIndex (2,3,4),true,(79361/250000)⟩,
   ⟨areaIndex (1,4,9),true,(408021/1000000)⟩, ⟨areaIndex (1,2,4),true,(450047/1000000)⟩, ⟨areaIndex (1,2,3),true,(8027/20000)⟩,
   ⟨areaIndex (0,4,9),true,(178621/500000)⟩, ⟨areaIndex (0,2,4),true,(411443/1000000)⟩, ⟨areaIndex (0,2,3),true,(436147/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(87493/125000)⟩, ⟨areaIndex (2,3,8),true,(32861/250000)⟩, ⟨areaIndex (2,3,8),false,(76111/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 39,[513, 18, 50],⟨areaIndex (3,5,7),true,(93009/250000)⟩⟩, .regular ⟨.polynomial 40,[508, 506, 25],⟨areaIndex (4,7,9),true,(311713/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[6, 522, 29, 524, 31],⟨areaIndex (1,2,7),true,(7571/62500)⟩⟩, .regular ⟨.polynomial 2,[5, 523, 12, 525, 32],⟨areaIndex (2,3,7),true,(28973/200000)⟩⟩,
   .regular ⟨.polynomial 41,[526, 4, 5, 524, 33],⟨areaIndex (2,7,9),true,(7427/62500)⟩⟩, .regular ⟨.polynomial 42,[13, 514, 548, 529, 16],⟨areaIndex (0,3,9),true,(4041/31250)⟩⟩,
   .regular ⟨.polynomial 65,[11, 515, 537, 530, 17],⟨areaIndex (1,3,9),true,(120809/1000000)⟩⟩, .regular ⟨.polynomial 45,[16, 25, 3, 520, 21],⟨areaIndex (2,3,8),true,(131451/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 513, 14, 529, 38],⟨areaIndex (0,4,8),true,(122951/1000000)⟩⟩, .regular ⟨.polynomial 46,[36, 8, 542, 529, 472],⟨areaIndex (1,5,7),true,(1133/5000)⟩⟩,
   .regular ⟨.polynomial 64,[530, 541, 528, 543, 42, 55, 508],⟨areaIndex (5,7,8),true,(44821/250000)⟩⟩, .regular ⟨.polynomial 9,[44, 539, 531, 14, 533, 540, 507],⟨areaIndex (4,5,7),true,(58229/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(58229/250000)⟩, ⟨areaIndex (5,7,8),true,(44821/250000)⟩, ⟨areaIndex (1,5,7),true,(1133/5000)⟩,
   ⟨areaIndex (0,4,8),true,(122951/1000000)⟩, ⟨areaIndex (2,3,8),true,(131451/1000000)⟩, ⟨areaIndex (1,3,9),true,(120809/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(4041/31250)⟩, ⟨areaIndex (2,7,9),true,(7427/62500)⟩, ⟨areaIndex (2,3,7),true,(28973/200000)⟩,
   ⟨areaIndex (1,2,7),true,(7571/62500)⟩, ⟨areaIndex (4,7,9),true,(311713/1000000)⟩, ⟨areaIndex (3,5,7),true,(93009/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 47,[463, 13, 540, 19, 561, 534, 509],⟨areaIndex (0,7,9),true,(6167/50000)⟩⟩, .regular ⟨.polynomial 48,[52, 534, 526, 20, 556, 46, 39],⟨areaIndex (0,5,8),true,(7733/40000)⟩⟩,
   .regular ⟨.polynomial 49,[557, 15, 523, 21, 8, 535, 40],⟨areaIndex (0,8,9),true,(2219/15625)⟩⟩, .regular ⟨.polynomial 50,[40, 42, 543, 24, 8, 535, 507],⟨areaIndex (1,3,7),true,(6787/50000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 43, 544, 49, 19, 536, 508],⟨areaIndex (1,4,7),true,(47379/200000)⟩⟩, .regular ⟨.polynomial 63,[22, 525, 550, 538, 44, 532, 480],⟨areaIndex (1,4,8),true,(144481/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 546, 551, 13, 45, 43, 516],⟨areaIndex (5,7,9),true,(27631/100000)⟩⟩, .regular ⟨.polynomial 17,[565, 6, 14],⟨areaIndex (0,2,9),true,(83793/250000)⟩⟩,
   .regular ⟨.polynomial 18,[563, 6, 533],⟨areaIndex (0,3,5),true,(15173/40000)⟩⟩, .regular ⟨.polynomial 55,[12, 6, 526],⟨areaIndex (0,4,9),true,(357967/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 6, 18],⟨areaIndex (1,2,3),true,(401741/1000000)⟩⟩, .regular ⟨.polynomial 56,[20, 6, 545],⟨areaIndex (1,2,4),true,(451031/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(451031/1000000)⟩, ⟨areaIndex (1,2,3),true,(401741/1000000)⟩, ⟨areaIndex (0,4,9),true,(357967/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(15173/40000)⟩, ⟨areaIndex (0,2,9),true,(83793/250000)⟩, ⟨areaIndex (5,7,9),true,(27631/100000)⟩,
   ⟨areaIndex (1,4,8),true,(144481/1000000)⟩, ⟨areaIndex (1,4,7),true,(47379/200000)⟩, ⟨areaIndex (1,3,7),true,(6787/50000)⟩,
   ⟨areaIndex (0,8,9),true,(2219/15625)⟩, ⟨areaIndex (0,5,8),true,(7733/40000)⟩, ⟨areaIndex (0,7,9),true,(6167/50000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 60,[21, 47, 542],⟨areaIndex (1,2,8),true,(336961/1000000)⟩⟩, .regular ⟨.polynomial 20,[17, 546, 540],⟨areaIndex (2,3,4),true,(317451/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[548, 546, 14],⟨areaIndex (2,4,5),true,(104729/250000)⟩⟩, .regular ⟨.polynomial 23,[547, 22, 8],⟨areaIndex (2,5,9),true,(244071/500000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(145271/250000)⟩⟩, .regular ⟨.polynomial 25,[30],⟨areaIndex (2,4,5),false,(5223/8000)⟩⟩,
   .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [5, 526] ⟨areaIndex (1,8,9),true,(171327/1000000)⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (1,2,5),true,(401741/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,4),false,(145271/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[46, 551, 52, 579, 27, 557, 542],⟨areaIndex (3,7,9),true,(12263/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[534, 549, 25, 577, 21, 0, 32],⟨areaIndex (7,8,9),true,(629/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[534, 548, 21, 578, 486, 19, 25],⟨areaIndex (1,7,8),true,(123011/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(123011/1000000)⟩, ⟨areaIndex (7,8,9),true,(629/5000)⟩, ⟨areaIndex (3,7,9),true,(12263/125000)⟩,
   ⟨areaIndex (2,3,4),false,(145271/250000)⟩, ⟨areaIndex (1,2,5),true,(401741/1000000)⟩, ⟨areaIndex (1,8,9),true,(171327/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(5223/8000)⟩, ⟨areaIndex (2,4,9),false,(145271/250000)⟩, ⟨areaIndex (2,5,9),true,(244071/500000)⟩,
   ⟨areaIndex (2,4,5),true,(104729/250000)⟩, ⟨areaIndex (2,3,4),true,(317451/1000000)⟩, ⟨areaIndex (1,2,8),true,(336961/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[535, 549, 22, 579, 16, 560, 8],⟨areaIndex (2,8,9),true,(40321/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[533, 32, 565, 34, 590, 44, 15],⟨areaIndex (0,4,7),true,(226251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[534, 33, 566, 35, 569, 30, 547],⟨areaIndex (3,7,8),true,(100111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 27, 559, 561, 15, 7],⟨areaIndex (1,2,7),true,(60737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 28, 560, 562, 14, 49],⟨areaIndex (2,3,7),true,(36231/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[11, 29, 561, 563, 42, 13],⟨areaIndex (2,7,9),true,(118981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 30, 562, 564, 505, 558],⟨areaIndex (3,5,7),false,(317677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[14, 548, 6, 564, 10, 567],⟨areaIndex (2,3,8),false,(1901/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 33, 5, 557, 53, 3],⟨areaIndex (2,3,8),true,(131501/1000000)⟩⟩, .regular ⟨.polynomial 30,[563, 6],⟨areaIndex (2,3,5),true,(699961/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[592, 8, 568],⟨areaIndex (0,2,4),true,(412251/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 31, 6],⟨areaIndex (1,2,3),true,(201069/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(201069/500000)⟩, ⟨areaIndex (0,2,4),true,(412251/1000000)⟩, ⟨areaIndex (2,3,5),true,(699961/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(131501/1000000)⟩, ⟨areaIndex (2,3,8),false,(1901/5000)⟩, ⟨areaIndex (3,5,7),false,(317677/500000)⟩,
   ⟨areaIndex (2,7,9),true,(118981/1000000)⟩, ⟨areaIndex (2,3,7),true,(36231/250000)⟩, ⟨areaIndex (1,2,7),true,(60737/500000)⟩,
   ⟨areaIndex (3,7,8),true,(100111/1000000)⟩, ⟨areaIndex (0,4,7),true,(226251/1000000)⟩, ⟨areaIndex (2,8,9),true,(40321/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 57,[8, 31, 570],⟨areaIndex (1,2,4),true,(451369/1000000)⟩⟩, .regular ⟨.polynomial 36,[31, 18, 554],⟨areaIndex (1,4,9),true,(51101/125000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 571, 565],⟨areaIndex (2,3,4),true,(317501/1000000)⟩⟩, .regular ⟨.polynomial 38,[572, 14, 556],⟨areaIndex (2,4,9),true,(86821/250000)⟩⟩,
   .regular ⟨.polynomial 58,[572, 10, 33],⟨areaIndex (2,5,9),true,(488291/1000000)⟩⟩, .regular ⟨.polynomial 40,[560, 558, 18],⟨areaIndex (4,7,9),true,(1559/5000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 574, 22, 576, 24],⟨areaIndex (1,2,7),true,(60761/500000)⟩⟩, .regular ⟨.polynomial 2,[4, 575, 9, 577, 25],⟨areaIndex (2,3,7),true,(72467/500000)⟩⟩,
   .regular ⟨.polynomial 41,[578, 3, 4, 576, 26],⟨areaIndex (2,7,9),true,(4761/40000)⟩⟩, .regular ⟨.polynomial 65,[9, 566, 588, 581, 13],⟨areaIndex (1,3,9),true,(60557/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 19, 2, 571, 15],⟨areaIndex (2,3,8),true,(26301/200000)⟩⟩, .regular ⟨.polynomial 9,[32, 587, 579, 9, 581, 588, 555],⟨areaIndex (4,5,7),true,(373/1600)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(373/1600)⟩, ⟨areaIndex (2,3,8),true,(26301/200000)⟩, ⟨areaIndex (1,3,9),true,(60557/500000)⟩,
   ⟨areaIndex (2,7,9),true,(4761/40000)⟩, ⟨areaIndex (2,3,7),true,(72467/500000)⟩, ⟨areaIndex (1,2,7),true,(60761/500000)⟩,
   ⟨areaIndex (4,7,9),true,(1559/5000)⟩, ⟨areaIndex (2,5,9),true,(488291/1000000)⟩, ⟨areaIndex (2,4,9),true,(86821/250000)⟩,
   ⟨areaIndex (2,3,4),true,(317501/1000000)⟩, ⟨areaIndex (1,4,9),true,(51101/125000)⟩, ⟨areaIndex (1,2,4),true,(451369/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 47,[511, 8, 588, 13, 609, 582, 557],⟨areaIndex (0,7,9),true,(12347/100000)⟩⟩, .regular ⟨.polynomial 48,[40, 582, 574, 14, 604, 34, 28],⟨areaIndex (0,5,8),true,(96867/500000)⟩⟩,
   .regular ⟨.polynomial 50,[28, 30, 590, 16, 4, 582, 554],⟨areaIndex (1,3,7),true,(33981/250000)⟩⟩, .regular ⟨.polynomial 51,[9, 31, 591, 36, 13, 583, 555],⟨areaIndex (1,4,7),true,(237443/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 592, 597, 7, 32, 30, 562],⟨areaIndex (5,7,9),true,(138347/500000)⟩⟩, .regular ⟨.polynomial 17,[611, 4, 8],⟨areaIndex (0,2,9),true,(67099/200000)⟩⟩,
   .regular ⟨.polynomial 18,[609, 4, 579],⟨areaIndex (0,3,5),true,(189867/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 4, 11],⟨areaIndex (1,2,3),true,(20119/50000)⟩⟩,
   .regular ⟨.polynomial 56,[13, 4, 590],⟨areaIndex (1,2,4),true,(90393/200000)⟩⟩, .regular ⟨.polynomial 60,[14, 33, 587],⟨areaIndex (1,2,8),true,(337533/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[15, 598, 13],⟨areaIndex (1,2,9),true,(333547/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 592, 586],⟨areaIndex (2,3,4),true,(63501/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(63501/200000)⟩, ⟨areaIndex (1,2,9),true,(333547/1000000)⟩, ⟨areaIndex (1,2,8),true,(337533/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(90393/200000)⟩, ⟨areaIndex (1,2,3),true,(20119/50000)⟩, ⟨areaIndex (0,3,5),true,(189867/500000)⟩,
   ⟨areaIndex (0,2,9),true,(67099/200000)⟩, ⟨areaIndex (5,7,9),true,(138347/500000)⟩, ⟨areaIndex (1,4,7),true,(237443/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(33981/250000)⟩, ⟨areaIndex (0,5,8),true,(96867/500000)⟩, ⟨areaIndex (0,7,9),true,(12347/100000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 21,[594, 592, 12],⟨areaIndex (2,4,5),true,(3353/8000)⟩⟩, .regular ⟨.polynomial 23,[593, 16, 8],⟨areaIndex (2,5,9),true,(488719/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(4647/8000)⟩⟩, .regular ⟨.polynomial 25,[23],⟨areaIndex (2,4,5),false,(163179/250000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (1,2,5),true,(20119/50000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (2,3,4),false,(4647/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[577, 591, 16, 621, 12, 602, 4],⟨areaIndex (2,8,9),true,(161381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[3, 19, 599, 601, 10, 2],⟨areaIndex (1,2,7),true,(1902/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[5, 585, 1, 601, 2, 604],⟨areaIndex (2,3,8),false,(189993/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(189993/500000)⟩, ⟨areaIndex (1,2,7),true,(1902/15625)⟩, ⟨areaIndex (2,8,9),true,(161381/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(4647/8000)⟩, ⟨areaIndex (1,2,5),true,(20119/50000)⟩, ⟨areaIndex (2,4,5),false,(163179/250000)⟩,
   ⟨areaIndex (2,4,9),false,(4647/8000)⟩, ⟨areaIndex (2,5,9),true,(488719/1000000)⟩, ⟨areaIndex (2,4,5),true,(3353/8000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(189867/500000)⟩,
   ⟨areaIndex (1,2,7),true,(1902/15625)⟩, ⟨areaIndex (1,2,8),true,(337533/1000000)⟩, ⟨areaIndex (1,2,9),true,(333547/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(33981/250000)⟩, ⟨areaIndex (1,3,9),true,(60557/500000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(63501/200000)⟩, ⟨areaIndex (2,3,4),false,(4647/8000)⟩, ⟨areaIndex (2,3,8),false,(189993/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(163179/250000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(86821/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppppStage0
