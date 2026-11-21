module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppppp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppppStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((130827/1000000),(28219/40000)), ((53499/500000),(201211/500000)), ((494431/1000000),(163559/200000)), ((303473/500000),(907/1000)), ((331813/1000000),(165249/250000)), ((620703/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((503763/1000000),(408769/500000)), ((130839/1000000),(257099/500000)), ((53499/500000),(33513/62500)), ((301361/1000000),(438507/500000)), ((210097/250000),(1)), ((79461/200000),(719747/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(50585903543/200000000000)⟩, ⟨areaIndex (2,5,9),false,(861434228957/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(311306408823/500000000000)⟩,
   ⟨areaIndex (2,4,5),false,(720469390303/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(51537198291/200000000000)⟩, ⟨areaIndex (2,3,5),false,(954017917/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(326531763/500000000)⟩, ⟨areaIndex (1,5,9),false,(485006744753/500000000000)⟩, ⟨areaIndex (1,4,9),false,(32147275057/40000000000)⟩,
   ⟨areaIndex (1,4,5),false,(165249/250000)⟩, ⟨areaIndex (1,3,5),false,(495024593/500000000)⟩, ⟨areaIndex (1,2,9),false,(511594008359/1000000000000)⟩,
   ⟨areaIndex (1,2,5),false,(710797/1000000)⟩, ⟨areaIndex (1,2,4),false,(710797/1000000)⟩, ⟨areaIndex (1,2,3),false,(644692879/1000000000)⟩,
   ⟨areaIndex (0,5,9),false,(869173/1000000)⟩, ⟨areaIndex (0,5,7),false,(355290978037/500000000000)⟩, ⟨areaIndex (0,4,9),false,(390376067693/500000000000)⟩,
   ⟨areaIndex (0,4,5),false,(143629969077/250000000000)⟩, ⟨areaIndex (0,3,9),false,(101939/200000)⟩, ⟨areaIndex (0,3,4),false,(711190526253/1000000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(142161066707/200000000000)⟩, ⟨areaIndex (0,2,4),false,(797281457227/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(6962249099/8000000000)⟩, ⟨areaIndex (0,1,9),false,(11112786981/15625000000)⟩, ⟨areaIndex (0,1,5),false,(174887168503/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(11696789853/20000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(5157968097/50000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(331813/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(307583440273/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(181525691/500000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(7594161329/20000000000)⟩, ⟨areaIndex (0,2,3),true,(366234993289/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(90885390381/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (50585903543/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (861434228957/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (311306408823/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (720469390303/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (51537198291/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954017917/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (326531763/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (485006744753/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (32147275057/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (165249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495024593/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (511594008359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (710797/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (710797/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (644692879/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (869173/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (355290978037/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (390376067693/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (143629969077/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (101939/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (711190526253/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (142161066707/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (797281457227/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (6962249099/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (11112786981/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (174887168503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (11696789853/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (5157968097/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (331813/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (307583440273/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (181525691/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (7594161329/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (366234993289/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (90885390381/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 4 2 3 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 5 7 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 1 3 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 1 3 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 1 4 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 4 1 2 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 4 8 1 2 5 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 9 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (5,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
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

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (4,5,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (5,7,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 5 0 3 8 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 8 1 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 4 8 2 3 5 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 5 7 0 1 4 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,1,4,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,5,8,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,4,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (3,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation54 : Relation := .six 2 7 0 1 3 4

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 4 8 0 1 2 3

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,2,3,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,2,4,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,2,3) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 0 8 2 3 5 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (0,2,4) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 7 9 0 1 2 4

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,2,7,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 5 1 3 4 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 4 8 0 1 2 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,3,5,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,4,8,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (2,3,5,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def terms69 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hbox hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   clause69_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[27, 60, 50],⟨areaIndex (0,1,8),false,(9971/25000)⟩⟩, .regular ⟨.polynomial 1,[47, 44, 38],⟨areaIndex (2,3,4),true,(289159/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 43, 41],⟨areaIndex (5,7,9),false,(135087/200000)⟩⟩, .regular ⟨.polynomial 3,[73, 45, 67, 58, 24],⟨areaIndex (1,2,4),true,(47509/250000)⟩⟩,
   .regular ⟨.polynomial 4,[74, 44, 67, 59, 25],⟨areaIndex (1,2,5),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 5,[70, 48, 69, 51, 11],⟨areaIndex (0,2,7),true,(53113/500000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 45, 49, 46, 8],⟨areaIndex (2,5,7),true,(76613/500000)⟩⟩, .regular ⟨.polynomial 7,[54, 43, 52, 45, 13],⟨areaIndex (3,5,9),true,(112073/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 58, 68, 62, 35],⟨areaIndex (3,4,8),true,(102097/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 42, 60, 52, 12],⟨areaIndex (1,4,7),true,(27401/250000)⟩⟩,
   .regular ⟨.polynomial 10,[77, 50, 68, 5, 17],⟨areaIndex (0,2,5),true,(104039/1000000)⟩⟩, .regular ⟨.polynomial 11,[55, 3, 51, 49, 16],⟨areaIndex (4,5,9),true,(13329/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(13329/125000)⟩, ⟨areaIndex (0,2,5),true,(104039/1000000)⟩, ⟨areaIndex (1,4,7),true,(27401/250000)⟩,
   ⟨areaIndex (3,4,8),true,(102097/1000000)⟩, ⟨areaIndex (3,5,9),true,(112073/1000000)⟩, ⟨areaIndex (2,5,7),true,(76613/500000)⟩,
   ⟨areaIndex (0,2,7),true,(53113/500000)⟩, ⟨areaIndex (1,2,5),true,(130387/1000000)⟩, ⟨areaIndex (1,2,4),true,(47509/250000)⟩,
   ⟨areaIndex (5,7,9),false,(135087/200000)⟩, ⟨areaIndex (2,3,4),true,(289159/1000000)⟩, ⟨areaIndex (0,1,8),false,(9971/25000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 40, 52, 42, 9],⟨areaIndex (2,5,8),true,(116653/1000000)⟩⟩, .regular ⟨.polynomial 13,[58, 1, 53, 49, 15],⟨areaIndex (3,5,9),true,(11959/100000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 10, 54, 68, 59, 65, 19],⟨areaIndex (1,4,9),true,(3939/12500)⟩⟩, .regular ⟨.polynomial 15,[45, 0, 43, 5, 44, 65, 24],⟨areaIndex (7,8,9),true,(99011/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 3, 7, 11, 66, 63, 19],⟨areaIndex (1,3,8),true,(83421/500000)⟩⟩, .regular ⟨.polynomial 17,[51, 12, 65, 64, 69, 10, 18],⟨areaIndex (1,3,7),true,(52771/500000)⟩⟩,
   .regular ⟨.polynomial 18,[68, 58, 49, 13, 3, 5, 21],⟨areaIndex (1,8,9),true,(31487/200000)⟩⟩, .regular ⟨.polynomial 19,[75, 55, 58, 73, 67, 17, 30],⟨areaIndex (3,4,7),true,(135467/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 51, 60, 70, 75, 52, 27],⟨areaIndex (2,4,8),true,(105787/1000000)⟩⟩, .regular ⟨.polynomial 21,[19, 50, 59, 60, 65, 55, 26],⟨areaIndex (4,7,9),true,(5039/40000)⟩⟩,
   .regular ⟨.polynomial 22,[83, 82, 13],⟨areaIndex (0,3,4),true,(288097/1000000)⟩⟩, .regular ⟨.polynomial 23,[79, 5, 69],⟨areaIndex (1,2,3),true,(145771/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(145771/500000)⟩, ⟨areaIndex (0,3,4),true,(288097/1000000)⟩, ⟨areaIndex (4,7,9),true,(5039/40000)⟩,
   ⟨areaIndex (2,4,8),true,(105787/1000000)⟩, ⟨areaIndex (3,4,7),true,(135467/1000000)⟩, ⟨areaIndex (1,8,9),true,(31487/200000)⟩,
   ⟨areaIndex (1,3,7),true,(52771/500000)⟩, ⟨areaIndex (1,3,8),true,(83421/500000)⟩, ⟨areaIndex (7,8,9),true,(99011/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(3939/12500)⟩, ⟨areaIndex (3,5,9),true,(11959/100000)⟩, ⟨areaIndex (2,5,8),true,(116653/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[70, 67, 4],⟨areaIndex (2,3,4),true,(321467/1000000)⟩⟩, .regular ⟨.polynomial 25,[18, 26, 64],⟨areaIndex (5,7,9),false,(615209/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[56, 54, 10],⟨areaIndex (5,7,9),true,(285011/1000000)⟩⟩, .regular ⟨.polynomial 27,[67],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [61, 2] ⟨areaIndex (4,5,9),true,(22243/200000)⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(145771/500000)⟩⟩,
   .regular ⟨.polynomial 30,[68],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (2,4,5),false,(678533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,5, false⟩,[59, 82, 92, 98, 58, 50],⟨areaIndex (0,5,8),false,(447423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[48, 61, 90, 92, 10, 71, 69],⟨areaIndex (3,4,8),true,(911/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[48, 80, 16, 90, 84, 13, 0],⟨areaIndex (4,7,8),true,(12263/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,5, true⟩,[46, 74, 83, 91, 102, 24, 93],⟨areaIndex (0,5,7),true,(64409/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(64409/500000)⟩, ⟨areaIndex (4,7,8),true,(12263/125000)⟩, ⟨areaIndex (3,4,8),true,(911/8000)⟩,
   ⟨areaIndex (0,5,8),false,(447423/1000000)⟩, ⟨areaIndex (2,4,5),false,(678533/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(145771/500000)⟩, ⟨areaIndex (4,5,9),true,(22243/200000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩,
   ⟨areaIndex (5,7,9),true,(285011/1000000)⟩, ⟨areaIndex (5,7,9),false,(615209/1000000)⟩, ⟨areaIndex (2,3,4),true,(321467/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[47, 75, 84, 92, 90, 11, 72],⟨areaIndex (3,4,7),true,(183623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[48, 76, 85, 93, 90, 84, 23],⟨areaIndex (3,5,7),true,(314097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[48, 73, 87, 21, 86, 72, 11],⟨areaIndex (7,8,9),true,(125357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[48, 71, 88, 89, 95, 82, 32],⟨areaIndex (2,7,8),true,(101473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[49, 72, 89, 90, 22, 3, 2],⟨areaIndex (3,7,8),true,(14587/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[48, 69, 22, 90, 95, 79, 77],⟨areaIndex (3,4,8),true,(118891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[48, 5, 85, 88, 112, 111, 110],⟨areaIndex (0,1,7),true,(4129/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[49, 6, 86, 89, 13, 96, 94],⟨areaIndex (1,5,7),true,(165199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[50, 7, 87, 90, 13, 82],⟨areaIndex (3,5,7),false,(635433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[51, 8, 88, 91, 46, 31, 16],⟨areaIndex (5,7,9),false,(29161/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[48, 24, 85, 89, 14, 18],⟨areaIndex (4,5,7),false,(104307/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 77, 6, 82, 100, 3],⟨areaIndex (1,5,8),true,(138389/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(138389/1000000)⟩, ⟨areaIndex (4,5,7),false,(104307/200000)⟩, ⟨areaIndex (5,7,9),false,(29161/50000)⟩,
   ⟨areaIndex (3,5,7),false,(635433/1000000)⟩, ⟨areaIndex (1,5,7),true,(165199/500000)⟩, ⟨areaIndex (0,1,7),true,(4129/31250)⟩,
   ⟨areaIndex (3,4,8),true,(118891/1000000)⟩, ⟨areaIndex (3,7,8),true,(14587/100000)⟩, ⟨areaIndex (2,7,8),true,(101473/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(125357/1000000)⟩, ⟨areaIndex (3,5,7),true,(314097/1000000)⟩, ⟨areaIndex (3,4,7),true,(183623/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[1, 78, 13, 80, 116, 115, 5],⟨areaIndex (0,1,8),true,(16643/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 79, 14, 81, 113, 38, 43],⟨areaIndex (0,2,8),true,(76793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 80, 15, 82, 86, 36, 84],⟨areaIndex (3,8,9),true,(98001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[5, 12, 79, 81, 44, 91],⟨areaIndex (2,5,8),true,(67549/500000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 82],⟨areaIndex (2,3,5),true,(701323/1000000)⟩⟩, .regular ⟨.polynomial 33,[13, 83],⟨areaIndex (2,5,9),true,(701323/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 114, 104],⟨areaIndex (0,1,4),true,(39893/125000)⟩⟩, .regular ⟨.polynomial 34,[116, 115, 13],⟨areaIndex (0,3,4),true,(304891/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[106, 8, 88],⟨areaIndex (1,4,5),true,(324389/1000000)⟩⟩, .regular ⟨.polynomial 1,[103, 100, 20],⟨areaIndex (2,3,4),true,(369623/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[37, 6, 90],⟨areaIndex (2,4,5),true,(66777/200000)⟩⟩, .regular ⟨.polynomial 37,[91, 24, 89],⟨areaIndex (4,5,7),true,(35513/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(35513/125000)⟩, ⟨areaIndex (2,4,5),true,(66777/200000)⟩, ⟨areaIndex (2,3,4),true,(369623/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(324389/1000000)⟩, ⟨areaIndex (0,3,4),true,(304891/1000000)⟩, ⟨areaIndex (0,1,4),true,(39893/125000)⟩,
   ⟨areaIndex (2,5,9),true,(701323/1000000)⟩, ⟨areaIndex (2,3,5),true,(701323/1000000)⟩, ⟨areaIndex (2,5,8),true,(67549/500000)⟩,
   ⟨areaIndex (3,8,9),true,(98001/1000000)⟩, ⟨areaIndex (0,2,8),true,(76793/500000)⟩, ⟨areaIndex (0,1,8),true,(16643/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[90, 88, 21],⟨areaIndex (5,7,9),true,(311357/1000000)⟩⟩, .regular ⟨.polynomial 39,[131, 5, 6, 126, 84],⟨areaIndex (0,1,3),true,(45541/250000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 101, 105, 8, 64],⟨areaIndex (2,5,7),true,(154629/1000000)⟩⟩, .regular ⟨.polynomial 40,[128, 99, 7, 108, 69],⟨areaIndex (0,3,9),true,(23893/250000)⟩⟩,
   .regular ⟨.polynomial 41,[117, 98, 46, 50, 19],⟨areaIndex (1,3,9),true,(109897/1000000)⟩⟩, .regular ⟨.polynomial 10,[132, 11, 123, 35, 72],⟨areaIndex (0,2,5),true,(75547/500000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 52, 12, 104, 35],⟨areaIndex (4,5,9),true,(57967/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 95, 15, 53, 68],⟨areaIndex (3,5,8),true,(94469/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 96, 14, 98, 22],⟨areaIndex (2,5,8),true,(136489/1000000)⟩⟩, .regular ⟨.polynomial 13,[114, 2, 15, 105, 71],⟨areaIndex (3,5,9),true,(61037/500000)⟩⟩,
   .regular ⟨.polynomial 43,[131, 16, 19, 4, 6, 1, 39],⟨areaIndex (0,8,9),true,(51309/500000)⟩⟩, .regular ⟨.polynomial 16,[125, 2, 29, 41, 121, 18, 39],⟨areaIndex (1,3,8),true,(44047/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(44047/200000)⟩, ⟨areaIndex (0,8,9),true,(51309/500000)⟩, ⟨areaIndex (3,5,9),true,(61037/500000)⟩,
   ⟨areaIndex (2,5,8),true,(136489/1000000)⟩, ⟨areaIndex (3,5,8),true,(94469/1000000)⟩, ⟨areaIndex (4,5,9),true,(57967/500000)⟩,
   ⟨areaIndex (0,2,5),true,(75547/500000)⟩, ⟨areaIndex (1,3,9),true,(109897/1000000)⟩, ⟨areaIndex (0,3,9),true,(23893/250000)⟩,
   ⟨areaIndex (2,5,7),true,(154629/1000000)⟩, ⟨areaIndex (0,1,3),true,(45541/250000)⟩, ⟨areaIndex (5,7,9),true,(311357/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[106, 42, 120, 19, 7, 9, 73],⟨areaIndex (1,3,7),true,(25383/200000)⟩⟩, .regular ⟨.polynomial 44,[49, 105, 20, 123, 43, 31, 83],⟨areaIndex (2,4,8),true,(64137/500000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 0, 20, 32, 119, 106, 43],⟨areaIndex (4,8,9),true,(11873/100000)⟩⟩, .regular ⟨.polynomial 46,[20, 105, 125, 39, 135, 31, 28],⟨areaIndex (0,1,8),true,(34699/250000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 15, 114, 115, 17, 110, 45],⟨areaIndex (4,7,9),true,(5333/31250)⟩⟩, .regular ⟨.polynomial 47,[1, 137, 127],⟨areaIndex (0,1,4),true,(81199/250000)⟩⟩,
   .regular ⟨.polynomial 48,[137, 7, 106],⟨areaIndex (0,5,9),true,(144309/500000)⟩⟩, .regular ⟨.polynomial 23,[135, 6, 125],⟨areaIndex (1,2,3),true,(62583/200000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 11, 112],⟨areaIndex (2,4,5),true,(357763/1000000)⟩⟩, .regular ⟨.polynomial 50,[124, 120, 4],⟨areaIndex (2,4,9),true,(22291/62500)⟩⟩,
   .regular ⟨.polynomial 51,[14, 41, 112],⟨areaIndex (3,5,7),true,(333339/1000000)⟩⟩, .regular ⟨.polynomial 52,[5],⟨areaIndex (1,3,4),false,(168801/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(168801/250000)⟩, ⟨areaIndex (3,5,7),true,(333339/1000000)⟩, ⟨areaIndex (2,4,9),true,(22291/62500)⟩,
   ⟨areaIndex (2,4,5),true,(357763/1000000)⟩, ⟨areaIndex (1,2,3),true,(62583/200000)⟩, ⟨areaIndex (0,5,9),true,(144309/500000)⟩,
   ⟨areaIndex (0,1,4),true,(81199/250000)⟩, ⟨areaIndex (4,7,9),true,(5333/31250)⟩, ⟨areaIndex (0,1,8),true,(34699/250000)⟩,
   ⟨areaIndex (4,8,9),true,(11873/100000)⟩, ⟨areaIndex (2,4,8),true,(64137/500000)⟩, ⟨areaIndex (1,3,7),true,(25383/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[30],⟨areaIndex (4,5,9),false,(298677/1000000)⟩⟩, .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [25, 39] ⟨areaIndex (4,5,9),true,(61067/500000)⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(62583/200000)⟩⟩, .regular ⟨.polynomial 31,[29],⟨areaIndex (2,4,5),false,(630377/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (2,3,4),false,(642237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[112, 15, 149, 39, 110, 91],⟨areaIndex (2,8,9),false,(9364/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[101, 129, 138, 146, 28, 155, 26],⟨areaIndex (0,3,7),true,(32103/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[102, 130, 139, 147, 145, 33, 127],⟨areaIndex (3,4,7),true,(192377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[103, 131, 140, 148, 142, 18, 17],⟨areaIndex (4,7,8),true,(104089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[103, 25, 45, 21, 141, 127, 32],⟨areaIndex (7,8,9),true,(141573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[103, 126, 46, 144, 14, 36, 41],⟨areaIndex (2,3,8),true,(75887/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[104, 127, 47, 145, 151, 138, 32],⟨areaIndex (2,7,8),true,(101671/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(101671/1000000)⟩, ⟨areaIndex (2,3,8),true,(75887/200000)⟩, ⟨areaIndex (7,8,9),true,(141573/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(104089/1000000)⟩, ⟨areaIndex (3,4,7),true,(192377/1000000)⟩, ⟨areaIndex (0,3,7),true,(32103/200000)⟩,
   ⟨areaIndex (2,8,9),false,(9364/15625)⟩, ⟨areaIndex (2,3,4),false,(642237/1000000)⟩, ⟨areaIndex (2,4,5),false,(630377/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(62583/200000)⟩, ⟨areaIndex (4,5,9),true,(61067/500000)⟩, ⟨areaIndex (4,5,9),false,(298677/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[105, 128, 48, 146, 151, 14, 42],⟨areaIndex (2,8,9),true,(354677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[106, 129, 49, 147, 24, 5, 14],⟨areaIndex (3,7,8),true,(169663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[107, 130, 50, 148, 33, 134, 28],⟨areaIndex (3,8,9),true,(99467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 7, 142, 145, 169, 37, 21],⟨areaIndex (0,1,7),true,(139477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[11, 8, 143, 146, 165, 164],⟨areaIndex (0,2,7),true,(108017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 9, 144, 147, 14, 154, 44],⟨areaIndex (1,5,7),true,(44793/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 10, 145, 148, 71, 140],⟨areaIndex (3,5,7),false,(126171/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[14, 11, 146, 149, 104, 33, 17],⟨areaIndex (5,7,9),false,(57659/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[106, 27, 143, 147, 23, 50],⟨areaIndex (2,5,7),true,(39549/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[107, 28, 144, 148, 17, 20],⟨areaIndex (4,5,7),false,(30417/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[107, 45, 145, 1, 48, 144, 142],⟨areaIndex (3,4,7),true,(96491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[108, 135, 10, 38, 49, 145, 143],⟨areaIndex (3,4,8),true,(7679/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(7679/62500)⟩, ⟨areaIndex (3,4,7),true,(96491/500000)⟩, ⟨areaIndex (4,5,7),false,(30417/62500)⟩,
   ⟨areaIndex (2,5,7),true,(39549/250000)⟩, ⟨areaIndex (5,7,9),false,(57659/100000)⟩, ⟨areaIndex (3,5,7),false,(126171/200000)⟩,
   ⟨areaIndex (1,5,7),true,(44793/125000)⟩, ⟨areaIndex (0,2,7),true,(108017/1000000)⟩, ⟨areaIndex (0,1,7),true,(139477/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(99467/1000000)⟩, ⟨areaIndex (3,7,8),true,(169663/1000000)⟩, ⟨areaIndex (2,8,9),true,(354677/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[109, 136, 11, 39, 55, 38],⟨areaIndex (3,5,8),true,(5941/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[19, 15, 148, 13, 43, 168, 30],⟨areaIndex (0,5,7),true,(13991/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 140, 12, 1, 163, 8],⟨areaIndex (1,5,8),true,(144681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 141, 18, 143, 33, 178, 11],⟨areaIndex (0,1,8),true,(2284/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 142, 19, 144, 176, 46, 11],⟨areaIndex (0,2,8),true,(42287/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[9, 19, 141, 143, 25, 156, 31],⟨areaIndex (2,4,8),false,(709/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[10, 20, 142, 144, 9, 60],⟨areaIndex (2,5,8),true,(69317/500000)⟩⟩, .support 53 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [37, 135] ⟨areaIndex (0,1,3),true,(49977/250000)⟩,
   .regular ⟨.polynomial 32,[20, 146],⟨areaIndex (2,3,5),true,(701521/1000000)⟩⟩, .regular ⟨.polynomial 33,[21, 147],⟨areaIndex (2,5,9),true,(701521/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 178, 168],⟨areaIndex (0,1,4),true,(20761/62500)⟩⟩, .regular ⟨.polynomial 34,[180, 179, 11],⟨areaIndex (0,3,4),true,(4826/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(4826/15625)⟩, ⟨areaIndex (0,1,4),true,(20761/62500)⟩, ⟨areaIndex (2,5,9),true,(701521/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(701521/1000000)⟩, ⟨areaIndex (0,1,3),true,(49977/250000)⟩, ⟨areaIndex (2,5,8),true,(69317/500000)⟩,
   ⟨areaIndex (2,4,8),false,(709/2000)⟩, ⟨areaIndex (0,2,8),true,(42287/250000)⟩, ⟨areaIndex (0,1,8),true,(2284/15625)⟩,
   ⟨areaIndex (1,5,8),true,(144681/1000000)⟩, ⟨areaIndex (0,5,7),true,(13991/100000)⟩, ⟨areaIndex (3,5,8),true,(5941/62500)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[170, 9, 152],⟨areaIndex (1,4,5),true,(330681/1000000)⟩⟩, .regular ⟨.polynomial 1,[167, 164, 14],⟨areaIndex (2,3,4),true,(189491/500000)⟩⟩,
   .regular ⟨.polynomial 36,[48, 7, 154],⟨areaIndex (2,4,5),true,(89977/250000)⟩⟩, .regular ⟨.polynomial 37,[155, 30, 153],⟨areaIndex (4,5,7),true,(290089/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[154, 152, 30],⟨areaIndex (5,7,9),true,(327573/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 164, 168, 7, 127],⟨areaIndex (2,5,7),true,(79273/500000)⟩⟩,
   .regular ⟨.polynomial 40,[191, 162, 6, 171, 37],⟨areaIndex (0,3,9),true,(48879/500000)⟩⟩, .regular ⟨.polynomial 41,[180, 161, 54, 57, 24],⟨areaIndex (1,3,9),true,(57623/500000)⟩⟩,
   .regular ⟨.polynomial 10,[195, 10, 49, 41, 135],⟨areaIndex (0,2,5),true,(160363/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 157, 14, 59, 130],⟨areaIndex (3,5,8),true,(95381/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 158, 12, 160, 26],⟨areaIndex (2,5,8),true,(69361/500000)⟩⟩, .regular ⟨.polynomial 13,[176, 45, 13, 167, 133],⟨areaIndex (3,5,9),true,(123029/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(123029/1000000)⟩, ⟨areaIndex (2,5,8),true,(69361/500000)⟩, ⟨areaIndex (3,5,8),true,(95381/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(160363/1000000)⟩, ⟨areaIndex (1,3,9),true,(57623/500000)⟩, ⟨areaIndex (0,3,9),true,(48879/500000)⟩,
   ⟨areaIndex (2,5,7),true,(79273/500000)⟩, ⟨areaIndex (5,7,9),true,(327573/1000000)⟩, ⟨areaIndex (4,5,7),true,(290089/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(89977/250000)⟩, ⟨areaIndex (2,3,4),true,(189491/500000)⟩, ⟨areaIndex (1,4,5),true,(330681/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[193, 14, 33, 3, 5, 1, 101],⟨areaIndex (0,8,9),true,(104469/1000000)⟩⟩, .regular ⟨.polynomial 16,[187, 2, 25, 46, 183, 16, 45],⟨areaIndex (1,3,8),true,(122189/500000)⟩⟩,
   .regular ⟨.polynomial 17,[168, 47, 182, 17, 6, 8, 135],⟨areaIndex (1,3,7),true,(16341/125000)⟩⟩, .regular ⟨.polynomial 54,[19, 178, 15, 191, 16, 181, 51],⟨areaIndex (0,2,7),true,(28957/250000)⟩⟩,
   .regular ⟨.polynomial 55,[206, 28, 56, 196, 201, 186, 22],⟨areaIndex (0,1,3),true,(210401/1000000)⟩⟩, .regular ⟨.polynomial 44,[57, 169, 20, 187, 50, 29, 147],⟨areaIndex (2,4,8),true,(134123/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 0, 20, 30, 183, 170, 107],⟨areaIndex (4,8,9),true,(61379/500000)⟩⟩, .regular ⟨.polynomial 46,[20, 169, 189, 29, 199, 37, 33],⟨areaIndex (0,1,8),true,(15869/100000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 15, 178, 179, 17, 174, 109],⟨areaIndex (4,7,9),true,(11457/62500)⟩⟩, .regular ⟨.polynomial 47,[1, 201, 191],⟨areaIndex (0,1,4),true,(34469/100000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 51, 188],⟨areaIndex (0,2,3),true,(369343/1000000)⟩⟩, .regular ⟨.polynomial 57,[30, 203, 5],⟨areaIndex (0,2,4),true,(396271/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(396271/1000000)⟩, ⟨areaIndex (0,2,3),true,(369343/1000000)⟩, ⟨areaIndex (0,1,4),true,(34469/100000)⟩,
   ⟨areaIndex (4,7,9),true,(11457/62500)⟩, ⟨areaIndex (0,1,8),true,(15869/100000)⟩, ⟨areaIndex (4,8,9),true,(61379/500000)⟩,
   ⟨areaIndex (2,4,8),true,(134123/1000000)⟩, ⟨areaIndex (0,1,3),true,(210401/1000000)⟩, ⟨areaIndex (0,2,7),true,(28957/250000)⟩,
   ⟨areaIndex (1,3,7),true,(16341/125000)⟩, ⟨areaIndex (1,3,8),true,(122189/500000)⟩, ⟨areaIndex (0,8,9),true,(104469/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 48,[203, 11, 172],⟨areaIndex (0,5,9),true,(290469/1000000)⟩⟩, .regular ⟨.polynomial 23,[201, 10, 191],⟨areaIndex (1,2,3),true,(39591/125000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 15, 178],⟨areaIndex (2,4,5),true,(73169/200000)⟩⟩, .regular ⟨.polynomial 50,[190, 186, 6],⟨areaIndex (2,4,9),true,(11541/31250)⟩⟩,
   .regular ⟨.polynomial 52,[6],⟨areaIndex (1,3,4),false,(65531/100000)⟩⟩, .regular ⟨.polynomial 27,[31],⟨areaIndex (4,5,9),false,(298479/1000000)⟩⟩,
   .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [26, 46] ⟨areaIndex (4,5,9),true,(126587/1000000)⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(39591/125000)⟩⟩,
   .regular ⟨.polynomial 31,[30],⟨areaIndex (2,4,5),false,(310509/500000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (2,3,4),false,(126831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[177, 16, 214, 41, 175, 156],⟨areaIndex (2,8,9),false,(597903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[166, 194, 203, 211, 18, 12, 28],⟨areaIndex (0,3,7),true,(41901/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(41901/250000)⟩, ⟨areaIndex (2,8,9),false,(597903/1000000)⟩, ⟨areaIndex (2,3,4),false,(126831/200000)⟩,
   ⟨areaIndex (2,4,5),false,(310509/500000)⟩, ⟨areaIndex (1,2,5),true,(39591/125000)⟩, ⟨areaIndex (4,5,9),true,(126587/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(298479/1000000)⟩, ⟨areaIndex (1,3,4),false,(65531/100000)⟩, ⟨areaIndex (2,4,9),true,(11541/31250)⟩,
   ⟨areaIndex (2,4,5),true,(73169/200000)⟩, ⟨areaIndex (1,2,3),true,(39591/125000)⟩, ⟨areaIndex (0,5,9),true,(290469/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[167, 195, 204, 212, 210, 34, 192],⟨areaIndex (3,4,7),true,(97039/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[168, 196, 205, 213, 23, 62, 58],⟨areaIndex (3,7,8),true,(176703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[169, 197, 206, 214, 208, 20, 19],⟨areaIndex (4,7,8),true,(21177/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[169, 29, 48, 25, 207, 193, 34],⟨areaIndex (7,8,9),true,(1509/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[169, 192, 49, 210, 216, 203, 34],⟨areaIndex (2,7,8),true,(51111/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[170, 193, 50, 211, 216, 13, 43],⟨areaIndex (2,8,9),true,(71643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 5, 205, 208, 10, 215, 41],⟨areaIndex (1,5,7),true,(18127/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 6, 206, 209, 132, 201],⟨areaIndex (3,5,7),false,(125467/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[10, 7, 207, 210, 165, 32, 13],⟨areaIndex (5,7,9),false,(286083/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[167, 24, 204, 208, 18, 47],⟨areaIndex (2,5,7),true,(159433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[168, 25, 205, 209, 13, 16],⟨areaIndex (4,5,7),false,(480079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[168, 42, 206, 1, 45, 205, 203],⟨areaIndex (3,4,7),true,(50437/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(50437/250000)⟩, ⟨areaIndex (4,5,7),false,(480079/1000000)⟩, ⟨areaIndex (2,5,7),true,(159433/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(286083/500000)⟩, ⟨areaIndex (3,5,7),false,(125467/200000)⟩, ⟨areaIndex (1,5,7),true,(18127/50000)⟩,
   ⟨areaIndex (2,8,9),true,(71643/200000)⟩, ⟨areaIndex (2,7,8),true,(51111/500000)⟩, ⟨areaIndex (7,8,9),true,(1509/10000)⟩,
   ⟨areaIndex (4,7,8),true,(21177/200000)⟩, ⟨areaIndex (3,7,8),true,(176703/1000000)⟩, ⟨areaIndex (3,4,7),true,(97039/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[169, 196, 6, 37, 46, 206, 204],⟨areaIndex (3,4,8),true,(61937/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[170, 197, 7, 38, 52, 37],⟨areaIndex (3,5,8),true,(95547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[15, 10, 209, 9, 41, 229, 25],⟨areaIndex (0,5,7),true,(71881/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 201, 13, 1, 224, 8],⟨areaIndex (1,5,8),true,(146413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 202, 13, 204, 28, 43, 36],⟨areaIndex (0,2,8),true,(179977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[8, 13, 201, 203, 20, 216, 25],⟨areaIndex (2,4,8),false,(343993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 14, 202, 204, 8, 56],⟨areaIndex (2,5,8),true,(139939/1000000)⟩⟩, .support 53 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [33, 195] ⟨areaIndex (0,1,3),true,(212153/1000000)⟩,
   .regular ⟨.polynomial 32,[15, 206],⟨areaIndex (2,3,5),true,(87759/125000)⟩⟩, .regular ⟨.polynomial 33,[16, 207],⟨areaIndex (2,5,9),true,(87759/125000)⟩⟩,
   .regular ⟨.polynomial 58,[42, 22, 224],⟨areaIndex (0,2,3),true,(23527/62500)⟩⟩, .regular ⟨.polynomial 34,[240, 239, 10],⟨areaIndex (0,3,4),true,(154937/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(154937/500000)⟩, ⟨areaIndex (0,2,3),true,(23527/62500)⟩, ⟨areaIndex (2,5,9),true,(87759/125000)⟩,
   ⟨areaIndex (2,3,5),true,(87759/125000)⟩, ⟨areaIndex (0,1,3),true,(212153/1000000)⟩, ⟨areaIndex (2,5,8),true,(139939/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(343993/1000000)⟩, ⟨areaIndex (0,2,8),true,(179977/1000000)⟩, ⟨areaIndex (1,5,8),true,(146413/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(71881/500000)⟩, ⟨areaIndex (3,5,8),true,(95547/1000000)⟩, ⟨areaIndex (3,4,8),true,(61937/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[230, 8, 212],⟨areaIndex (1,4,5),true,(332413/1000000)⟩⟩, .regular ⟨.polynomial 1,[227, 224, 13],⟨areaIndex (2,3,4),true,(96937/250000)⟩⟩,
   .regular ⟨.polynomial 36,[44, 7, 214],⟨areaIndex (2,4,5),true,(183531/500000)⟩⟩, .regular ⟨.polynomial 37,[215, 24, 213],⟨areaIndex (4,5,7),true,(58377/200000)⟩⟩,
   .regular ⟨.polynomial 38,[214, 212, 24],⟨areaIndex (5,7,9),true,(3369/10000)⟩⟩, .regular ⟨.polynomial 6,[2, 224, 228, 7, 187],⟨areaIndex (2,5,7),true,(159697/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 222, 6, 231, 32],⟨areaIndex (0,3,9),true,(12581/125000)⟩⟩, .regular ⟨.polynomial 41,[240, 221, 52, 55, 23],⟨areaIndex (1,3,9),true,(116833/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[255, 10, 43, 36, 195],⟨areaIndex (0,2,5),true,(81077/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 217, 14, 57, 190],⟨areaIndex (3,5,8),true,(95781/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 218, 12, 220, 25],⟨areaIndex (2,5,8),true,(17509/125000)⟩⟩, .regular ⟨.polynomial 13,[236, 40, 13, 227, 193],⟨areaIndex (3,5,9),true,(123777/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(123777/1000000)⟩, ⟨areaIndex (2,5,8),true,(17509/125000)⟩, ⟨areaIndex (3,5,8),true,(95781/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(81077/500000)⟩, ⟨areaIndex (1,3,9),true,(116833/1000000)⟩, ⟨areaIndex (0,3,9),true,(12581/125000)⟩,
   ⟨areaIndex (2,5,7),true,(159697/1000000)⟩, ⟨areaIndex (5,7,9),true,(3369/10000)⟩, ⟨areaIndex (4,5,7),true,(58377/200000)⟩,
   ⟨areaIndex (2,4,5),true,(183531/500000)⟩, ⟨areaIndex (2,3,4),true,(96937/250000)⟩, ⟨areaIndex (1,4,5),true,(332413/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 59,[0, 19, 14, 253, 237, 251, 161],⟨areaIndex (0,8,9),true,(26521/250000)⟩⟩, .regular ⟨.polynomial 16,[247, 2, 24, 41, 243, 16, 40],⟨areaIndex (1,3,8),true,(125101/500000)⟩⟩,
   .regular ⟨.polynomial 17,[228, 42, 242, 17, 6, 8, 195],⟨areaIndex (1,3,7),true,(2057/15625)⟩⟩, .regular ⟨.polynomial 54,[19, 238, 15, 251, 53, 241, 46],⟨areaIndex (0,2,7),true,(61501/500000)⟩⟩,
   .regular ⟨.polynomial 55,[266, 27, 50, 256, 17, 246, 22],⟨areaIndex (0,1,3),true,(27611/125000)⟩⟩, .regular ⟨.polynomial 44,[51, 229, 20, 247, 45, 28, 207],⟨areaIndex (2,4,8),true,(135329/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 0, 20, 29, 243, 230, 167],⟨areaIndex (4,8,9),true,(123889/1000000)⟩⟩, .regular ⟨.polynomial 46,[57, 229, 249, 28, 259, 36, 32],⟨areaIndex (0,1,8),true,(41213/250000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 15, 238, 239, 17, 234, 169],⟨areaIndex (4,7,9),true,(191199/1000000)⟩⟩, .regular ⟨.polynomial 47,[1, 261, 251],⟨areaIndex (0,1,4),true,(87713/250000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 46, 248],⟨areaIndex (0,2,3),true,(191803/500000)⟩⟩, .regular ⟨.polynomial 57,[30, 263, 5],⟨areaIndex (0,2,4),true,(204153/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(204153/500000)⟩, ⟨areaIndex (0,2,3),true,(191803/500000)⟩, ⟨areaIndex (0,1,4),true,(87713/250000)⟩,
   ⟨areaIndex (4,7,9),true,(191199/1000000)⟩, ⟨areaIndex (0,1,8),true,(41213/250000)⟩, ⟨areaIndex (4,8,9),true,(123889/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(135329/1000000)⟩, ⟨areaIndex (0,1,3),true,(27611/125000)⟩, ⟨areaIndex (0,2,7),true,(61501/500000)⟩,
   ⟨areaIndex (1,3,7),true,(2057/15625)⟩, ⟨areaIndex (1,3,8),true,(125101/500000)⟩, ⟨areaIndex (0,8,9),true,(26521/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 48,[263, 11, 232],⟨areaIndex (0,5,9),true,(73021/250000)⟩⟩, .regular ⟨.polynomial 23,[261, 10, 251],⟨areaIndex (1,2,3),true,(19853/62500)⟩⟩,
   .regular ⟨.polynomial 49,[8, 15, 238],⟨areaIndex (2,4,5),true,(368401/1000000)⟩⟩, .regular ⟨.polynomial 50,[250, 246, 6],⟨areaIndex (2,4,9),true,(377199/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 50, 238],⟨areaIndex (3,5,7),true,(91371/250000)⟩⟩, .regular ⟨.polynomial 52,[7],⟨areaIndex (1,3,4),false,(162287/250000)⟩⟩,
   .regular ⟨.polynomial 27,[32],⟨areaIndex (4,5,9),false,(37241/125000)⟩⟩, .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [27, 46] ⟨areaIndex (4,5,9),true,(128633/1000000)⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(19853/62500)⟩⟩, .regular ⟨.polynomial 31,[31],⟨areaIndex (2,4,5),false,(153063/250000)⟩⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (2,3,4),false,(631599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[238, 17, 275, 42, 236, 217],⟨areaIndex (2,8,9),false,(596933/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(596933/1000000)⟩, ⟨areaIndex (2,3,4),false,(631599/1000000)⟩, ⟨areaIndex (2,4,5),false,(153063/250000)⟩,
   ⟨areaIndex (1,2,5),true,(19853/62500)⟩, ⟨areaIndex (4,5,9),true,(128633/1000000)⟩, ⟨areaIndex (4,5,9),false,(37241/125000)⟩,
   ⟨areaIndex (1,3,4),false,(162287/250000)⟩, ⟨areaIndex (3,5,7),true,(91371/250000)⟩, ⟨areaIndex (2,4,9),true,(377199/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(368401/1000000)⟩, ⟨areaIndex (1,2,3),true,(19853/62500)⟩, ⟨areaIndex (0,5,9),true,(73021/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[227, 255, 264, 272, 19, 13, 29],⟨areaIndex (0,3,7),true,(173943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[228, 256, 265, 273, 267, 19, 18],⟨areaIndex (4,7,8),true,(106309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[228, 28, 46, 24, 266, 252, 33],⟨areaIndex (7,8,9),true,(154637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[228, 251, 47, 269, 275, 262, 33],⟨areaIndex (2,7,8),true,(6399/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[229, 252, 48, 270, 275, 12, 42],⟨areaIndex (2,8,9),true,(90069/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[230, 253, 49, 271, 26, 53, 12],⟨areaIndex (3,7,8),true,(7203/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 54, 265, 268, 9, 275, 41],⟨areaIndex (1,5,7),true,(36363/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 55, 266, 269, 192, 261],⟨areaIndex (3,5,7),false,(156551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 56, 267, 270, 225, 32, 12],⟨areaIndex (5,7,9),false,(71323/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[227, 24, 264, 268, 18, 47],⟨areaIndex (2,5,7),true,(159897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[228, 25, 265, 269, 12, 15],⟨areaIndex (4,5,7),false,(473849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[228, 42, 266, 1, 45, 265, 263],⟨areaIndex (3,4,7),true,(208273/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(208273/1000000)⟩, ⟨areaIndex (4,5,7),false,(473849/1000000)⟩, ⟨areaIndex (2,5,7),true,(159897/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(71323/125000)⟩, ⟨areaIndex (3,5,7),false,(156551/250000)⟩, ⟨areaIndex (1,5,7),true,(36363/100000)⟩,
   ⟨areaIndex (3,7,8),true,(7203/40000)⟩, ⟨areaIndex (2,8,9),true,(90069/250000)⟩, ⟨areaIndex (2,7,8),true,(6399/62500)⟩,
   ⟨areaIndex (7,8,9),true,(154637/1000000)⟩, ⟨areaIndex (4,7,8),true,(106309/1000000)⟩, ⟨areaIndex (0,3,7),true,(173943/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[229, 256, 7, 37, 46, 266, 264],⟨areaIndex (3,4,8),true,(6241/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[230, 257, 8, 38, 52, 37],⟨areaIndex (3,5,8),true,(95921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[14, 11, 269, 10, 41, 289, 25],⟨areaIndex (0,5,7),true,(7253/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 261, 9, 1, 284, 8],⟨areaIndex (1,5,8),true,(147061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 262, 14, 264, 28, 43, 36],⟨areaIndex (0,2,8),true,(187781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[8, 14, 261, 263, 19, 276, 25],⟨areaIndex (2,4,8),false,(336031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 15, 262, 264, 8, 56],⟨areaIndex (2,5,8),true,(140493/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 265],⟨areaIndex (2,3,5),true,(351117/500000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 266],⟨areaIndex (2,5,9),true,(351117/500000)⟩⟩, .regular ⟨.polynomial 58,[41, 20, 283],⟨areaIndex (0,2,3),true,(77989/200000)⟩⟩,
   .regular ⟨.polynomial 34,[299, 298, 9],⟨areaIndex (0,3,4),true,(15541/50000)⟩⟩, .regular ⟨.polynomial 35,[289, 7, 271],⟨areaIndex (1,4,5),true,(333061/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(333061/1000000)⟩, ⟨areaIndex (0,3,4),true,(15541/50000)⟩, ⟨areaIndex (0,2,3),true,(77989/200000)⟩,
   ⟨areaIndex (2,5,9),true,(351117/500000)⟩, ⟨areaIndex (2,3,5),true,(351117/500000)⟩, ⟨areaIndex (2,5,8),true,(140493/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(336031/1000000)⟩, ⟨areaIndex (0,2,8),true,(187781/1000000)⟩, ⟨areaIndex (1,5,8),true,(147061/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(7253/50000)⟩, ⟨areaIndex (3,5,8),true,(95921/1000000)⟩, ⟨areaIndex (3,4,8),true,(6241/50000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 1,[286, 283, 12],⟨areaIndex (2,3,4),true,(394273/1000000)⟩⟩, .regular ⟨.polynomial 36,[43, 6, 273],⟨areaIndex (2,4,5),true,(184411/500000)⟩⟩,
   .regular ⟨.polynomial 37,[274, 24, 272],⟨areaIndex (4,5,7),true,(292309/1000000)⟩⟩, .regular ⟨.polynomial 38,[273, 271, 24],⟨areaIndex (5,7,9),true,(340637/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 283, 287, 7, 246],⟨areaIndex (2,5,7),true,(9999/62500)⟩⟩, .regular ⟨.polynomial 40,[7, 281, 6, 290, 30],⟨areaIndex (0,3,9),true,(6449/62500)⟩⟩,
   .regular ⟨.polynomial 41,[299, 280, 51, 54, 22],⟨areaIndex (1,3,9),true,(58691/500000)⟩⟩, .regular ⟨.polynomial 10,[314, 10, 42, 34, 254],⟨areaIndex (0,2,5),true,(81487/500000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 276, 13, 56, 249],⟨areaIndex (3,5,8),true,(95999/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 277, 12, 279, 24],⟨areaIndex (2,5,8),true,(140533/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[295, 38, 13, 286, 252],⟨areaIndex (3,5,9),true,(124107/1000000)⟩⟩, .regular ⟨.polynomial 59,[0, 18, 14, 312, 296, 310, 220],⟨areaIndex (0,8,9),true,(53617/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(53617/500000)⟩, ⟨areaIndex (3,5,9),true,(124107/1000000)⟩, ⟨areaIndex (2,5,8),true,(140533/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(95999/1000000)⟩, ⟨areaIndex (0,2,5),true,(81487/500000)⟩, ⟨areaIndex (1,3,9),true,(58691/500000)⟩,
   ⟨areaIndex (0,3,9),true,(6449/62500)⟩, ⟨areaIndex (2,5,7),true,(9999/62500)⟩, ⟨areaIndex (5,7,9),true,(340637/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(292309/1000000)⟩, ⟨areaIndex (2,4,5),true,(184411/500000)⟩, ⟨areaIndex (2,3,4),true,(394273/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 16,[306, 2, 23, 39, 302, 16, 38],⟨areaIndex (1,3,8),true,(254759/1000000)⟩⟩, .regular ⟨.polynomial 17,[287, 40, 301, 17, 6, 8, 254],⟨areaIndex (1,3,7),true,(26381/200000)⟩⟩,
   .regular ⟨.polynomial 54,[57, 297, 15, 310, 52, 300, 44],⟨areaIndex (0,2,7),true,(126439/1000000)⟩⟩, .regular ⟨.polynomial 55,[325, 26, 49, 315, 17, 305, 21],⟨areaIndex (0,1,3),true,(115189/500000)⟩⟩,
   .regular ⟨.polynomial 44,[50, 288, 20, 306, 43, 27, 266],⟨areaIndex (2,4,8),true,(135849/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 0, 20, 28, 302, 289, 226],⟨areaIndex (4,8,9),true,(31191/250000)⟩⟩,
   .regular ⟨.polynomial 46,[56, 288, 308, 27, 318, 35, 31],⟨areaIndex (0,1,8),true,(84349/500000)⟩⟩, .regular ⟨.polynomial 21,[18, 15, 297, 298, 17, 293, 228],⟨areaIndex (4,7,9),true,(48857/250000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 320, 310],⟨areaIndex (0,1,4),true,(177349/500000)⟩⟩, .regular ⟨.polynomial 56,[6, 44, 307],⟨areaIndex (0,2,3),true,(196691/500000)⟩⟩,
   .regular ⟨.polynomial 57,[29, 322, 5],⟨areaIndex (0,2,4),true,(41663/100000)⟩⟩, .regular ⟨.polynomial 48,[322, 11, 291],⟨areaIndex (0,5,9),true,(146617/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(146617/500000)⟩, ⟨areaIndex (0,2,4),true,(41663/100000)⟩, ⟨areaIndex (0,2,3),true,(196691/500000)⟩,
   ⟨areaIndex (0,1,4),true,(177349/500000)⟩, ⟨areaIndex (4,7,9),true,(48857/250000)⟩, ⟨areaIndex (0,1,8),true,(84349/500000)⟩,
   ⟨areaIndex (4,8,9),true,(31191/250000)⟩, ⟨areaIndex (2,4,8),true,(135849/1000000)⟩, ⟨areaIndex (0,1,3),true,(115189/500000)⟩,
   ⟨areaIndex (0,2,7),true,(126439/1000000)⟩, ⟨areaIndex (1,3,7),true,(26381/200000)⟩, ⟨areaIndex (1,3,8),true,(254759/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 23,[320, 10, 310],⟨areaIndex (1,2,3),true,(63581/200000)⟩⟩, .regular ⟨.polynomial 49,[8, 15, 297],⟨areaIndex (2,4,5),true,(184691/500000)⟩⟩,
   .regular ⟨.polynomial 50,[309, 305, 6],⟨areaIndex (2,4,9),true,(95357/250000)⟩⟩, .regular ⟨.polynomial 51,[18, 45, 297],⟨areaIndex (3,5,7),true,(184537/500000)⟩⟩,
   .regular ⟨.polynomial 52,[7],⟨areaIndex (1,3,4),false,(322651/500000)⟩⟩, .regular ⟨.polynomial 27,[32],⟨areaIndex (4,5,9),false,(148883/500000)⟩⟩,
   .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [27, 45] ⟨areaIndex (4,5,9),true,(16159/125000)⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(63581/200000)⟩⟩,
   .regular ⟨.polynomial 31,[31],⟨areaIndex (2,4,5),false,(605727/1000000)⟩⟩, .regular ⟨.polynomial 31,[7],⟨areaIndex (2,3,4),false,(315309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[297, 17, 334, 41, 295, 276],⟨areaIndex (2,8,9),false,(298117/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[286, 314, 323, 331, 19, 13, 29],⟨areaIndex (0,3,7),true,(179059/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(179059/1000000)⟩, ⟨areaIndex (2,8,9),false,(298117/500000)⟩, ⟨areaIndex (2,3,4),false,(315309/500000)⟩,
   ⟨areaIndex (2,4,5),false,(605727/1000000)⟩, ⟨areaIndex (1,2,5),true,(63581/200000)⟩, ⟨areaIndex (4,5,9),true,(16159/125000)⟩,
   ⟨areaIndex (4,5,9),false,(148883/500000)⟩, ⟨areaIndex (1,3,4),false,(322651/500000)⟩, ⟨areaIndex (3,5,7),true,(184537/500000)⟩,
   ⟨areaIndex (2,4,9),true,(95357/250000)⟩, ⟨areaIndex (2,4,5),true,(184691/500000)⟩, ⟨areaIndex (1,2,3),true,(63581/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[287, 315, 324, 332, 326, 19, 18],⟨areaIndex (4,7,8),true,(106563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[287, 28, 45, 24, 325, 311, 33],⟨areaIndex (7,8,9),true,(156721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[287, 310, 46, 328, 334, 321, 33],⟨areaIndex (2,7,8),true,(12803/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[288, 311, 47, 329, 334, 12, 42],⟨areaIndex (2,8,9),true,(45167/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[289, 312, 48, 330, 26, 52, 12],⟨areaIndex (3,7,8),true,(22783/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 53, 324, 327, 9, 334, 41],⟨areaIndex (1,5,7),true,(181989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 54, 325, 328, 251, 320],⟨areaIndex (3,5,7),false,(625767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 55, 326, 329, 284, 32, 12],⟨areaIndex (5,7,9),false,(569989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[286, 24, 323, 327, 18, 47],⟨areaIndex (2,5,7),true,(160067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[287, 25, 324, 328, 12, 15],⟨areaIndex (4,5,7),false,(469249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[287, 42, 325, 1, 45, 324, 322],⟨areaIndex (3,4,7),true,(53033/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[288, 315, 7, 37, 46, 325, 323],⟨areaIndex (3,4,8),true,(5021/40000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(5021/40000)⟩, ⟨areaIndex (3,4,7),true,(53033/250000)⟩, ⟨areaIndex (4,5,7),false,(469249/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(160067/1000000)⟩, ⟨areaIndex (5,7,9),false,(569989/1000000)⟩, ⟨areaIndex (3,5,7),false,(625767/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(181989/500000)⟩, ⟨areaIndex (3,7,8),true,(22783/125000)⟩, ⟨areaIndex (2,8,9),true,(45167/125000)⟩,
   ⟨areaIndex (2,7,8),true,(12803/125000)⟩, ⟨areaIndex (7,8,9),true,(156721/1000000)⟩, ⟨areaIndex (4,7,8),true,(106563/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[289, 316, 8, 38, 52, 37],⟨areaIndex (3,5,8),true,(96059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[14, 11, 328, 10, 41, 348, 25],⟨areaIndex (0,5,7),true,(145789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 320, 9, 1, 343, 8],⟨areaIndex (1,5,8),true,(147297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 321, 14, 323, 28, 43, 36],⟨areaIndex (0,2,8),true,(24031/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[8, 14, 320, 322, 19, 335, 25],⟨areaIndex (2,4,8),false,(330657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 15, 321, 323, 8, 56],⟨areaIndex (2,5,8),true,(140693/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 324],⟨areaIndex (2,3,5),true,(351137/500000)⟩⟩, .regular ⟨.polynomial 33,[16, 325],⟨areaIndex (2,5,9),true,(351137/500000)⟩⟩,
   .regular ⟨.polynomial 58,[41, 20, 342],⟨areaIndex (0,2,3),true,(199249/500000)⟩⟩, .regular ⟨.polynomial 34,[358, 357, 9],⟨areaIndex (0,3,4),true,(12461/40000)⟩⟩,
   .regular ⟨.polynomial 35,[348, 7, 330],⟨areaIndex (1,4,5),true,(333297/1000000)⟩⟩, .regular ⟨.polynomial 1,[345, 342, 12],⟨areaIndex (2,3,4),true,(99533/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(99533/250000)⟩, ⟨areaIndex (1,4,5),true,(333297/1000000)⟩, ⟨areaIndex (0,3,4),true,(12461/40000)⟩,
   ⟨areaIndex (0,2,3),true,(199249/500000)⟩, ⟨areaIndex (2,5,9),true,(351137/500000)⟩, ⟨areaIndex (2,3,5),true,(351137/500000)⟩,
   ⟨areaIndex (2,5,8),true,(140693/1000000)⟩, ⟨areaIndex (2,4,8),false,(330657/1000000)⟩, ⟨areaIndex (0,2,8),true,(24031/125000)⟩,
   ⟨areaIndex (1,5,8),true,(147297/1000000)⟩, ⟨areaIndex (0,5,7),true,(145789/1000000)⟩, ⟨areaIndex (3,5,8),true,(96059/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 36,[43, 6, 332],⟨areaIndex (2,4,5),true,(184771/500000)⟩⟩, .regular ⟨.polynomial 37,[333, 24, 331],⟨areaIndex (4,5,7),true,(292563/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[332, 330, 24],⟨areaIndex (5,7,9),true,(342721/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 342, 346, 7, 305],⟨areaIndex (2,5,7),true,(160097/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 340, 6, 349, 30],⟨areaIndex (0,3,9),true,(10471/100000)⟩⟩, .regular ⟨.polynomial 41,[358, 339, 51, 54, 22],⟨areaIndex (1,3,9),true,(23517/200000)⟩⟩,
   .regular ⟨.polynomial 10,[373, 10, 42, 34, 313],⟨areaIndex (0,2,5),true,(20429/125000)⟩⟩, .regular ⟨.polynomial 42,[12, 335, 13, 56, 308],⟨areaIndex (3,5,8),true,(48043/500000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 336, 12, 338, 24],⟨areaIndex (2,5,8),true,(28141/200000)⟩⟩, .regular ⟨.polynomial 13,[354, 38, 13, 345, 311],⟨areaIndex (3,5,9),true,(7763/62500)⟩⟩,
   .regular ⟨.polynomial 59,[0, 18, 14, 371, 355, 369, 279],⟨areaIndex (0,8,9),true,(107871/1000000)⟩⟩, .regular ⟨.polynomial 16,[365, 2, 23, 39, 361, 16, 38],⟨areaIndex (1,3,8),true,(64509/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(64509/250000)⟩, ⟨areaIndex (0,8,9),true,(107871/1000000)⟩, ⟨areaIndex (3,5,9),true,(7763/62500)⟩,
   ⟨areaIndex (2,5,8),true,(28141/200000)⟩, ⟨areaIndex (3,5,8),true,(48043/500000)⟩, ⟨areaIndex (0,2,5),true,(20429/125000)⟩,
   ⟨areaIndex (1,3,9),true,(23517/200000)⟩, ⟨areaIndex (0,3,9),true,(10471/100000)⟩, ⟨areaIndex (2,5,7),true,(160097/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(342721/1000000)⟩, ⟨areaIndex (4,5,7),true,(292563/1000000)⟩, ⟨areaIndex (2,4,5),true,(184771/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 17,[346, 40, 360, 17, 6, 8, 313],⟨areaIndex (1,3,7),true,(131991/1000000)⟩⟩, .regular ⟨.polynomial 54,[57, 356, 15, 369, 52, 359, 44],⟨areaIndex (0,2,7),true,(2019/15625)⟩⟩,
   .regular ⟨.polynomial 55,[384, 26, 49, 374, 17, 364, 21],⟨areaIndex (0,1,3),true,(236799/1000000)⟩⟩, .regular ⟨.polynomial 44,[50, 347, 20, 365, 43, 27, 325],⟨areaIndex (2,4,8),true,(17017/125000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 0, 20, 28, 361, 348, 285],⟨areaIndex (4,8,9),true,(12537/100000)⟩⟩, .regular ⟨.polynomial 46,[56, 347, 367, 27, 377, 35, 31],⟨areaIndex (0,1,8),true,(171327/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 15, 356, 357, 17, 352, 287],⟨areaIndex (4,7,9),true,(98933/500000)⟩⟩, .regular ⟨.polynomial 47,[1, 379, 369],⟨areaIndex (0,1,4),true,(357327/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 44, 366],⟨areaIndex (0,2,3),true,(16051/40000)⟩⟩, .regular ⟨.polynomial 57,[29, 381, 5],⟨areaIndex (0,2,4),true,(52673/125000)⟩⟩,
   .regular ⟨.polynomial 48,[381, 11, 350],⟨areaIndex (0,5,9),true,(293871/1000000)⟩⟩, .regular ⟨.polynomial 23,[379, 10, 369],⟨areaIndex (1,2,3),true,(317991/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(317991/1000000)⟩, ⟨areaIndex (0,5,9),true,(293871/1000000)⟩, ⟨areaIndex (0,2,4),true,(52673/125000)⟩,
   ⟨areaIndex (0,2,3),true,(16051/40000)⟩, ⟨areaIndex (0,1,4),true,(357327/1000000)⟩, ⟨areaIndex (4,7,9),true,(98933/500000)⟩,
   ⟨areaIndex (0,1,8),true,(171327/1000000)⟩, ⟨areaIndex (4,8,9),true,(12537/100000)⟩, ⟨areaIndex (2,4,8),true,(17017/125000)⟩,
   ⟨areaIndex (0,1,3),true,(236799/1000000)⟩, ⟨areaIndex (0,2,7),true,(2019/15625)⟩, ⟨areaIndex (1,3,7),true,(131991/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 49,[8, 15, 356],⟨areaIndex (2,4,5),true,(369841/1000000)⟩⟩, .regular ⟨.polynomial 50,[368, 364, 6],⟨areaIndex (2,4,9),true,(191933/500000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 45, 356],⟨areaIndex (3,5,7),true,(7427/20000)⟩⟩, .regular ⟨.polynomial 52,[7],⟨areaIndex (1,3,4),false,(642673/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[32],⟨areaIndex (4,5,9),false,(148863/500000)⟩⟩, .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [27, 45] ⟨areaIndex (4,5,9),true,(64777/500000)⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(317991/1000000)⟩⟩, .regular ⟨.polynomial 31,[31],⟨areaIndex (2,4,5),false,(150467/250000)⟩⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (2,3,4),false,(630159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[356, 17, 393, 41, 354, 335],⟨areaIndex (2,8,9),false,(297917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[345, 373, 382, 390, 19, 13, 29],⟨areaIndex (0,3,7),true,(22829/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[346, 374, 383, 391, 385, 19, 18],⟨areaIndex (4,7,8),true,(4269/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(4269/40000)⟩, ⟨areaIndex (0,3,7),true,(22829/125000)⟩, ⟨areaIndex (2,8,9),false,(297917/500000)⟩,
   ⟨areaIndex (2,3,4),false,(630159/1000000)⟩, ⟨areaIndex (2,4,5),false,(150467/250000)⟩, ⟨areaIndex (1,2,5),true,(317991/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(64777/500000)⟩, ⟨areaIndex (4,5,9),false,(148863/500000)⟩, ⟨areaIndex (1,3,4),false,(642673/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(7427/20000)⟩, ⟨areaIndex (2,4,9),true,(191933/500000)⟩, ⟨areaIndex (2,4,5),true,(369841/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[346, 28, 45, 24, 384, 370, 33],⟨areaIndex (7,8,9),true,(39521/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[346, 369, 46, 387, 393, 380, 33],⟨areaIndex (2,7,8),true,(2561/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[347, 370, 47, 388, 393, 12, 42],⟨areaIndex (2,8,9),true,(361921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[348, 371, 48, 389, 26, 52, 12],⟨areaIndex (3,7,8),true,(91763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 53, 383, 386, 9, 393, 41],⟨areaIndex (1,5,7),true,(364107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 54, 384, 387, 310, 379],⟨areaIndex (3,5,7),false,(312781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 55, 385, 388, 343, 32, 12],⟨areaIndex (5,7,9),false,(14243/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[345, 24, 382, 386, 18, 47],⟨areaIndex (2,5,7),true,(80071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[346, 25, 383, 387, 12, 15],⟨areaIndex (4,5,7),false,(466537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[346, 42, 384, 1, 45, 383, 381],⟨areaIndex (3,4,7),true,(53599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[347, 374, 7, 37, 46, 384, 382],⟨areaIndex (3,4,8),true,(125941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[348, 375, 8, 38, 52, 37],⟨areaIndex (3,5,8),true,(19221/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(19221/200000)⟩, ⟨areaIndex (3,4,8),true,(125941/1000000)⟩, ⟨areaIndex (3,4,7),true,(53599/250000)⟩,
   ⟨areaIndex (4,5,7),false,(466537/1000000)⟩, ⟨areaIndex (2,5,7),true,(80071/500000)⟩, ⟨areaIndex (5,7,9),false,(14243/25000)⟩,
   ⟨areaIndex (3,5,7),false,(312781/500000)⟩, ⟨areaIndex (1,5,7),true,(364107/1000000)⟩, ⟨areaIndex (3,7,8),true,(91763/500000)⟩,
   ⟨areaIndex (2,8,9),true,(361921/1000000)⟩, ⟨areaIndex (2,7,8),true,(2561/25000)⟩, ⟨areaIndex (7,8,9),true,(39521/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[14, 11, 387, 10, 41, 407, 25],⟨areaIndex (0,5,7),true,(146221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 379, 9, 1, 402, 8],⟨areaIndex (1,5,8),true,(2303/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 380, 14, 382, 28, 43, 36],⟨areaIndex (0,2,8),true,(48821/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[8, 14, 379, 381, 19, 394, 25],⟨areaIndex (2,4,8),false,(32753/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 15, 380, 382, 8, 56],⟨areaIndex (2,5,8),true,(140779/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 383],⟨areaIndex (2,3,5),true,(70229/100000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 384],⟨areaIndex (2,5,9),true,(70229/100000)⟩⟩, .regular ⟨.polynomial 58,[41, 20, 401],⟨areaIndex (0,2,3),true,(25303/62500)⟩⟩,
   .regular ⟨.polynomial 34,[417, 416, 9],⟨areaIndex (0,3,4),true,(311941/1000000)⟩⟩, .regular ⟨.polynomial 35,[407, 7, 389],⟨areaIndex (1,4,5),true,(20837/62500)⟩⟩,
   .regular ⟨.polynomial 1,[404, 401, 12],⟨areaIndex (2,3,4),true,(100099/250000)⟩⟩, .regular ⟨.polynomial 36,[43, 6, 391],⟨areaIndex (2,4,5),true,(73983/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(73983/200000)⟩, ⟨areaIndex (2,3,4),true,(100099/250000)⟩, ⟨areaIndex (1,4,5),true,(20837/62500)⟩,
   ⟨areaIndex (0,3,4),true,(311941/1000000)⟩, ⟨areaIndex (0,2,3),true,(25303/62500)⟩, ⟨areaIndex (2,5,9),true,(70229/100000)⟩,
   ⟨areaIndex (2,3,5),true,(70229/100000)⟩, ⟨areaIndex (2,5,8),true,(140779/1000000)⟩, ⟨areaIndex (2,4,8),false,(32753/100000)⟩,
   ⟨areaIndex (0,2,8),true,(48821/250000)⟩, ⟨areaIndex (1,5,8),true,(2303/15625)⟩, ⟨areaIndex (0,5,7),true,(146221/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 37,[392, 24, 390],⟨areaIndex (4,5,7),true,(11709/40000)⟩⟩, .regular ⟨.polynomial 38,[391, 389, 24],⟨areaIndex (5,7,9),true,(86021/250000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 401, 405, 7, 364],⟨areaIndex (2,5,7),true,(32031/200000)⟩⟩, .regular ⟨.polynomial 40,[7, 399, 6, 408, 30],⟨areaIndex (0,3,9),true,(21157/200000)⟩⟩,
   .regular ⟨.polynomial 41,[417, 398, 51, 54, 22],⟨areaIndex (1,3,9),true,(117661/1000000)⟩⟩, .regular ⟨.polynomial 10,[432, 10, 42, 34, 372],⟨areaIndex (0,2,5),true,(163669/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 394, 13, 56, 367],⟨areaIndex (3,5,8),true,(96117/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 395, 12, 397, 24],⟨areaIndex (2,5,8),true,(140783/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[413, 38, 13, 404, 370],⟨areaIndex (3,5,9),true,(31063/250000)⟩⟩, .regular ⟨.polynomial 59,[0, 18, 14, 430, 414, 428, 338],⟨areaIndex (0,8,9),true,(54149/500000)⟩⟩,
   .regular ⟨.polynomial 16,[424, 2, 23, 39, 420, 16, 38],⟨areaIndex (1,3,8),true,(129989/500000)⟩⟩, .regular ⟨.polynomial 17,[405, 40, 419, 17, 6, 8, 372],⟨areaIndex (1,3,7),true,(16503/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(16503/125000)⟩, ⟨areaIndex (1,3,8),true,(129989/500000)⟩, ⟨areaIndex (0,8,9),true,(54149/500000)⟩,
   ⟨areaIndex (3,5,9),true,(31063/250000)⟩, ⟨areaIndex (2,5,8),true,(140783/1000000)⟩, ⟨areaIndex (3,5,8),true,(96117/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(163669/1000000)⟩, ⟨areaIndex (1,3,9),true,(117661/1000000)⟩, ⟨areaIndex (0,3,9),true,(21157/200000)⟩,
   ⟨areaIndex (2,5,7),true,(32031/200000)⟩, ⟨areaIndex (5,7,9),true,(86021/250000)⟩, ⟨areaIndex (4,5,7),true,(11709/40000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 54,[57, 415, 15, 428, 52, 418, 44],⟨areaIndex (0,2,7),true,(26223/200000)⟩⟩, .regular ⟨.polynomial 55,[443, 26, 49, 433, 17, 423, 21],⟨areaIndex (0,1,3),true,(48201/200000)⟩⟩,
   .regular ⟨.polynomial 44,[50, 406, 20, 424, 43, 27, 384],⟨areaIndex (2,4,8),true,(13629/100000)⟩⟩, .regular ⟨.polynomial 45,[6, 0, 20, 28, 420, 407, 344],⟨areaIndex (4,8,9),true,(62861/500000)⟩⟩,
   .regular ⟨.polynomial 46,[56, 406, 426, 27, 436, 35, 31],⟨areaIndex (0,1,8),true,(172959/1000000)⟩⟩, .regular ⟨.polynomial 21,[18, 15, 415, 416, 17, 411, 346],⟨areaIndex (4,7,9),true,(199361/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 438, 428],⟨areaIndex (0,1,4),true,(358959/1000000)⟩⟩, .regular ⟨.polynomial 56,[6, 44, 425],⟨areaIndex (0,2,3),true,(406747/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[29, 440, 5],⟨areaIndex (0,2,4),true,(212287/500000)⟩⟩, .regular ⟨.polynomial 48,[440, 11, 409],⟨areaIndex (0,5,9),true,(147149/500000)⟩⟩,
   .regular ⟨.polynomial 23,[438, 10, 428],⟨areaIndex (1,2,3),true,(39753/125000)⟩⟩, .regular ⟨.polynomial 49,[8, 15, 415],⟨areaIndex (2,4,5),true,(370073/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(370073/1000000)⟩, ⟨areaIndex (1,2,3),true,(39753/125000)⟩, ⟨areaIndex (0,5,9),true,(147149/500000)⟩,
   ⟨areaIndex (0,2,4),true,(212287/500000)⟩, ⟨areaIndex (0,2,3),true,(406747/1000000)⟩, ⟨areaIndex (0,1,4),true,(358959/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(199361/1000000)⟩, ⟨areaIndex (0,1,8),true,(172959/1000000)⟩, ⟨areaIndex (4,8,9),true,(62861/500000)⟩,
   ⟨areaIndex (2,4,8),true,(13629/100000)⟩, ⟨areaIndex (0,1,3),true,(48201/200000)⟩, ⟨areaIndex (0,2,7),true,(26223/200000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 50,[427, 423, 6],⟨areaIndex (2,4,9),true,(385361/1000000)⟩⟩, .regular ⟨.polynomial 51,[18, 45, 415],⟨areaIndex (3,5,7),true,(372643/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[7],⟨areaIndex (1,3,4),false,(641041/1000000)⟩⟩, .regular ⟨.polynomial 27,[32],⟨areaIndex (4,5,9),false,(29771/100000)⟩⟩,
   .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [27, 45] ⟨areaIndex (4,5,9),true,(129703/1000000)⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(39753/125000)⟩⟩,
   .regular ⟨.polynomial 31,[31],⟨areaIndex (2,4,5),false,(149901/250000)⟩⟩, .regular ⟨.polynomial 31,[7],⟨areaIndex (2,3,4),false,(629927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[415, 17, 452, 41, 413, 394],⟨areaIndex (2,8,9),false,(595563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[404, 432, 441, 449, 19, 13, 29],⟨areaIndex (0,3,7),true,(46269/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[405, 433, 442, 450, 444, 19, 18],⟨areaIndex (4,7,8),true,(106817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[405, 28, 45, 24, 443, 429, 33],⟨areaIndex (7,8,9),true,(39733/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(39733/250000)⟩, ⟨areaIndex (4,7,8),true,(106817/1000000)⟩, ⟨areaIndex (0,3,7),true,(46269/250000)⟩,
   ⟨areaIndex (2,8,9),false,(595563/1000000)⟩, ⟨areaIndex (2,3,4),false,(629927/1000000)⟩, ⟨areaIndex (2,4,5),false,(149901/250000)⟩,
   ⟨areaIndex (1,2,5),true,(39753/125000)⟩, ⟨areaIndex (4,5,9),true,(129703/1000000)⟩, ⟨areaIndex (4,5,9),false,(29771/100000)⟩,
   ⟨areaIndex (1,3,4),false,(641041/1000000)⟩, ⟨areaIndex (3,5,7),true,(372643/1000000)⟩, ⟨areaIndex (2,4,9),true,(385361/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[405, 428, 46, 446, 452, 439, 33],⟨areaIndex (2,7,8),true,(6403/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[406, 429, 47, 447, 452, 12, 42],⟨areaIndex (2,8,9),true,(11321/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[407, 430, 48, 448, 26, 52, 12],⟨areaIndex (3,7,8),true,(92123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 53, 442, 445, 9, 452, 41],⟨areaIndex (1,5,7),true,(364161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 54, 443, 446, 369, 438],⟨areaIndex (3,5,7),false,(312729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 55, 444, 447, 402, 32, 12],⟨areaIndex (5,7,9),false,(35599/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[404, 24, 441, 445, 18, 47],⟨areaIndex (2,5,7),true,(160179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[405, 25, 442, 446, 12, 15],⟨areaIndex (4,5,7),false,(464947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[405, 42, 443, 1, 45, 442, 440],⟨areaIndex (3,4,7),true,(215783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[406, 433, 7, 37, 46, 443, 441],⟨areaIndex (3,4,8),true,(63093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[407, 434, 8, 38, 52, 37],⟨areaIndex (3,5,8),true,(769/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[14, 11, 446, 10, 41, 466, 25],⟨areaIndex (0,5,7),true,(29297/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(29297/200000)⟩, ⟨areaIndex (3,5,8),true,(769/8000)⟩, ⟨areaIndex (3,4,8),true,(63093/500000)⟩,
   ⟨areaIndex (3,4,7),true,(215783/1000000)⟩, ⟨areaIndex (4,5,7),false,(464947/1000000)⟩, ⟨areaIndex (2,5,7),true,(160179/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(35599/62500)⟩, ⟨areaIndex (3,5,7),false,(312729/500000)⟩, ⟨areaIndex (1,5,7),true,(364161/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(92123/500000)⟩, ⟨areaIndex (2,8,9),true,(11321/31250)⟩, ⟨areaIndex (2,7,8),true,(6403/62500)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 438, 9, 1, 461, 8],⟨areaIndex (1,5,8),true,(36859/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 439, 14, 441, 28, 43, 36],⟨areaIndex (0,2,8),true,(49323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[8, 14, 438, 440, 19, 453, 25],⟨areaIndex (2,4,8),false,(5089/15625)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 15, 439, 441, 8, 56],⟨areaIndex (2,5,8),true,(140821/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 442],⟨areaIndex (2,3,5),true,(351149/500000)⟩⟩, .regular ⟨.polynomial 33,[16, 443],⟨areaIndex (2,5,9),true,(351149/500000)⟩⟩,
   .regular ⟨.polynomial 58,[41, 20, 460],⟨areaIndex (0,2,3),true,(409191/1000000)⟩⟩, .regular ⟨.polynomial 34,[476, 475, 9],⟨areaIndex (0,3,4),true,(156093/500000)⟩⟩,
   .regular ⟨.polynomial 35,[466, 7, 448],⟨areaIndex (1,4,5),true,(83359/250000)⟩⟩, .regular ⟨.polynomial 1,[463, 460, 12],⟨areaIndex (2,3,4),true,(401783/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[43, 6, 450],⟨areaIndex (2,4,5),true,(370111/1000000)⟩⟩, .regular ⟨.polynomial 37,[451, 24, 449],⟨areaIndex (4,5,7),true,(292817/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(292817/1000000)⟩, ⟨areaIndex (2,4,5),true,(370111/1000000)⟩, ⟨areaIndex (2,3,4),true,(401783/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(83359/250000)⟩, ⟨areaIndex (0,3,4),true,(156093/500000)⟩, ⟨areaIndex (0,2,3),true,(409191/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(351149/500000)⟩, ⟨areaIndex (2,3,5),true,(351149/500000)⟩, ⟨areaIndex (2,5,8),true,(140821/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(5089/15625)⟩, ⟨areaIndex (0,2,8),true,(49323/250000)⟩, ⟨areaIndex (1,5,8),true,(36859/250000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 38,[450, 448, 24],⟨areaIndex (5,7,9),true,(86233/250000)⟩⟩, .regular ⟨.polynomial 6,[2, 460, 464, 7, 423],⟨areaIndex (2,5,7),true,(80093/500000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 458, 6, 467, 30],⟨areaIndex (0,3,9),true,(106501/1000000)⟩⟩, .regular ⟨.polynomial 41,[476, 457, 51, 54, 22],⟨areaIndex (1,3,9),true,(117697/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[491, 10, 42, 34, 431],⟨areaIndex (0,2,5),true,(163819/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 453, 13, 56, 426],⟨areaIndex (3,5,8),true,(96131/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 454, 12, 456, 24],⟨areaIndex (2,5,8),true,(140823/1000000)⟩⟩, .regular ⟨.polynomial 13,[472, 38, 13, 463, 429],⟨areaIndex (3,5,9),true,(31069/250000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 18, 14, 489, 473, 487, 397],⟨areaIndex (0,8,9),true,(108579/1000000)⟩⟩, .regular ⟨.polynomial 16,[483, 2, 23, 39, 479, 16, 38],⟨areaIndex (1,3,8),true,(130561/500000)⟩⟩,
   .regular ⟨.polynomial 17,[464, 40, 478, 17, 6, 8, 431],⟨areaIndex (1,3,7),true,(132039/1000000)⟩⟩, .regular ⟨.polynomial 54,[57, 474, 15, 487, 52, 477, 44],⟨areaIndex (0,2,7),true,(132331/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(132331/1000000)⟩, ⟨areaIndex (1,3,7),true,(132039/1000000)⟩, ⟨areaIndex (1,3,8),true,(130561/500000)⟩,
   ⟨areaIndex (0,8,9),true,(108579/1000000)⟩, ⟨areaIndex (3,5,9),true,(31069/250000)⟩, ⟨areaIndex (2,5,8),true,(140823/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(96131/1000000)⟩, ⟨areaIndex (0,2,5),true,(163819/1000000)⟩, ⟨areaIndex (1,3,9),true,(117697/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(106501/1000000)⟩, ⟨areaIndex (2,5,7),true,(80093/500000)⟩, ⟨areaIndex (5,7,9),true,(86233/250000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 55,[502, 26, 49, 492, 17, 482, 21],⟨areaIndex (0,1,3),true,(121841/500000)⟩⟩, .regular ⟨.polynomial 44,[50, 465, 20, 483, 43, 27, 443],⟨areaIndex (2,4,8),true,(136377/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 0, 20, 28, 479, 466, 403],⟨areaIndex (4,8,9),true,(15741/125000)⟩⟩, .regular ⟨.polynomial 46,[56, 465, 485, 27, 495, 35, 31],⟨areaIndex (0,1,8),true,(8697/50000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 15, 474, 475, 17, 470, 405],⟨areaIndex (4,7,9),true,(200283/1000000)⟩⟩, .regular ⟨.polynomial 47,[1, 497, 487],⟨areaIndex (0,1,4),true,(17997/50000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 44, 484],⟨areaIndex (0,2,3),true,(410407/1000000)⟩⟩, .regular ⟨.polynomial 57,[29, 499, 5],⟨areaIndex (0,2,4),true,(426669/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[499, 11, 468],⟨areaIndex (0,5,9),true,(294579/1000000)⟩⟩, .regular ⟨.polynomial 23,[497, 10, 487],⟨areaIndex (1,2,3),true,(318039/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 15, 474],⟨areaIndex (2,4,5),true,(1851/5000)⟩⟩, .regular ⟨.polynomial 50,[486, 482, 6],⟨areaIndex (2,4,9),true,(386283/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(386283/1000000)⟩, ⟨areaIndex (2,4,5),true,(1851/5000)⟩, ⟨areaIndex (1,2,3),true,(318039/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(294579/1000000)⟩, ⟨areaIndex (0,2,4),true,(426669/1000000)⟩, ⟨areaIndex (0,2,3),true,(410407/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(17997/50000)⟩, ⟨areaIndex (4,7,9),true,(200283/1000000)⟩, ⟨areaIndex (0,1,8),true,(8697/50000)⟩,
   ⟨areaIndex (4,8,9),true,(15741/125000)⟩, ⟨areaIndex (2,4,8),true,(136377/1000000)⟩, ⟨areaIndex (0,1,3),true,(121841/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 51,[18, 45, 474],⟨areaIndex (3,5,7),true,(373377/1000000)⟩⟩, .regular ⟨.polynomial 52,[7],⟨areaIndex (1,3,4),false,(32003/50000)⟩⟩,
   .regular ⟨.polynomial 27,[32],⟨areaIndex (4,5,9),false,(148851/500000)⟩⟩, .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [27, 45] ⟨areaIndex (4,5,9),true,(64891/500000)⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(318039/1000000)⟩⟩, .regular ⟨.polynomial 31,[31],⟨areaIndex (2,4,5),false,(598217/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (2,3,4),false,(3149/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[474, 17, 511, 41, 472, 453],⟨areaIndex (2,8,9),false,(595383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[463, 491, 500, 508, 19, 13, 29],⟨areaIndex (0,3,7),true,(186683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[464, 492, 501, 509, 503, 19, 18],⟨areaIndex (4,7,8),true,(106871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[464, 28, 45, 24, 502, 488, 33],⟨areaIndex (7,8,9),true,(79723/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[464, 487, 46, 505, 511, 498, 33],⟨areaIndex (2,7,8),true,(25613/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(25613/250000)⟩, ⟨areaIndex (7,8,9),true,(79723/500000)⟩, ⟨areaIndex (4,7,8),true,(106871/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(186683/1000000)⟩, ⟨areaIndex (2,8,9),false,(595383/1000000)⟩, ⟨areaIndex (2,3,4),false,(3149/5000)⟩,
   ⟨areaIndex (2,4,5),false,(598217/1000000)⟩, ⟨areaIndex (1,2,5),true,(318039/1000000)⟩, ⟨areaIndex (4,5,9),true,(64891/500000)⟩,
   ⟨areaIndex (4,5,9),false,(148851/500000)⟩, ⟨areaIndex (1,3,4),false,(32003/50000)⟩, ⟨areaIndex (3,5,7),true,(373377/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[465, 488, 47, 506, 511, 12, 42],⟨areaIndex (2,8,9),true,(181243/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[466, 489, 48, 507, 26, 52, 12],⟨areaIndex (3,7,8),true,(184673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 53, 501, 504, 9, 511, 41],⟨areaIndex (1,5,7),true,(91047/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 54, 502, 505, 428, 497],⟨areaIndex (3,5,7),false,(312701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 55, 503, 506, 461, 32, 12],⟨areaIndex (5,7,9),false,(56951/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[463, 24, 500, 504, 18, 47],⟨areaIndex (2,5,7),true,(160199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[464, 25, 501, 505, 12, 15],⟨areaIndex (4,5,7),false,(463973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[464, 42, 502, 1, 45, 501, 499],⟨areaIndex (3,4,7),true,(216641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[465, 492, 7, 37, 46, 502, 500],⟨areaIndex (3,4,8),true,(1974/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[466, 493, 8, 38, 52, 37],⟨areaIndex (3,5,8),true,(19227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[14, 11, 505, 10, 41, 525, 25],⟨areaIndex (0,5,7),true,(36663/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 497, 9, 1, 520, 8],⟨areaIndex (1,5,8),true,(147459/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(147459/1000000)⟩, ⟨areaIndex (0,5,7),true,(36663/250000)⟩, ⟨areaIndex (3,5,8),true,(19227/200000)⟩,
   ⟨areaIndex (3,4,8),true,(1974/15625)⟩, ⟨areaIndex (3,4,7),true,(216641/1000000)⟩, ⟨areaIndex (4,5,7),false,(463973/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(160199/1000000)⟩, ⟨areaIndex (5,7,9),false,(56951/100000)⟩, ⟨areaIndex (3,5,7),false,(312701/500000)⟩,
   ⟨areaIndex (1,5,7),true,(91047/250000)⟩, ⟨areaIndex (3,7,8),true,(184673/1000000)⟩, ⟨areaIndex (2,8,9),true,(181243/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 498, 14, 500, 28, 43, 36],⟨areaIndex (0,2,8),true,(198581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[8, 14, 497, 499, 19, 512, 25],⟨areaIndex (2,4,8),false,(10143/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 15, 498, 500, 8, 56],⟨areaIndex (2,5,8),true,(35211/250000)⟩⟩, .regular ⟨.polynomial 32,[15, 501],⟨areaIndex (2,3,5),true,(351151/500000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 502],⟨areaIndex (2,5,9),true,(351151/500000)⟩⟩, .regular ⟨.polynomial 58,[41, 20, 519],⟨areaIndex (0,2,3),true,(206007/500000)⟩⟩,
   .regular ⟨.polynomial 60,[5, 534, 40],⟨areaIndex (0,2,4),true,(213979/500000)⟩⟩, .regular ⟨.polynomial 34,[536, 535, 10],⟨areaIndex (0,3,4),true,(19521/62500)⟩⟩,
   .regular ⟨.polynomial 35,[526, 8, 508],⟨areaIndex (1,4,5),true,(333459/1000000)⟩⟩, .regular ⟨.polynomial 1,[523, 520, 13],⟨areaIndex (2,3,4),true,(402641/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[44, 7, 510],⟨areaIndex (2,4,5),true,(370221/1000000)⟩⟩, .regular ⟨.polynomial 37,[511, 25, 509],⟨areaIndex (4,5,7),true,(292871/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(292871/1000000)⟩, ⟨areaIndex (2,4,5),true,(370221/1000000)⟩, ⟨areaIndex (2,3,4),true,(402641/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(333459/1000000)⟩, ⟨areaIndex (0,3,4),true,(19521/62500)⟩, ⟨areaIndex (0,2,4),true,(213979/500000)⟩,
   ⟨areaIndex (0,2,3),true,(206007/500000)⟩, ⟨areaIndex (2,5,9),true,(351151/500000)⟩, ⟨areaIndex (2,3,5),true,(351151/500000)⟩,
   ⟨areaIndex (2,5,8),true,(35211/250000)⟩, ⟨areaIndex (2,4,8),false,(10143/31250)⟩, ⟨areaIndex (0,2,8),true,(198581/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 38,[510, 508, 25],⟨areaIndex (5,7,9),true,(172723/500000)⟩⟩, .regular ⟨.polynomial 6,[2, 520, 524, 8, 483],⟨areaIndex (2,5,7),true,(160203/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 518, 6, 527, 31],⟨areaIndex (0,3,9),true,(106961/1000000)⟩⟩, .regular ⟨.polynomial 41,[536, 517, 52, 55, 23],⟨areaIndex (1,3,9),true,(23543/200000)⟩⟩,
   .regular ⟨.polynomial 10,[551, 11, 43, 35, 491],⟨areaIndex (0,2,5),true,(40979/250000)⟩⟩, .regular ⟨.polynomial 42,[13, 513, 14, 57, 486],⟨areaIndex (3,5,8),true,(96139/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 514, 13, 516, 25],⟨areaIndex (2,5,8),true,(28169/200000)⟩⟩, .regular ⟨.polynomial 13,[532, 39, 14, 523, 489],⟨areaIndex (3,5,9),true,(1942/15625)⟩⟩,
   .regular ⟨.polynomial 59,[0, 19, 15, 549, 533, 547, 457],⟨areaIndex (0,8,9),true,(54379/500000)⟩⟩, .regular ⟨.polynomial 16,[543, 2, 24, 40, 539, 17, 39],⟨areaIndex (1,3,8),true,(4091/15625)⟩⟩,
   .regular ⟨.polynomial 17,[524, 41, 538, 18, 6, 8, 491],⟨areaIndex (1,3,7),true,(132047/1000000)⟩⟩, .regular ⟨.polynomial 54,[58, 534, 15, 547, 53, 537, 45],⟨areaIndex (0,2,7),true,(133087/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(133087/1000000)⟩, ⟨areaIndex (1,3,7),true,(132047/1000000)⟩, ⟨areaIndex (1,3,8),true,(4091/15625)⟩,
   ⟨areaIndex (0,8,9),true,(54379/500000)⟩, ⟨areaIndex (3,5,9),true,(1942/15625)⟩, ⟨areaIndex (2,5,8),true,(28169/200000)⟩,
   ⟨areaIndex (3,5,8),true,(96139/1000000)⟩, ⟨areaIndex (0,2,5),true,(40979/250000)⟩, ⟨areaIndex (1,3,9),true,(23543/200000)⟩,
   ⟨areaIndex (0,3,9),true,(106961/1000000)⟩, ⟨areaIndex (2,5,7),true,(160203/1000000)⟩, ⟨areaIndex (5,7,9),true,(172723/500000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 55,[562, 27, 50, 552, 18, 542, 22],⟨areaIndex (0,1,3),true,(245379/1000000)⟩⟩, .regular ⟨.polynomial 44,[51, 525, 21, 543, 44, 28, 503],⟨areaIndex (2,4,8),true,(136429/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 0, 21, 29, 539, 526, 463],⟨areaIndex (4,8,9),true,(63027/500000)⟩⟩, .regular ⟨.polynomial 46,[57, 525, 545, 28, 555, 36, 32],⟨areaIndex (0,1,8),true,(174541/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[566, 59, 21, 544, 58, 535, 509],⟨areaIndex (0,7,9),true,(32323/250000)⟩⟩, .regular ⟨.polynomial 21,[19, 16, 535, 536, 18, 531, 466],⟨areaIndex (4,7,9),true,(200849/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 558, 548],⟨areaIndex (0,1,4),true,(360541/1000000)⟩⟩, .regular ⟨.polynomial 56,[7, 46, 545],⟨areaIndex (0,2,3),true,(41277/100000)⟩⟩,
   .regular ⟨.polynomial 57,[31, 560, 6],⟨areaIndex (0,2,4),true,(42801/100000)⟩⟩, .regular ⟨.polynomial 62,[9, 4, 540],⟨areaIndex (0,2,9),true,(355379/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[561, 13, 530],⟨areaIndex (0,5,9),true,(147379/500000)⟩⟩, .regular ⟨.polynomial 23,[559, 12, 549],⟨areaIndex (1,2,3),true,(318047/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(318047/1000000)⟩, ⟨areaIndex (0,5,9),true,(147379/500000)⟩, ⟨areaIndex (0,2,9),true,(355379/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(42801/100000)⟩, ⟨areaIndex (0,2,3),true,(41277/100000)⟩, ⟨areaIndex (0,1,4),true,(360541/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(200849/1000000)⟩, ⟨areaIndex (0,7,9),true,(32323/250000)⟩, ⟨areaIndex (0,1,8),true,(174541/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(63027/500000)⟩, ⟨areaIndex (2,4,8),true,(136429/1000000)⟩, ⟨areaIndex (0,1,3),true,(245379/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 49,[10, 17, 536],⟨areaIndex (2,4,5),true,(185137/500000)⟩⟩, .regular ⟨.polynomial 50,[548, 544, 7],⟨areaIndex (2,4,9),true,(386849/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 48, 536],⟨areaIndex (3,5,7),true,(93453/250000)⟩⟩, .regular ⟨.polynomial 52,[8],⟨areaIndex (1,3,4),false,(639459/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[35],⟨areaIndex (4,5,9),false,(148849/500000)⟩⟩, .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [29, 48] ⟨areaIndex (4,5,9),true,(32457/250000)⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(318047/1000000)⟩⟩, .regular ⟨.polynomial 31,[33],⟨areaIndex (2,4,5),false,(597359/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (2,3,4),false,(314863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[536, 19, 573, 44, 534, 515],⟨areaIndex (2,8,9),false,(595267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[525, 553, 562, 570, 21, 14, 31],⟨areaIndex (0,3,7),true,(93857/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[526, 554, 563, 571, 565, 21, 20],⟨areaIndex (4,7,8),true,(106903/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(106903/1000000)⟩, ⟨areaIndex (0,3,7),true,(93857/500000)⟩, ⟨areaIndex (2,8,9),false,(595267/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(314863/500000)⟩, ⟨areaIndex (2,4,5),false,(597359/1000000)⟩, ⟨areaIndex (1,2,5),true,(318047/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(32457/250000)⟩, ⟨areaIndex (4,5,9),false,(148849/500000)⟩, ⟨areaIndex (1,3,4),false,(639459/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(93453/250000)⟩, ⟨areaIndex (2,4,9),true,(386849/1000000)⟩, ⟨areaIndex (2,4,5),true,(185137/500000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[526, 30, 48, 26, 564, 550, 35],⟨areaIndex (7,8,9),true,(1997/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[526, 549, 49, 567, 573, 560, 35],⟨areaIndex (2,7,8),true,(20491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[527, 550, 50, 568, 573, 12, 45],⟨areaIndex (2,8,9),true,(45327/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[528, 551, 51, 569, 28, 55, 12],⟨areaIndex (3,7,8),true,(92467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 56, 563, 566, 9, 573, 43],⟨areaIndex (1,5,7),true,(182101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 57, 564, 567, 490, 559],⟨areaIndex (3,5,7),false,(78171/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 58, 565, 568, 523, 34, 12],⟨areaIndex (5,7,9),false,(569467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[525, 25, 562, 566, 18, 50],⟨areaIndex (2,5,7),true,(160211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[526, 26, 563, 567, 12, 15],⟨areaIndex (4,5,7),false,(463371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[526, 44, 564, 1, 47, 563, 561],⟨areaIndex (3,4,7),true,(217169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[527, 554, 7, 39, 48, 564, 562],⟨areaIndex (3,4,8),true,(31607/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[528, 555, 8, 40, 55, 39],⟨areaIndex (3,5,8),true,(96141/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(96141/1000000)⟩, ⟨areaIndex (3,4,8),true,(31607/250000)⟩, ⟨areaIndex (3,4,7),true,(217169/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(463371/1000000)⟩, ⟨areaIndex (2,5,7),true,(160211/1000000)⟩, ⟨areaIndex (5,7,9),false,(569467/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(78171/125000)⟩, ⟨areaIndex (1,5,7),true,(182101/500000)⟩, ⟨areaIndex (3,7,8),true,(92467/500000)⟩,
   ⟨areaIndex (2,8,9),true,(45327/125000)⟩, ⟨areaIndex (2,7,8),true,(20491/200000)⟩, ⟨areaIndex (7,8,9),true,(1997/12500)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[14, 11, 567, 10, 43, 587, 25],⟨areaIndex (0,5,7),true,(73379/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 559, 9, 1, 582, 8],⟨areaIndex (1,5,8),true,(147473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 560, 14, 562, 29, 45, 38],⟨areaIndex (0,2,8),true,(199391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[8, 14, 559, 561, 19, 574, 25],⟨areaIndex (2,4,8),false,(64777/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 15, 560, 562, 8, 59],⟨areaIndex (2,5,8),true,(140857/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 563],⟨areaIndex (2,3,5),true,(140461/200000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 564],⟨areaIndex (2,5,9),true,(140461/200000)⟩⟩, .regular ⟨.polynomial 58,[43, 20, 581],⟨areaIndex (0,2,3),true,(413801/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[5, 596, 42],⟨areaIndex (0,2,4),true,(21441/50000)⟩⟩, .regular ⟨.polynomial 34,[598, 597, 10],⟨areaIndex (0,3,4),true,(78107/250000)⟩⟩,
   .regular ⟨.polynomial 35,[588, 8, 570],⟨areaIndex (1,4,5),true,(333473/1000000)⟩⟩, .regular ⟨.polynomial 1,[585, 582, 13],⟨areaIndex (2,3,4),true,(403169/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(403169/1000000)⟩, ⟨areaIndex (1,4,5),true,(333473/1000000)⟩, ⟨areaIndex (0,3,4),true,(78107/250000)⟩,
   ⟨areaIndex (0,2,4),true,(21441/50000)⟩, ⟨areaIndex (0,2,3),true,(413801/1000000)⟩, ⟨areaIndex (2,5,9),true,(140461/200000)⟩,
   ⟨areaIndex (2,3,5),true,(140461/200000)⟩, ⟨areaIndex (2,5,8),true,(140857/1000000)⟩, ⟨areaIndex (2,4,8),false,(64777/200000)⟩,
   ⟨areaIndex (0,2,8),true,(199391/1000000)⟩, ⟨areaIndex (1,5,8),true,(147473/1000000)⟩, ⟨areaIndex (0,5,7),true,(73379/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 36,[46, 7, 572],⟨areaIndex (2,4,5),true,(185143/500000)⟩⟩, .regular ⟨.polynomial 37,[573, 25, 571],⟨areaIndex (4,5,7),true,(292903/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[572, 570, 25],⟨areaIndex (5,7,9),true,(2161/6250)⟩⟩, .regular ⟨.polynomial 6,[2, 582, 586, 8, 545],⟨areaIndex (2,5,7),true,(160213/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 580, 6, 589, 31],⟨areaIndex (0,3,9),true,(107251/1000000)⟩⟩, .regular ⟨.polynomial 41,[598, 579, 54, 57, 23],⟨areaIndex (1,3,9),true,(58863/500000)⟩⟩,
   .regular ⟨.polynomial 10,[613, 11, 43, 35, 553],⟨areaIndex (0,2,5),true,(81989/500000)⟩⟩, .regular ⟨.polynomial 63,[36, 59, 600, 12, 516],⟨areaIndex (1,5,9),true,(129979/250000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 576, 15, 60, 549],⟨areaIndex (3,5,8),true,(96143/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 577, 14, 579, 26],⟨areaIndex (2,5,8),true,(70429/500000)⟩⟩,
   .regular ⟨.polynomial 13,[595, 40, 15, 586, 552],⟨areaIndex (3,5,9),true,(15537/125000)⟩⟩, .regular ⟨.polynomial 59,[0, 20, 16, 612, 596, 610, 520],⟨areaIndex (0,8,9),true,(108871/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(108871/1000000)⟩, ⟨areaIndex (3,5,9),true,(15537/125000)⟩, ⟨areaIndex (2,5,8),true,(70429/500000)⟩,
   ⟨areaIndex (3,5,8),true,(96143/1000000)⟩, ⟨areaIndex (1,5,9),true,(129979/250000)⟩, ⟨areaIndex (0,2,5),true,(81989/500000)⟩,
   ⟨areaIndex (1,3,9),true,(58863/500000)⟩, ⟨areaIndex (0,3,9),true,(107251/1000000)⟩, ⟨areaIndex (2,5,7),true,(160213/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(2161/6250)⟩, ⟨areaIndex (4,5,7),true,(292903/1000000)⟩, ⟨areaIndex (2,4,5),true,(185143/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 16,[606, 2, 25, 41, 602, 18, 40],⟨areaIndex (1,3,8),true,(262259/1000000)⟩⟩, .regular ⟨.polynomial 64,[607, 18, 589, 42, 7, 12, 522],⟨areaIndex (1,4,9),true,(361789/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[588, 43, 602, 20, 8, 10, 555],⟨areaIndex (1,3,7),true,(132051/1000000)⟩⟩, .regular ⟨.polynomial 54,[62, 598, 17, 611, 56, 601, 47],⟨areaIndex (0,2,7),true,(3339/25000)⟩⟩,
   .regular ⟨.polynomial 55,[626, 29, 52, 616, 20, 606, 24],⟨areaIndex (0,1,3),true,(61611/250000)⟩⟩, .regular ⟨.polynomial 65,[627, 62, 612, 617, 55, 607, 25],⟨areaIndex (0,1,9),true,(218349/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[54, 590, 24, 608, 47, 31, 568],⟨areaIndex (2,4,8),true,(6823/50000)⟩⟩, .regular ⟨.polynomial 45,[8, 0, 24, 32, 604, 591, 528],⟨areaIndex (4,8,9),true,(126131/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[61, 590, 610, 31, 620, 39, 35],⟨areaIndex (0,1,8),true,(2733/15625)⟩⟩, .regular ⟨.polynomial 61,[631, 63, 24, 609, 62, 600, 574],⟨areaIndex (0,7,9),true,(64779/500000)⟩⟩,
   .regular ⟨.polynomial 21,[22, 19, 600, 601, 21, 596, 531],⟨areaIndex (4,7,9),true,(50299/250000)⟩⟩, .regular ⟨.polynomial 47,[2, 623, 613],⟨areaIndex (0,1,4),true,(22557/62500)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(22557/62500)⟩, ⟨areaIndex (4,7,9),true,(50299/250000)⟩, ⟨areaIndex (0,7,9),true,(64779/500000)⟩,
   ⟨areaIndex (0,1,8),true,(2733/15625)⟩, ⟨areaIndex (4,8,9),true,(126131/1000000)⟩, ⟨areaIndex (2,4,8),true,(6823/50000)⟩,
   ⟨areaIndex (0,1,9),true,(218349/1000000)⟩, ⟨areaIndex (0,1,3),true,(61611/250000)⟩, ⟨areaIndex (0,2,7),true,(3339/25000)⟩,
   ⟨areaIndex (1,3,7),true,(132051/1000000)⟩, ⟨areaIndex (1,4,9),true,(361789/1000000)⟩, ⟨areaIndex (1,3,8),true,(262259/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 56,[8, 49, 610],⟨areaIndex (0,2,3),true,(207137/500000)⟩⟩, .regular ⟨.polynomial 62,[9, 3, 604],⟨areaIndex (0,2,9),true,(178059/500000)⟩⟩,
   .regular ⟨.polynomial 66,[627, 625, 17],⟨areaIndex (0,3,5),true,(282143/1000000)⟩⟩, .regular ⟨.polynomial 67,[627, 15, 7],⟨areaIndex (0,4,9),true,(164001/500000)⟩⟩,
   .regular ⟨.polynomial 48,[627, 16, 596],⟨areaIndex (0,5,9),true,(294871/1000000)⟩⟩, .regular ⟨.polynomial 23,[625, 14, 615],⟨areaIndex (1,2,3),true,(318051/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[539, 574, 35],⟨areaIndex (3,5,9),false,(462381/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 21, 603],⟨areaIndex (2,4,5),true,(185159/500000)⟩⟩,
   .regular ⟨.polynomial 50,[615, 611, 9],⟨areaIndex (2,4,9),true,(96799/250000)⟩⟩, .regular ⟨.polynomial 51,[24, 53, 603],⟨areaIndex (3,5,7),true,(374077/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[36],⟨areaIndex (0,1,3),false,(171893/250000)⟩⟩, .regular ⟨.polynomial 52,[11],⟨areaIndex (1,3,4),false,(39943/62500)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(39943/62500)⟩, ⟨areaIndex (0,1,3),false,(171893/250000)⟩, ⟨areaIndex (3,5,7),true,(374077/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(96799/250000)⟩, ⟨areaIndex (2,4,5),true,(185159/500000)⟩, ⟨areaIndex (3,5,9),false,(462381/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(318051/1000000)⟩, ⟨areaIndex (0,5,9),true,(294871/1000000)⟩, ⟨areaIndex (0,4,9),true,(164001/500000)⟩,
   ⟨areaIndex (0,3,5),true,(282143/1000000)⟩, ⟨areaIndex (0,2,9),true,(178059/500000)⟩, ⟨areaIndex (0,2,3),true,(207137/500000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 27,[41],⟨areaIndex (4,5,9),false,(59539/200000)⟩⟩, .support 28 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [35, 54] ⟨areaIndex (4,5,9),true,(64927/500000)⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (1,2,5),true,(318051/1000000)⟩⟩, .regular ⟨.polynomial 30,[45],⟨areaIndex (3,4,5),false,(59539/200000)⟩⟩,
   .regular ⟨.polynomial 31,[40],⟨areaIndex (2,4,5),false,(596831/1000000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,3,4),false,(314841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[609, 632, 642, 21, 24, 599],⟨areaIndex (0,8,9),false,(124431/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[606, 24, 643, 52, 8, 13, 7],⟨areaIndex (1,3,8),false,(111629/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[607, 25, 644, 53, 605, 586],⟨areaIndex (2,8,9),false,(119039/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[596, 624, 633, 641, 28, 20, 40],⟨areaIndex (0,3,7),true,(94183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[597, 625, 634, 642, 636, 27, 26],⟨areaIndex (4,7,8),true,(106923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[597, 38, 57, 34, 635, 621, 44],⟨areaIndex (7,8,9),true,(79977/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(79977/500000)⟩, ⟨areaIndex (4,7,8),true,(106923/1000000)⟩, ⟨areaIndex (0,3,7),true,(94183/500000)⟩,
   ⟨areaIndex (2,8,9),false,(119039/200000)⟩, ⟨areaIndex (1,3,8),false,(111629/200000)⟩, ⟨areaIndex (0,8,9),false,(124431/250000)⟩,
   ⟨areaIndex (2,3,4),false,(314841/500000)⟩, ⟨areaIndex (2,4,5),false,(596831/1000000)⟩, ⟨areaIndex (3,4,5),false,(59539/200000)⟩,
   ⟨areaIndex (1,2,5),true,(318051/1000000)⟩, ⟨areaIndex (4,5,9),true,(64927/500000)⟩, ⟨areaIndex (4,5,9),false,(59539/200000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[597, 620, 58, 638, 644, 631, 44],⟨areaIndex (2,7,8),true,(12807/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[598, 621, 59, 639, 644, 16, 54],⟨areaIndex (2,8,9),true,(45337/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[599, 622, 60, 640, 44, 626, 39],⟨areaIndex (3,8,9),true,(50441/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 65, 634, 637, 661, 34, 27],⟨areaIndex (0,1,7),true,(155231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 66, 635, 638, 616, 54],⟨areaIndex (0,3,7),false,(141767/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, false⟩,[11, 67, 636, 639, 614, 48, 25],⟨areaIndex (0,7,9),false,(212359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,3, false⟩,[12, 68, 637, 640, 608, 648],⟨areaIndex (1,3,7),false,(400639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[13, 69, 638, 641, 16, 648, 56],⟨areaIndex (1,5,7),true,(36421/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[14, 70, 639, 642, 14],⟨areaIndex (3,4,7),false,(221841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[15, 71, 640, 643, 566, 635],⟨areaIndex (3,5,7),false,(625349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[16, 72, 641, 644, 599, 47, 20],⟨areaIndex (5,7,9),false,(284721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[601, 36, 638, 642, 27, 64],⟨areaIndex (2,5,7),true,(80109/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(80109/500000)⟩, ⟨areaIndex (5,7,9),false,(284721/500000)⟩, ⟨areaIndex (3,5,7),false,(625349/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(221841/500000)⟩, ⟨areaIndex (1,5,7),true,(36421/100000)⟩, ⟨areaIndex (1,3,7),false,(400639/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(212359/500000)⟩, ⟨areaIndex (0,3,7),false,(141767/250000)⟩, ⟨areaIndex (0,1,7),true,(155231/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(50441/500000)⟩, ⟨areaIndex (2,8,9),true,(45337/125000)⟩, ⟨areaIndex (2,7,8),true,(12807/125000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[602, 37, 639, 643, 19, 23],⟨areaIndex (4,5,7),false,(463/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, true⟩,[602, 58, 640, 1, 623, 622],⟨areaIndex (0,2,7),false,(422379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[603, 59, 641, 2, 62, 640, 638],⟨areaIndex (3,4,7),true,(108747/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[604, 631, 13, 53, 63, 641, 639],⟨areaIndex (3,4,8),true,(25297/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[19, 16, 643, 15, 57, 663, 35],⟨areaIndex (0,5,7),true,(18353/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 635, 18, 637, 25, 8],⟨areaIndex (3,4,8),false,(320849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[5, 636, 19, 638, 5],⟨areaIndex (4,5,8),false,(263077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,9, false⟩,[8, 19, 635, 637, 36, 607],⟨areaIndex (3,8,9),false,(352659/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(352659/1000000)⟩, ⟨areaIndex (4,5,8),false,(263077/1000000)⟩, ⟨areaIndex (3,4,8),false,(320849/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(18353/125000)⟩, ⟨areaIndex (3,4,8),true,(25297/200000)⟩, ⟨areaIndex (3,4,7),true,(108747/500000)⟩,
   ⟨areaIndex (0,2,7),false,(422379/1000000)⟩, ⟨areaIndex (4,5,7),false,(463/1000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(171893/250000)⟩, ⟨areaIndex (0,1,4),true,(22557/62500)⟩,
   ⟨areaIndex (0,1,4),false,(11696789853/20000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(155231/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(2733/15625)⟩, ⟨areaIndex (0,1,8),false,(9971/25000)⟩, ⟨areaIndex (0,1,9),true,(218349/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(11112786981/15625000000)⟩, ⟨areaIndex (0,2,3),true,(207137/500000)⟩, ⟨areaIndex (0,2,3),false,(6962249099/8000000000)⟩,
   ⟨areaIndex (0,2,5),true,(81989/500000)⟩, ⟨areaIndex (0,2,7),true,(3339/25000)⟩, ⟨areaIndex (0,2,7),false,(422379/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(178059/500000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(78107/250000)⟩,
   ⟨areaIndex (0,3,4),false,(711190526253/1000000000000)⟩, ⟨areaIndex (0,3,5),true,(282143/1000000)⟩, ⟨areaIndex (0,3,7),true,(94183/500000)⟩,
   ⟨areaIndex (0,3,7),false,(141767/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(107251/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(101939/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(18353/125000)⟩,
   ⟨areaIndex (0,5,7),false,(355290978037/500000000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(447423/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(64779/500000)⟩, ⟨areaIndex (0,7,9),false,(212359/500000)⟩, ⟨areaIndex (0,8,9),true,(108871/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(124431/250000)⟩, ⟨areaIndex (1,2,3),true,(318051/1000000)⟩, ⟨areaIndex (1,2,3),false,(644692879/1000000000)⟩,
   ⟨areaIndex (1,2,5),true,(318051/1000000)⟩, ⟨areaIndex (1,2,5),false,(710797/1000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),false,(511594008359/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(181525691/500000000)⟩, ⟨areaIndex (1,3,4),false,(39943/62500)⟩,
   ⟨areaIndex (1,3,5),true,(307583440273/500000000000)⟩, ⟨areaIndex (1,3,5),false,(495024593/500000000)⟩, ⟨areaIndex (1,3,7),true,(132051/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(400639/1000000)⟩, ⟨areaIndex (1,3,8),true,(262259/1000000)⟩, ⟨areaIndex (1,3,8),false,(111629/200000)⟩,
   ⟨areaIndex (1,3,9),true,(58863/500000)⟩, ⟨areaIndex (1,4,5),true,(333473/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(361789/1000000)⟩, ⟨areaIndex (1,4,9),false,(32147275057/40000000000)⟩, ⟨areaIndex (1,5,7),true,(36421/100000)⟩,
   ⟨areaIndex (1,5,9),true,(129979/250000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(403169/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(314841/500000)⟩, ⟨areaIndex (2,3,5),true,(140461/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(185159/500000)⟩,
   ⟨areaIndex (2,4,5),false,(596831/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(140461/200000)⟩,
   ⟨areaIndex (2,5,9),false,(861434228957/1000000000000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(59539/200000)⟩, ⟨areaIndex (3,4,7),true,(108747/500000)⟩, ⟨areaIndex (3,4,7),false,(221841/500000)⟩,
   ⟨areaIndex (3,4,8),true,(25297/200000)⟩, ⟨areaIndex (3,4,8),false,(320849/1000000)⟩, ⟨areaIndex (3,5,7),true,(374077/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(625349/1000000)⟩, ⟨areaIndex (3,5,9),true,(15537/125000)⟩, ⟨areaIndex (3,5,9),false,(462381/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(50441/500000)⟩, ⟨areaIndex (3,8,9),false,(352659/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(292903/1000000)⟩, ⟨areaIndex (4,5,7),false,(463/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),false,(263077/1000000)⟩, ⟨areaIndex (4,5,9),true,(64927/500000)⟩, ⟨areaIndex (4,7,9),true,(50299/250000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(2161/6250)⟩, ⟨areaIndex (5,7,9),false,(284721/500000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppppStage2
