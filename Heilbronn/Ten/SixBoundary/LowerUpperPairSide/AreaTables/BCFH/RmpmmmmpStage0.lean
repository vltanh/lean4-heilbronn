module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((122793/1000000),(178449/250000)), ((53009/500000),(64979/200000)), ((292037/500000),(863257/1000000)), ((15157/25000),(802843/1000000)), ((292037/500000),(863257/1000000)), ((606259/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((89653/250000),(2327/3125)), ((61407/500000),(29343/62500)), ((280493/1000000),(744771/1000000)), ((699123/1000000),(907/1000)), ((190847/250000),(1)), ((61399/500000),(578489/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(811092092477/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(9843/25000)⟩, ⟨areaIndex (2,4,5),false,(863257/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(52204854957/62500000000)⟩, ⟨areaIndex (1,4,5),false,(863257/1000000)⟩, ⟨areaIndex (1,3,9),false,(60794798919/100000000000)⟩,
   ⟨areaIndex (1,2,4),false,(757239/1000000)⟩, ⟨areaIndex (1,2,3),false,(607944030477/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(87720407963/100000000000)⟩,
   ⟨areaIndex (0,3,9),false,(136009/200000)⟩, ⟨areaIndex (0,2,4),false,(863257/1000000)⟩, ⟨areaIndex (0,2,3),false,(790666446079/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(88646955269/125000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(19185994857/200000000000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(161768971327/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(303135632777/500000000000)⟩, ⟨areaIndex (2,3,4),true,(136743/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(305736783897/1000000000000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(49480469063/125000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303130613189/500000000000)⟩, ⟨areaIndex (1,3,4),true,(121442418417/500000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(95543930889/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (811092092477/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,5) true (9843/25000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.2.1
        have hb := (hbox 3).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (863257/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (52204854957/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (863257/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (60794798919/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (757239/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (607944030477/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (87720407963/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (136009/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (863257/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (790666446079/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (88646955269/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (19185994857/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (161768971327/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (303135632777/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (136743/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (305736783897/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (49480469063/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303130613189/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (121442418417/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (95543930889/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (3,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 2 4 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 2 5 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 7 0 3 4 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 1 3 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 8 0 4 7 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 5 0 1 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 5 0 2 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 5 0 4 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 3 7 0 1 2 4

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 9 0 3 5 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 0 2 4 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,1,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,2,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,2,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,4,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,4,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,5,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def terms37 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,2,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,4,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 4 1 2 5 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 5 1 3 4 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 0 1 2 4

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,2,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,7,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,3,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 4 1 2 5 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 1 8 2 3 4 5

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 3 7 0 1 4 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,2,4,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (0,2,4) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (2,4,5,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (1,4,9) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,1,4,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (3,4,5,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,1,2,4)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,3,9) 7

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 2 7 0 3 8 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def terms76 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   clause76_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[54, 48, 36],⟨areaIndex (0,1,4),true,(281543/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 49, 28],⟨areaIndex (0,2,8),false,(677257/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 50, 15],⟨areaIndex (0,8,9),false,(138241/200000)⟩⟩, .regular ⟨.polynomial 3,[5, 30, 18],⟨areaIndex (2,5,8),false,(677257/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 23, 21],⟨areaIndex (4,5,8),false,(5193/25000)⟩⟩, .regular ⟨.polynomial 5,[62, 55, 61, 58, 17],⟨areaIndex (0,2,5),true,(20641/200000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 51, 58, 55, 14],⟨areaIndex (0,2,7),true,(25789/250000)⟩⟩, .regular ⟨.polynomial 7,[47, 40, 46, 41, 12],⟨areaIndex (1,5,7),true,(139511/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 34, 61, 50, 14],⟨areaIndex (0,2,9),true,(19331/200000)⟩⟩, .regular ⟨.polynomial 9,[40, 33, 39, 34, 5],⟨areaIndex (2,3,7),true,(52733/500000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 27, 50, 29, 11],⟨areaIndex (1,3,8),true,(8023/40000)⟩⟩, .regular ⟨.polynomial 11,[64, 47, 59, 55, 23],⟨areaIndex (2,4,8),true,(127597/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(127597/1000000)⟩, ⟨areaIndex (1,3,8),true,(8023/40000)⟩, ⟨areaIndex (2,3,7),true,(52733/500000)⟩,
   ⟨areaIndex (0,2,9),true,(19331/200000)⟩, ⟨areaIndex (1,5,7),true,(139511/1000000)⟩, ⟨areaIndex (0,2,7),true,(25789/250000)⟩,
   ⟨areaIndex (0,2,5),true,(20641/200000)⟩, ⟨areaIndex (4,5,8),false,(5193/25000)⟩, ⟨areaIndex (2,5,8),false,(677257/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(138241/200000)⟩, ⟨areaIndex (0,2,8),false,(677257/1000000)⟩, ⟨areaIndex (0,1,4),true,(281543/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 47, 59, 48, 24],⟨areaIndex (4,8,9),true,(127597/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 34, 63, 44, 15],⟨areaIndex (0,3,5),true,(98669/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 29, 51, 31, 15],⟨areaIndex (1,5,8),true,(47341/200000)⟩⟩, .regular ⟨.polynomial 15,[46, 30, 43, 32, 16],⟨areaIndex (2,5,8),true,(61427/200000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 34, 63, 45, 25],⟨areaIndex (2,4,9),true,(54063/500000)⟩⟩, .regular ⟨.polynomial 17,[31, 8, 41, 64, 5, 62, 14],⟨areaIndex (2,4,7),true,(30887/250000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 7, 42, 58, 2, 57, 25],⟨areaIndex (5,7,8),true,(170409/1000000)⟩⟩, .regular ⟨.polynomial 19,[70, 52, 37, 74, 66, 58, 28],⟨areaIndex (1,4,7),true,(145781/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[60, 2, 12, 52, 59, 48, 26],⟨areaIndex (3,5,7),true,(209341/1000000)⟩⟩, .regular ⟨.polynomial 21,[70, 43, 66, 9, 68, 45, 19],⟨areaIndex (4,7,9),true,(37783/250000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 39, 58, 8, 70, 62, 23],⟨areaIndex (0,1,8),true,(233013/1000000)⟩⟩, .regular ⟨.polynomial 23,[76, 40, 11, 9, 71, 54, 24],⟨areaIndex (0,2,8),true,(339111/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(339111/1000000)⟩, ⟨areaIndex (0,1,8),true,(233013/1000000)⟩, ⟨areaIndex (4,7,9),true,(37783/250000)⟩,
   ⟨areaIndex (3,5,7),true,(209341/1000000)⟩, ⟨areaIndex (1,4,7),true,(145781/1000000)⟩, ⟨areaIndex (5,7,8),true,(170409/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(30887/250000)⟩, ⟨areaIndex (2,4,9),true,(54063/500000)⟩, ⟨areaIndex (2,5,8),true,(61427/200000)⟩,
   ⟨areaIndex (1,5,8),true,(47341/200000)⟩, ⟨areaIndex (0,3,5),true,(98669/1000000)⟩, ⟨areaIndex (4,8,9),true,(127597/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[73, 41, 38, 10, 72, 3, 25],⟨areaIndex (0,7,8),true,(4333/31250)⟩⟩, .regular ⟨.polynomial 25,[82, 45, 78, 64, 24, 15, 31],⟨areaIndex (0,3,7),true,(136227/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 13, 43, 73, 72, 44, 26],⟨areaIndex (0,3,8),true,(105759/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 2, 74, 51, 18, 41, 37],⟨areaIndex (7,8,9),true,(20509/200000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 76, 64],⟨areaIndex (0,1,4),true,(419013/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 77, 48],⟨areaIndex (0,3,4),true,(291759/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 75, 46],⟨areaIndex (0,3,9),true,(322227/1000000)⟩⟩, .regular ⟨.polynomial 31,[79, 6, 45],⟨areaIndex (0,4,7),true,(20291/62500)⟩⟩,
   .regular ⟨.polynomial 32,[75, 71, 22],⟨areaIndex (1,2,3),true,(145733/500000)⟩⟩, .regular ⟨.polynomial 33,[76, 13, 15],⟨areaIndex (1,2,4),true,(362329/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[70, 19, 49],⟨areaIndex (1,4,5),true,(84541/200000)⟩⟩, .regular ⟨.polynomial 35,[15, 68, 13],⟨areaIndex (1,4,9),true,(389913/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(389913/1000000)⟩, ⟨areaIndex (1,4,5),true,(84541/200000)⟩, ⟨areaIndex (1,2,4),true,(362329/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(145733/500000)⟩, ⟨areaIndex (0,4,7),true,(20291/62500)⟩, ⟨areaIndex (0,3,9),true,(322227/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(291759/1000000)⟩, ⟨areaIndex (0,1,4),true,(419013/1000000)⟩, ⟨areaIndex (7,8,9),true,(20509/200000)⟩,
   ⟨areaIndex (0,3,8),true,(105759/1000000)⟩, ⟨areaIndex (0,3,7),true,(136227/1000000)⟩, ⟨areaIndex (0,7,8),true,(4333/31250)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[61, 60, 17],⟨areaIndex (2,5,8),true,(356409/1000000)⟩⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (1,2,5),true,(145733/500000)⟩⟩,
   .regular ⟨.polynomial 38,[59],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[51, 75, 87, 16, 96, 49],⟨areaIndex (0,2,8),false,(12493/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[52, 76, 88, 17, 93, 6],⟨areaIndex (2,4,8),true,(5541/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[53, 77, 89, 18, 35, 3, 43],⟨areaIndex (2,5,8),false,(585089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[54, 78, 90, 19, 11, 80, 60],⟨areaIndex (3,8,9),true,(36863/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[55, 79, 91, 20, 90, 7],⟨areaIndex (4,8,9),true,(71071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[54, 3, 92, 20, 35, 52],⟨areaIndex (0,8,9),false,(315763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 69, 20, 38, 14, 74, 2],⟨areaIndex (3,7,9),true,(3403/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 70, 21, 39, 93, 29, 2],⟨areaIndex (4,7,9),true,(20097/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[55, 0, 92, 15, 55],⟨areaIndex (0,4,7),false,(116647/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(116647/200000)⟩, ⟨areaIndex (4,7,9),true,(20097/100000)⟩, ⟨areaIndex (3,7,9),true,(3403/25000)⟩,
   ⟨areaIndex (0,8,9),false,(315763/500000)⟩, ⟨areaIndex (4,8,9),true,(71071/500000)⟩, ⟨areaIndex (3,8,9),true,(36863/250000)⟩,
   ⟨areaIndex (2,5,8),false,(585089/1000000)⟩, ⟨areaIndex (2,4,8),true,(5541/40000)⟩, ⟨areaIndex (0,2,8),false,(12493/20000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(145733/500000)⟩, ⟨areaIndex (2,5,8),true,(356409/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[56, 1, 93, 16, 105, 14, 90],⟨areaIndex (1,2,7),true,(121553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[54, 3, 82, 88, 20, 19, 96],⟨areaIndex (0,4,7),true,(381783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[55, 4, 83, 89, 86, 69, 6],⟨areaIndex (4,7,8),true,(100517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[55, 66, 36, 87, 18, 83, 82],⟨areaIndex (2,3,8),true,(101997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 33, 76, 77, 83, 0],⟨areaIndex (2,3,7),true,(128791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 34, 77, 78, 81, 12],⟨areaIndex (2,4,7),true,(132329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[12, 35, 78, 79, 86, 75, 73],⟨areaIndex (3,4,7),true,(27061/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[13, 36, 79, 80, 57, 50],⟨areaIndex (4,5,7),false,(124369/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[57, 71, 73, 75, 96, 21],⟨areaIndex (1,5,8),true,(4861/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 38, 6, 72, 89, 88, 4],⟨areaIndex (2,3,8),true,(208151/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[82, 7],⟨areaIndex (0,2,4),true,(700367/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 31],⟨areaIndex (0,4,9),true,(88739/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(88739/125000)⟩, ⟨areaIndex (0,2,4),true,(700367/1000000)⟩, ⟨areaIndex (2,3,8),true,(208151/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(4861/20000)⟩, ⟨areaIndex (4,5,7),false,(124369/200000)⟩, ⟨areaIndex (3,4,7),true,(27061/200000)⟩,
   ⟨areaIndex (2,4,7),true,(132329/1000000)⟩, ⟨areaIndex (2,3,7),true,(128791/1000000)⟩, ⟨areaIndex (2,3,8),true,(101997/500000)⟩,
   ⟨areaIndex (4,7,8),true,(100517/1000000)⟩, ⟨areaIndex (0,4,7),true,(381783/1000000)⟩, ⟨areaIndex (1,2,7),true,(121553/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[84, 9],⟨areaIndex (2,4,5),true,(700367/1000000)⟩⟩, .regular ⟨.polynomial 42,[69, 11, 106],⟨areaIndex (4,7,9),false,(201211/500000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 101, 9],⟨areaIndex (1,2,3),true,(21459/62500)⟩⟩, .regular ⟨.polynomial 44,[14, 43, 9],⟨areaIndex (1,2,4),true,(399663/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[100, 7, 79],⟨areaIndex (1,4,5),true,(8581/20000)⟩⟩, .regular ⟨.polynomial 8,[122, 48, 6, 107, 71],⟨areaIndex (0,2,9),true,(49647/500000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 95, 108, 97, 73],⟨areaIndex (2,5,9),true,(137331/1000000)⟩⟩, .regular ⟨.polynomial 47,[99, 0, 96, 6, 28],⟨areaIndex (2,4,9),true,(3637/31250)⟩⟩,
   .regular ⟨.polynomial 9,[99, 92, 10, 93, 26],⟨areaIndex (2,3,7),true,(32363/250000)⟩⟩, .regular ⟨.polynomial 48,[8, 93, 28, 94, 27],⟨areaIndex (2,4,7),true,(66671/500000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 91, 110, 102, 31],⟨areaIndex (1,3,4),true,(247843/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 88, 111, 13, 32],⟨areaIndex (1,3,8),true,(219313/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(219313/1000000)⟩, ⟨areaIndex (1,3,4),true,(247843/1000000)⟩, ⟨areaIndex (2,4,7),true,(66671/500000)⟩,
   ⟨areaIndex (2,3,7),true,(32363/250000)⟩, ⟨areaIndex (2,4,9),true,(3637/31250)⟩, ⟨areaIndex (2,5,9),true,(137331/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(49647/500000)⟩, ⟨areaIndex (1,4,5),true,(8581/20000)⟩, ⟨areaIndex (1,2,4),true,(399663/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(21459/62500)⟩, ⟨areaIndex (4,7,9),false,(201211/500000)⟩, ⟨areaIndex (2,4,5),true,(700367/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[13, 108, 120, 8, 84],⟨areaIndex (2,4,8),true,(28851/200000)⟩⟩, .regular ⟨.polynomial 51,[121, 26, 13, 22, 25],⟨areaIndex (4,8,9),true,(77197/500000)⟩⟩,
   .regular ⟨.polynomial 52,[130, 13, 124, 36, 78],⟨areaIndex (0,2,5),true,(106851/1000000)⟩⟩, .regular ⟨.polynomial 53,[0, 92, 121, 106, 33],⟨areaIndex (0,3,5),true,(2267/20000)⟩⟩,
   .regular ⟨.polynomial 14,[116, 91, 11, 93, 77],⟨areaIndex (1,5,8),true,(244549/1000000)⟩⟩, .regular ⟨.polynomial 54,[27, 100, 122, 7, 15],⟨areaIndex (0,2,7),true,(23809/200000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 28, 103, 49, 29, 128, 88],⟨areaIndex (1,5,7),true,(187139/1000000)⟩⟩, .regular ⟨.polynomial 17,[28, 13, 103, 19, 6, 124, 34],⟨areaIndex (2,4,7),true,(14159/100000)⟩⟩,
   .regular ⟨.polynomial 18,[105, 8, 104, 120, 43, 119, 87],⟨areaIndex (5,7,8),true,(180813/1000000)⟩⟩, .regular ⟨.polynomial 20,[121, 1, 2, 113, 120, 20, 87],⟨areaIndex (3,5,7),true,(14573/62500)⟩⟩,
   .regular ⟨.polynomial 56,[11, 107, 27, 44, 121, 21, 43],⟨areaIndex (1,4,7),true,(44251/250000)⟩⟩, .regular ⟨.polynomial 22,[54, 100, 119, 7, 131, 123, 84],⟨areaIndex (0,1,8),true,(33619/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(33619/125000)⟩, ⟨areaIndex (1,4,7),true,(44251/250000)⟩, ⟨areaIndex (3,5,7),true,(14573/62500)⟩,
   ⟨areaIndex (5,7,8),true,(180813/1000000)⟩, ⟨areaIndex (2,4,7),true,(14159/100000)⟩, ⟨areaIndex (1,5,7),true,(187139/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(23809/200000)⟩, ⟨areaIndex (1,5,8),true,(244549/1000000)⟩, ⟨areaIndex (0,3,5),true,(2267/20000)⟩,
   ⟨areaIndex (0,2,5),true,(106851/1000000)⟩, ⟨areaIndex (4,8,9),true,(77197/500000)⟩, ⟨areaIndex (2,4,8),true,(28851/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[34, 101, 33, 8, 132, 2, 85],⟨areaIndex (0,7,8),true,(87097/500000)⟩⟩, .regular ⟨.polynomial 25,[142, 30, 26, 124, 56, 16, 91],⟨areaIndex (0,3,7),true,(21783/125000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 12, 103, 26, 132, 104, 86],⟨areaIndex (0,3,8),true,(56819/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 2, 27, 111, 21, 36, 97],⟨areaIndex (7,8,9),true,(55763/500000)⟩⟩,
   .regular ⟨.polynomial 57,[145, 41, 24, 133, 59, 111, 98],⟨areaIndex (1,7,9),true,(13731/125000)⟩⟩, .regular ⟨.polynomial 28,[5, 137, 125],⟨areaIndex (0,1,4),true,(56869/125000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 5, 114],⟨areaIndex (0,2,8),true,(386239/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 139, 110],⟨areaIndex (0,3,4),true,(149819/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 137, 46],⟨areaIndex (0,3,9),true,(50423/125000)⟩⟩, .regular ⟨.polynomial 59,[8, 138, 5],⟨areaIndex (0,8,9),true,(2367/6250)⟩⟩,
   .regular ⟨.polynomial 32,[45, 133, 25],⟨areaIndex (1,2,3),true,(68801/200000)⟩⟩, .regular ⟨.polynomial 33,[46, 12, 15],⟨areaIndex (1,2,4),true,(440147/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(440147/1000000)⟩, ⟨areaIndex (1,2,3),true,(68801/200000)⟩, ⟨areaIndex (0,8,9),true,(2367/6250)⟩,
   ⟨areaIndex (0,3,9),true,(50423/125000)⟩, ⟨areaIndex (0,3,4),true,(149819/500000)⟩, ⟨areaIndex (0,2,8),true,(386239/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(56869/125000)⟩, ⟨areaIndex (1,7,9),true,(13731/125000)⟩, ⟨areaIndex (7,8,9),true,(55763/500000)⟩,
   ⟨areaIndex (0,3,8),true,(56819/500000)⟩, ⟨areaIndex (0,3,7),true,(21783/125000)⟩, ⟨areaIndex (0,7,8),true,(87097/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 60,[135, 7, 50],⟨areaIndex (1,3,9),true,(42371/125000)⟩⟩, .regular ⟨.polynomial 35,[14, 8, 50],⟨areaIndex (1,4,9),true,(243911/500000)⟩⟩,
   .regular ⟨.polynomial 36,[123, 122, 17],⟨areaIndex (2,5,8),true,(366813/1000000)⟩⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (1,2,5),true,(68801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[112, 136, 148, 16, 41, 4],⟨areaIndex (2,4,8),true,(37391/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[113, 137, 149, 17, 26, 1, 103],⟨areaIndex (2,5,8),false,(577721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[114, 138, 150, 18, 9, 5, 120],⟨areaIndex (3,8,9),true,(82979/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[115, 139, 151, 19, 43, 5],⟨areaIndex (4,8,9),true,(39267/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[114, 3, 152, 13, 114],⟨areaIndex (0,2,8),false,(620693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[115, 4, 153, 14, 39, 113],⟨areaIndex (0,8,9),false,(24801/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[1, 130, 21, 28, 13, 135, 3],⟨areaIndex (3,7,9),true,(76749/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[2, 131, 22, 29, 47, 39, 3],⟨areaIndex (4,7,9),true,(53279/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(53279/250000)⟩, ⟨areaIndex (3,7,9),true,(76749/500000)⟩, ⟨areaIndex (0,8,9),false,(24801/40000)⟩,
   ⟨areaIndex (0,2,8),false,(620693/1000000)⟩, ⟨areaIndex (4,8,9),true,(39267/250000)⟩, ⟨areaIndex (3,8,9),true,(82979/500000)⟩,
   ⟨areaIndex (2,5,8),false,(577721/1000000)⟩, ⟨areaIndex (2,4,8),true,(37391/250000)⟩, ⟨areaIndex (1,2,5),true,(68801/200000)⟩,
   ⟨areaIndex (2,5,8),true,(366813/1000000)⟩, ⟨areaIndex (1,4,9),true,(243911/500000)⟩, ⟨areaIndex (1,3,9),true,(42371/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[116, 0, 153, 58, 116],⟨areaIndex (0,4,7),false,(571089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[117, 1, 154, 59, 166, 13, 151],⟨areaIndex (1,2,7),true,(32451/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[115, 3, 21, 149, 20, 18, 50],⟨areaIndex (0,4,7),true,(401613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[116, 4, 22, 150, 27, 24, 17],⟨areaIndex (0,7,8),true,(193403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[117, 5, 23, 151, 148, 131, 8],⟨areaIndex (4,7,8),true,(257/2500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[117, 128, 36, 149, 18, 145, 144],⟨areaIndex (2,3,8),true,(104827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[12, 33, 138, 139, 145, 0],⟨areaIndex (2,3,7),true,(26269/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[13, 34, 139, 140, 147, 136, 134],⟨areaIndex (3,4,7),true,(17079/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[14, 35, 140, 141, 118, 111],⟨areaIndex (4,5,7),false,(309383/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[118, 132, 134, 136, 22, 21, 17],⟨areaIndex (1,2,8),true,(183357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 37, 5, 133, 150, 149, 3],⟨areaIndex (2,3,8),true,(8473/40000)⟩⟩, .regular ⟨.polynomial 39,[143, 6],⟨areaIndex (0,2,4),true,(14053/20000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(14053/20000)⟩, ⟨areaIndex (2,3,8),true,(8473/40000)⟩, ⟨areaIndex (1,2,8),true,(183357/500000)⟩,
   ⟨areaIndex (4,5,7),false,(309383/500000)⟩, ⟨areaIndex (3,4,7),true,(17079/125000)⟩, ⟨areaIndex (2,3,7),true,(26269/200000)⟩,
   ⟨areaIndex (2,3,8),true,(104827/500000)⟩, ⟨areaIndex (4,7,8),true,(257/2500)⟩, ⟨areaIndex (0,7,8),true,(193403/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(401613/1000000)⟩, ⟨areaIndex (1,2,7),true,(32451/250000)⟩, ⟨areaIndex (0,4,7),false,(571089/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[7, 32],⟨areaIndex (0,4,9),true,(90147/125000)⟩⟩, .regular ⟨.polynomial 41,[145, 8],⟨areaIndex (2,4,5),true,(14053/20000)⟩⟩,
   .regular ⟨.polynomial 42,[130, 11, 167],⟨areaIndex (4,7,9),false,(5978/15625)⟩⟩, .regular ⟨.polynomial 43,[13, 162, 8],⟨areaIndex (1,2,3),true,(354149/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 41, 44],⟨areaIndex (1,2,4),true,(224199/500000)⟩⟩, .regular ⟨.polynomial 61,[182, 4, 35, 59, 135],⟨areaIndex (0,1,9),true,(130023/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[183, 58, 6, 168, 132],⟨areaIndex (0,2,9),true,(100589/1000000)⟩⟩, .regular ⟨.polynomial 46,[27, 156, 169, 158, 134],⟨areaIndex (2,5,9),true,(18171/125000)⟩⟩,
   .regular ⟨.polynomial 47,[160, 0, 157, 6, 89],⟨areaIndex (2,4,9),true,(118203/1000000)⟩⟩, .regular ⟨.polynomial 9,[160, 153, 10, 154, 27],⟨areaIndex (2,3,7),true,(65847/500000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 151, 170, 162, 91],⟨areaIndex (1,3,4),true,(31503/125000)⟩⟩, .regular ⟨.polynomial 50,[7, 148, 171, 12, 92],⟨areaIndex (1,3,8),true,(55949/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(55949/250000)⟩, ⟨areaIndex (1,3,4),true,(31503/125000)⟩, ⟨areaIndex (2,3,7),true,(65847/500000)⟩,
   ⟨areaIndex (2,4,9),true,(118203/1000000)⟩, ⟨areaIndex (2,5,9),true,(18171/125000)⟩, ⟨areaIndex (0,2,9),true,(100589/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(130023/1000000)⟩, ⟨areaIndex (1,2,4),true,(224199/500000)⟩, ⟨areaIndex (1,2,3),true,(354149/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(5978/15625)⟩, ⟨areaIndex (2,4,5),true,(14053/20000)⟩, ⟨areaIndex (0,4,9),true,(90147/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 11,[12, 168, 180, 7, 144],⟨areaIndex (2,4,8),true,(75473/500000)⟩⟩, .regular ⟨.polynomial 51,[181, 25, 12, 20, 24],⟨areaIndex (4,8,9),true,(164521/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[190, 12, 184, 34, 138],⟨areaIndex (0,2,5),true,(112757/1000000)⟩⟩, .regular ⟨.polynomial 53,[0, 152, 181, 166, 33],⟨areaIndex (0,3,5),true,(115747/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[25, 159, 181, 56, 13],⟨areaIndex (0,2,7),true,(132041/1000000)⟩⟩, .regular ⟨.polynomial 62,[37, 185, 38, 47, 19, 187, 147],⟨areaIndex (1,5,8),true,(269883/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[25, 11, 162, 17, 5, 183, 32],⟨areaIndex (2,4,7),true,(14749/100000)⟩⟩, .regular ⟨.polynomial 18,[164, 7, 163, 179, 40, 178, 146],⟨areaIndex (5,7,8),true,(18309/100000)⟩⟩,
   .regular ⟨.polynomial 63,[172, 2, 161, 22, 171, 176, 142],⟨areaIndex (1,3,8),true,(28323/125000)⟩⟩, .regular ⟨.polynomial 56,[10, 166, 25, 41, 180, 19, 102],⟨areaIndex (1,4,7),true,(188331/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[52, 159, 178, 6, 190, 182, 143],⟨areaIndex (0,1,8),true,(278007/1000000)⟩⟩, .regular ⟨.polynomial 64,[53, 36, 22, 182, 17, 27, 146],⟨areaIndex (0,3,7),true,(18517/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(18517/100000)⟩, ⟨areaIndex (0,1,8),true,(278007/1000000)⟩, ⟨areaIndex (1,4,7),true,(188331/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(28323/125000)⟩, ⟨areaIndex (5,7,8),true,(18309/100000)⟩, ⟨areaIndex (2,4,7),true,(14749/100000)⟩,
   ⟨areaIndex (1,5,8),true,(269883/1000000)⟩, ⟨areaIndex (0,2,7),true,(132041/1000000)⟩, ⟨areaIndex (0,3,5),true,(115747/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(112757/1000000)⟩, ⟨areaIndex (4,8,9),true,(164521/1000000)⟩, ⟨areaIndex (2,4,8),true,(75473/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[8, 10, 161, 23, 190, 162, 144],⟨areaIndex (0,3,8),true,(116831/1000000)⟩⟩, .regular ⟨.polynomial 27,[16, 33, 24, 169, 18, 32, 155],⟨areaIndex (7,8,9),true,(116153/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[203, 38, 21, 191, 56, 169, 156],⟨areaIndex (1,7,9),true,(60139/500000)⟩⟩, .regular ⟨.polynomial 28,[4, 195, 183],⟨areaIndex (0,1,4),true,(464007/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 36, 172],⟨areaIndex (0,2,8),true,(104611/250000)⟩⟩, .regular ⟨.polynomial 29,[4, 197, 168],⟨areaIndex (0,3,4),true,(302831/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 195, 43],⟨areaIndex (0,3,9),true,(107917/250000)⟩⟩, .regular ⟨.polynomial 59,[39, 196, 5],⟨areaIndex (0,8,9),true,(100639/250000)⟩⟩,
   .regular ⟨.polynomial 32,[42, 191, 22],⟨areaIndex (1,2,3),true,(177249/500000)⟩⟩, .regular ⟨.polynomial 33,[43, 11, 14],⟨areaIndex (1,2,4),true,(149/320)⟩⟩,
   .regular ⟨.polynomial 60,[193, 7, 47],⟨areaIndex (1,3,9),true,(45847/125000)⟩⟩, .regular ⟨.polynomial 36,[180, 179, 15],⟨areaIndex (2,5,8),true,(36909/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(36909/100000)⟩, ⟨areaIndex (1,3,9),true,(45847/125000)⟩, ⟨areaIndex (1,2,4),true,(149/320)⟩,
   ⟨areaIndex (1,2,3),true,(177249/500000)⟩, ⟨areaIndex (0,8,9),true,(100639/250000)⟩, ⟨areaIndex (0,3,9),true,(107917/250000)⟩,
   ⟨areaIndex (0,3,4),true,(302831/1000000)⟩, ⟨areaIndex (0,2,8),true,(104611/250000)⟩, ⟨areaIndex (0,1,4),true,(464007/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(60139/500000)⟩, ⟨areaIndex (7,8,9),true,(116153/1000000)⟩, ⟨areaIndex (0,3,8),true,(116831/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[3],⟨areaIndex (1,2,5),true,(177249/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[169, 193, 205, 14, 37, 3],⟨areaIndex (2,4,8),true,(30641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[170, 194, 206, 15, 23, 1, 160],⟨areaIndex (2,5,8),false,(575571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[171, 195, 207, 16, 8, 4, 177],⟨areaIndex (3,8,9),true,(86657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[170, 2, 208, 11, 170],⟨areaIndex (0,2,8),false,(154263/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[171, 3, 209, 12, 34, 169],⟨areaIndex (0,8,9),false,(123237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[1, 186, 50, 25, 12, 194, 181],⟨areaIndex (3,4,7),true,(27667/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[2, 187, 51, 26, 12, 192, 3],⟨areaIndex (3,7,9),true,(161229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[3, 188, 52, 27, 43, 35, 30],⟨areaIndex (4,7,9),true,(13687/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[56, 52, 53, 213, 44, 0],⟨areaIndex (4,8,9),true,(82739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[174, 1, 211, 55, 174],⟨areaIndex (0,4,7),false,(565213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 21, 212, 55, 224, 49, 209],⟨areaIndex (1,2,7),true,(134311/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(134311/1000000)⟩, ⟨areaIndex (0,4,7),false,(565213/1000000)⟩, ⟨areaIndex (4,8,9),true,(82739/500000)⟩,
   ⟨areaIndex (4,7,9),true,(13687/62500)⟩, ⟨areaIndex (3,7,9),true,(161229/1000000)⟩, ⟨areaIndex (3,4,7),true,(27667/200000)⟩,
   ⟨areaIndex (0,8,9),false,(123237/200000)⟩, ⟨areaIndex (0,2,8),false,(154263/250000)⟩, ⟨areaIndex (3,8,9),true,(86657/500000)⟩,
   ⟨areaIndex (2,5,8),false,(575571/1000000)⟩, ⟨areaIndex (2,4,8),true,(30641/200000)⟩, ⟨areaIndex (1,2,5),true,(177249/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[173, 4, 21, 207, 20, 18, 47],⟨areaIndex (0,4,7),true,(40957/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[174, 5, 22, 208, 26, 24, 17],⟨areaIndex (0,7,8),true,(203283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[175, 6, 23, 209, 206, 189, 4],⟨areaIndex (4,7,8),true,(104087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[12, 31, 195, 196, 202, 52],⟨areaIndex (2,3,7),true,(66093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[13, 32, 196, 197, 174, 167],⟨areaIndex (4,5,7),false,(617853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[174, 188, 190, 192, 20, 19, 16],⟨areaIndex (1,2,8),true,(380747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 34, 3, 189, 206, 205, 2],⟨areaIndex (2,3,8),true,(213403/1000000)⟩⟩, .regular ⟨.polynomial 39,[199, 4],⟨areaIndex (0,2,4),true,(703937/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 30],⟨areaIndex (0,4,9),true,(72709/100000)⟩⟩, .regular ⟨.polynomial 41,[201, 6],⟨areaIndex (2,4,5),true,(703937/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[186, 9, 13],⟨areaIndex (0,7,9),false,(248643/1000000)⟩⟩, .regular ⟨.polynomial 42,[187, 10, 224],⟨areaIndex (4,7,9),false,(74927/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(74927/200000)⟩, ⟨areaIndex (0,7,9),false,(248643/1000000)⟩, ⟨areaIndex (2,4,5),true,(703937/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(72709/100000)⟩, ⟨areaIndex (0,2,4),true,(703937/1000000)⟩, ⟨areaIndex (2,3,8),true,(213403/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(380747/1000000)⟩, ⟨areaIndex (4,5,7),false,(617853/1000000)⟩, ⟨areaIndex (2,3,7),true,(66093/500000)⟩,
   ⟨areaIndex (4,7,8),true,(104087/1000000)⟩, ⟨areaIndex (0,7,8),true,(203283/1000000)⟩, ⟨areaIndex (0,4,7),true,(40957/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 43,[12, 219, 8],⟨areaIndex (1,2,3),true,(359497/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 39, 42],⟨areaIndex (1,2,4),true,(117533/250000)⟩⟩,
   .regular ⟨.polynomial 61,[239, 5, 34, 55, 192],⟨areaIndex (0,1,9),true,(132397/1000000)⟩⟩, .regular ⟨.polynomial 8,[240, 54, 7, 225, 189],⟨areaIndex (0,2,9),true,(10097/100000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 213, 226, 215, 191],⟨areaIndex (2,5,9),true,(146973/1000000)⟩⟩, .regular ⟨.polynomial 47,[217, 0, 214, 7, 146],⟨areaIndex (2,4,9),true,(118673/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[217, 210, 11, 211, 27],⟨areaIndex (2,3,7),true,(132441/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 208, 227, 219, 148],⟨areaIndex (1,3,4),true,(254093/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 224, 236, 6, 200],⟨areaIndex (2,4,8),true,(30793/200000)⟩⟩, .regular ⟨.polynomial 51,[237, 24, 12, 18, 22],⟨areaIndex (4,8,9),true,(16993/100000)⟩⟩,
   .regular ⟨.polynomial 52,[246, 12, 240, 33, 194],⟨areaIndex (0,2,5),true,(57013/500000)⟩⟩, .regular ⟨.polynomial 53,[0, 208, 237, 222, 32],⟨areaIndex (0,3,5),true,(3637/31250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(3637/31250)⟩, ⟨areaIndex (0,2,5),true,(57013/500000)⟩, ⟨areaIndex (4,8,9),true,(16993/100000)⟩,
   ⟨areaIndex (2,4,8),true,(30793/200000)⟩, ⟨areaIndex (1,3,4),true,(254093/1000000)⟩, ⟨areaIndex (2,3,7),true,(132441/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(118673/1000000)⟩, ⟨areaIndex (2,5,9),true,(146973/1000000)⟩, ⟨areaIndex (0,2,9),true,(10097/100000)⟩,
   ⟨areaIndex (0,1,9),true,(132397/1000000)⟩, ⟨areaIndex (1,2,4),true,(117533/250000)⟩, ⟨areaIndex (1,2,3),true,(359497/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 54,[23, 215, 237, 53, 12],⟨areaIndex (0,2,7),true,(27657/200000)⟩⟩, .regular ⟨.polynomial 62,[36, 241, 37, 45, 19, 243, 203],⟨areaIndex (1,5,8),true,(277597/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 10, 218, 17, 5, 239, 32],⟨areaIndex (2,4,7),true,(9377/62500)⟩⟩, .regular ⟨.polynomial 18,[220, 54, 219, 235, 39, 234, 202],⟨areaIndex (5,7,8),true,(36773/200000)⟩⟩,
   .regular ⟨.polynomial 63,[228, 2, 217, 22, 227, 232, 198],⟨areaIndex (1,3,8),true,(116171/500000)⟩⟩, .regular ⟨.polynomial 56,[9, 222, 34, 40, 236, 19, 158],⟨areaIndex (1,4,7),true,(191589/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[50, 215, 234, 6, 246, 238, 199],⟨areaIndex (0,1,8),true,(280297/1000000)⟩⟩, .regular ⟨.polynomial 64,[51, 35, 22, 238, 16, 36, 202],⟨areaIndex (0,3,7),true,(96223/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 10, 217, 23, 246, 218, 200],⟨areaIndex (0,3,8),true,(23683/200000)⟩⟩, .regular ⟨.polynomial 27,[15, 31, 24, 225, 17, 30, 211],⟨areaIndex (7,8,9),true,(2369/20000)⟩⟩,
   .regular ⟨.polynomial 57,[259, 37, 20, 247, 54, 225, 212],⟨areaIndex (1,7,9),true,(31057/250000)⟩⟩, .regular ⟨.polynomial 28,[4, 251, 239],⟨areaIndex (0,1,4),true,(466297/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(466297/1000000)⟩, ⟨areaIndex (1,7,9),true,(31057/250000)⟩, ⟨areaIndex (7,8,9),true,(2369/20000)⟩,
   ⟨areaIndex (0,3,8),true,(23683/200000)⟩, ⟨areaIndex (0,3,7),true,(96223/500000)⟩, ⟨areaIndex (0,1,8),true,(280297/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(191589/1000000)⟩, ⟨areaIndex (1,3,8),true,(116171/500000)⟩, ⟨areaIndex (5,7,8),true,(36773/200000)⟩,
   ⟨areaIndex (2,4,7),true,(9377/62500)⟩, ⟨areaIndex (1,5,8),true,(277597/1000000)⟩, ⟨areaIndex (0,2,7),true,(27657/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 65,[214, 35, 9],⟨areaIndex (0,2,7),false,(60731/200000)⟩⟩, .regular ⟨.polynomial 58,[12, 35, 229],⟨areaIndex (0,2,8),true,(54321/125000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 254, 225],⟨areaIndex (0,3,4),true,(60883/200000)⟩⟩, .regular ⟨.polynomial 30,[7, 252, 43],⟨areaIndex (0,3,9),true,(17867/40000)⟩⟩,
   .regular ⟨.polynomial 59,[38, 253, 6],⟨areaIndex (0,8,9),true,(414733/1000000)⟩⟩, .regular ⟨.polynomial 32,[41, 248, 22],⟨areaIndex (1,2,3),true,(44969/125000)⟩⟩,
   .regular ⟨.polynomial 33,[42, 12, 15],⟨areaIndex (1,2,4),true,(118983/250000)⟩⟩, .regular ⟨.polynomial 60,[250, 8, 47],⟨areaIndex (1,3,9),true,(378457/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[237, 236, 16],⟨areaIndex (2,5,8),true,(73973/200000)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (1,2,5),true,(44969/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[226, 250, 262, 15, 38, 3],⟨areaIndex (2,4,8),true,(6189/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[227, 251, 263, 16, 24, 1, 217],⟨areaIndex (2,5,8),false,(114943/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(114943/200000)⟩, ⟨areaIndex (2,4,8),true,(6189/40000)⟩, ⟨areaIndex (1,2,5),true,(44969/125000)⟩,
   ⟨areaIndex (2,5,8),true,(73973/200000)⟩, ⟨areaIndex (1,3,9),true,(378457/1000000)⟩, ⟨areaIndex (1,2,4),true,(118983/250000)⟩,
   ⟨areaIndex (1,2,3),true,(44969/125000)⟩, ⟨areaIndex (0,8,9),true,(414733/1000000)⟩, ⟨areaIndex (0,3,9),true,(17867/40000)⟩,
   ⟨areaIndex (0,3,4),true,(60883/200000)⟩, ⟨areaIndex (0,2,8),true,(54321/125000)⟩, ⟨areaIndex (0,2,7),false,(60731/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[228, 252, 264, 17, 8, 4, 234],⟨areaIndex (3,8,9),true,(88407/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[227, 2, 265, 11, 227],⟨areaIndex (0,2,8),false,(153883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[0, 242, 48, 25, 11, 250, 237],⟨areaIndex (3,4,7),true,(34847/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[1, 243, 49, 26, 11, 248, 2],⟨areaIndex (3,7,9),true,(33053/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[2, 244, 50, 27, 43, 34, 30],⟨areaIndex (4,7,9),true,(222113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[54, 50, 51, 269, 231, 16],⟨areaIndex (0,2,8),false,(612207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, true⟩,[55, 51, 52, 270, 230, 43],⟨areaIndex (0,8,9),false,(612239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[56, 52, 53, 271, 46, 2],⟨areaIndex (4,8,9),true,(170443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[232, 3, 269, 55, 232],⟨areaIndex (0,4,7),false,(140523/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 23, 270, 55, 282, 51, 267],⟨areaIndex (1,2,7),true,(136709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[231, 6, 23, 265, 22, 19, 49],⟨areaIndex (0,4,7),true,(413079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[232, 7, 24, 266, 28, 26, 18],⟨areaIndex (0,7,8),true,(207749/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(207749/1000000)⟩, ⟨areaIndex (0,4,7),true,(413079/1000000)⟩, ⟨areaIndex (1,2,7),true,(136709/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(140523/250000)⟩, ⟨areaIndex (4,8,9),true,(170443/1000000)⟩, ⟨areaIndex (0,8,9),false,(612239/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(612207/1000000)⟩, ⟨areaIndex (4,7,9),true,(222113/1000000)⟩, ⟨areaIndex (3,7,9),true,(33053/200000)⟩,
   ⟨areaIndex (3,4,7),true,(34847/250000)⟩, ⟨areaIndex (0,2,8),false,(153883/250000)⟩, ⟨areaIndex (3,8,9),true,(88407/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[233, 8, 25, 267, 264, 247, 4],⟨areaIndex (4,7,8),true,(52423/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[13, 33, 253, 254, 260, 54],⟨areaIndex (2,3,7),true,(132639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[14, 34, 254, 255, 232, 225],⟨areaIndex (4,5,7),false,(617487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[232, 246, 248, 250, 21, 20, 17],⟨areaIndex (1,2,8),true,(193597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 36, 3, 247, 264, 263, 2],⟨areaIndex (2,3,8),true,(214281/1000000)⟩⟩, .regular ⟨.polynomial 39,[257, 4],⟨areaIndex (0,2,4),true,(88087/125000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 32],⟨areaIndex (0,4,9),true,(365073/500000)⟩⟩, .regular ⟨.polynomial 41,[259, 6],⟨areaIndex (2,4,5),true,(88087/125000)⟩⟩,
   .regular ⟨.polynomial 42,[244, 9, 15],⟨areaIndex (0,7,9),false,(242013/1000000)⟩⟩, .regular ⟨.polynomial 42,[245, 10, 282],⟨areaIndex (4,7,9),false,(185563/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 277, 8],⟨areaIndex (1,2,3),true,(90587/250000)⟩⟩, .regular ⟨.polynomial 44,[13, 41, 44],⟨areaIndex (1,2,4),true,(47833/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(47833/100000)⟩, ⟨areaIndex (1,2,3),true,(90587/250000)⟩, ⟨areaIndex (4,7,9),false,(185563/500000)⟩,
   ⟨areaIndex (0,7,9),false,(242013/1000000)⟩, ⟨areaIndex (2,4,5),true,(88087/125000)⟩, ⟨areaIndex (0,4,9),true,(365073/500000)⟩,
   ⟨areaIndex (0,2,4),true,(88087/125000)⟩, ⟨areaIndex (2,3,8),true,(214281/1000000)⟩, ⟨areaIndex (1,2,8),true,(193597/500000)⟩,
   ⟨areaIndex (4,5,7),false,(617487/1000000)⟩, ⟨areaIndex (2,3,7),true,(132639/1000000)⟩, ⟨areaIndex (4,7,8),true,(52423/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 61,[297, 5, 36, 56, 250],⟨areaIndex (0,1,9),true,(133199/1000000)⟩⟩, .regular ⟨.polynomial 8,[298, 55, 7, 283, 247],⟨areaIndex (0,2,9),true,(101121/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 271, 284, 273, 249],⟨areaIndex (2,5,9),true,(147777/1000000)⟩⟩, .regular ⟨.polynomial 47,[275, 0, 272, 7, 204],⟨areaIndex (2,4,9),true,(118923/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[275, 268, 11, 269, 28],⟨areaIndex (2,3,7),true,(132781/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 266, 285, 277, 206],⟨areaIndex (1,3,4),true,(255197/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[12, 17, 294, 51, 21],⟨areaIndex (2,4,8),true,(39067/250000)⟩⟩, .regular ⟨.polynomial 51,[295, 26, 12, 18, 22],⟨areaIndex (4,8,9),true,(86471/500000)⟩⟩,
   .regular ⟨.polynomial 52,[304, 12, 298, 34, 252],⟨areaIndex (0,2,5),true,(57337/500000)⟩⟩, .regular ⟨.polynomial 53,[0, 266, 295, 280, 33],⟨areaIndex (0,3,5),true,(58331/500000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 273, 295, 55, 12],⟨areaIndex (0,2,7),true,(141109/1000000)⟩⟩, .regular ⟨.polynomial 62,[37, 299, 38, 47, 19, 301, 261],⟨areaIndex (1,5,8),true,(56051/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(56051/200000)⟩, ⟨areaIndex (0,2,7),true,(141109/1000000)⟩, ⟨areaIndex (0,3,5),true,(58331/500000)⟩,
   ⟨areaIndex (0,2,5),true,(57337/500000)⟩, ⟨areaIndex (4,8,9),true,(86471/500000)⟩, ⟨areaIndex (2,4,8),true,(39067/250000)⟩,
   ⟨areaIndex (1,3,4),true,(255197/1000000)⟩, ⟨areaIndex (2,3,7),true,(132781/1000000)⟩, ⟨areaIndex (2,4,9),true,(118923/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(147777/1000000)⟩, ⟨areaIndex (0,2,9),true,(101121/1000000)⟩, ⟨areaIndex (0,1,9),true,(133199/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[23, 10, 276, 17, 5, 297, 29],⟨areaIndex (2,4,7),true,(37991/250000)⟩⟩, .regular ⟨.polynomial 18,[278, 56, 277, 293, 40, 292, 260],⟨areaIndex (5,7,8),true,(5777/31250)⟩⟩,
   .regular ⟨.polynomial 63,[286, 2, 275, 22, 285, 290, 256],⟨areaIndex (1,3,8),true,(117423/500000)⟩⟩, .regular ⟨.polynomial 56,[9, 280, 36, 41, 294, 19, 216],⟨areaIndex (1,4,7),true,(193363/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[52, 273, 292, 6, 304, 296, 257],⟨areaIndex (0,1,8),true,(280903/1000000)⟩⟩, .regular ⟨.polynomial 64,[53, 37, 22, 296, 16, 38, 260],⟨areaIndex (0,3,7),true,(97891/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 10, 275, 23, 304, 276, 258],⟨areaIndex (0,3,8),true,(14907/125000)⟩⟩, .regular ⟨.polynomial 27,[15, 31, 24, 283, 17, 30, 269],⟨areaIndex (7,8,9),true,(2989/25000)⟩⟩,
   .regular ⟨.polynomial 57,[317, 39, 20, 305, 56, 283, 270],⟨areaIndex (1,7,9),true,(62847/500000)⟩⟩, .regular ⟨.polynomial 28,[4, 309, 297],⟨areaIndex (0,1,4),true,(466903/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[272, 35, 9],⟨areaIndex (0,2,7),false,(149107/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 311, 282],⟨areaIndex (0,3,4),true,(38157/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(38157/125000)⟩, ⟨areaIndex (0,2,7),false,(149107/500000)⟩, ⟨areaIndex (0,1,4),true,(466903/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(62847/500000)⟩, ⟨areaIndex (7,8,9),true,(2989/25000)⟩, ⟨areaIndex (0,3,8),true,(14907/125000)⟩,
   ⟨areaIndex (0,3,7),true,(97891/500000)⟩, ⟨areaIndex (0,1,8),true,(280903/1000000)⟩, ⟨areaIndex (1,4,7),true,(193363/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(117423/500000)⟩, ⟨areaIndex (5,7,8),true,(5777/31250)⟩, ⟨areaIndex (2,4,7),true,(37991/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[6, 309, 44],⟨areaIndex (0,3,9),true,(454047/1000000)⟩⟩, .regular ⟨.polynomial 59,[37, 310, 5],⟨areaIndex (0,8,9),true,(420309/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[40, 305, 21],⟨areaIndex (1,2,3),true,(36249/100000)⟩⟩, .regular ⟨.polynomial 33,[41, 11, 14],⟨areaIndex (1,2,4),true,(120509/250000)⟩⟩,
   .regular ⟨.polynomial 60,[307, 7, 48],⟨areaIndex (1,3,9),true,(383959/1000000)⟩⟩, .regular ⟨.polynomial 36,[294, 293, 15],⟨areaIndex (2,5,8),true,(23179/62500)⟩⟩,
   .regular ⟨.polynomial 37,[3],⟨areaIndex (1,2,5),true,(36249/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[283, 307, 319, 14, 22, 0, 273],⟨areaIndex (2,5,8),false,(574271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[284, 308, 320, 15, 7, 3, 290],⟨areaIndex (3,8,9),true,(89251/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[51, 297, 45, 22, 9, 305, 292],⟨areaIndex (3,4,7),true,(140087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[52, 298, 46, 23, 9, 303, 1],⟨areaIndex (3,7,9),true,(167553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[53, 299, 47, 24, 40, 31, 27],⟨areaIndex (4,7,9),true,(7007/31250)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(7007/31250)⟩, ⟨areaIndex (3,7,9),true,(167553/1000000)⟩, ⟨areaIndex (3,4,7),true,(140087/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(89251/500000)⟩, ⟨areaIndex (2,5,8),false,(574271/1000000)⟩, ⟨areaIndex (1,2,5),true,(36249/100000)⟩,
   ⟨areaIndex (2,5,8),true,(23179/62500)⟩, ⟨areaIndex (1,3,9),true,(383959/1000000)⟩, ⟨areaIndex (1,2,4),true,(120509/250000)⟩,
   ⟨areaIndex (1,2,3),true,(36249/100000)⟩, ⟨areaIndex (0,8,9),true,(420309/1000000)⟩, ⟨areaIndex (0,3,9),true,(454047/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[51, 47, 48, 324, 286, 13],⟨areaIndex (0,2,8),false,(608747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, true⟩,[52, 48, 49, 325, 285, 40],⟨areaIndex (0,8,9),false,(608487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[53, 49, 50, 326, 43, 2],⟨areaIndex (4,8,9),true,(173291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[287, 3, 324, 52, 287],⟨areaIndex (0,4,7),false,(559981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 20, 325, 52, 337, 48, 322],⟨areaIndex (1,2,7),true,(34491/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[286, 6, 20, 320, 19, 17, 46],⟨areaIndex (0,4,7),true,(414803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[287, 7, 21, 321, 25, 23, 16],⟨areaIndex (0,7,8),true,(209859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[288, 8, 22, 322, 319, 302, 4],⟨areaIndex (4,7,8),true,(52641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[12, 30, 308, 309, 315, 51],⟨areaIndex (2,3,7),true,(132883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[13, 31, 309, 310, 287, 280],⟨areaIndex (4,5,7),false,(617297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[287, 301, 303, 305, 19, 18, 15],⟨areaIndex (1,2,8),true,(390727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 33, 3, 302, 319, 318, 2],⟨areaIndex (2,3,8),true,(26847/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(26847/125000)⟩, ⟨areaIndex (1,2,8),true,(390727/1000000)⟩, ⟨areaIndex (4,5,7),false,(617297/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(132883/1000000)⟩, ⟨areaIndex (4,7,8),true,(52641/500000)⟩, ⟨areaIndex (0,7,8),true,(209859/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(414803/1000000)⟩, ⟨areaIndex (1,2,7),true,(34491/250000)⟩, ⟨areaIndex (0,4,7),false,(559981/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(173291/1000000)⟩, ⟨areaIndex (0,8,9),false,(608487/1000000)⟩, ⟨areaIndex (0,2,8),false,(608747/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 41,[312, 4],⟨areaIndex (2,4,5),true,(176283/250000)⟩⟩, .regular ⟨.polynomial 67,[38, 7, 36],⟨areaIndex (0,2,4),true,(176969/250000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 335, 14],⟨areaIndex (0,4,9),true,(732027/1000000)⟩⟩, .regular ⟨.polynomial 42,[299, 9, 15],⟨areaIndex (0,7,9),false,(119089/500000)⟩⟩,
   .regular ⟨.polynomial 42,[300, 10, 337],⟨areaIndex (4,7,9),false,(184701/500000)⟩⟩, .regular ⟨.polynomial 43,[12, 332, 8],⟨areaIndex (1,2,3),true,(363847/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 38, 41],⟨areaIndex (1,2,4),true,(483291/1000000)⟩⟩, .regular ⟨.polynomial 61,[352, 4, 33, 53, 305],⟨areaIndex (0,1,9),true,(66777/500000)⟩⟩,
   .regular ⟨.polynomial 8,[353, 52, 6, 338, 302],⟨areaIndex (0,2,9),true,(50771/500000)⟩⟩, .regular ⟨.polynomial 46,[26, 326, 339, 328, 304],⟨areaIndex (2,5,9),true,(29639/200000)⟩⟩,
   .regular ⟨.polynomial 47,[330, 0, 327, 9, 259],⟨areaIndex (2,4,9),true,(119059/1000000)⟩⟩, .regular ⟨.polynomial 9,[330, 323, 11, 324, 27],⟨areaIndex (2,3,7),true,(33241/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(33241/250000)⟩, ⟨areaIndex (2,4,9),true,(119059/1000000)⟩, ⟨areaIndex (2,5,9),true,(29639/200000)⟩,
   ⟨areaIndex (0,2,9),true,(50771/500000)⟩, ⟨areaIndex (0,1,9),true,(66777/500000)⟩, ⟨areaIndex (1,2,4),true,(483291/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(363847/1000000)⟩, ⟨areaIndex (4,7,9),false,(184701/500000)⟩, ⟨areaIndex (0,7,9),false,(119089/500000)⟩,
   ⟨areaIndex (0,4,9),true,(732027/1000000)⟩, ⟨areaIndex (0,2,4),true,(176969/250000)⟩, ⟨areaIndex (2,4,5),true,(176283/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 49,[6, 321, 340, 332, 261],⟨areaIndex (1,3,4),true,(255777/1000000)⟩⟩, .regular ⟨.polynomial 66,[11, 17, 349, 48, 21],⟨areaIndex (2,4,8),true,(6333/40000)⟩⟩,
   .regular ⟨.polynomial 51,[350, 26, 11, 18, 22],⟨areaIndex (4,8,9),true,(87433/500000)⟩⟩, .regular ⟨.polynomial 52,[359, 14, 353, 32, 307],⟨areaIndex (0,2,5),true,(14377/125000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 321, 350, 335, 32],⟨areaIndex (0,3,5),true,(14601/125000)⟩⟩, .regular ⟨.polynomial 54,[23, 328, 350, 52, 12],⟨areaIndex (0,2,7),true,(4459/31250)⟩⟩,
   .regular ⟨.polynomial 62,[35, 354, 36, 44, 19, 356, 316],⟨areaIndex (1,5,8),true,(281731/1000000)⟩⟩, .regular ⟨.polynomial 17,[23, 10, 331, 16, 5, 352, 29],⟨areaIndex (2,4,7),true,(9603/62500)⟩⟩,
   .regular ⟨.polynomial 18,[333, 53, 332, 348, 38, 347, 315],⟨areaIndex (5,7,8),true,(927/5000)⟩⟩, .regular ⟨.polynomial 63,[341, 2, 330, 22, 340, 345, 311],⟨areaIndex (1,3,8),true,(118111/500000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 335, 36, 39, 349, 21, 271],⟨areaIndex (1,4,7),true,(311/1600)⟩⟩, .regular ⟨.polynomial 22,[49, 328, 347, 6, 359, 351, 312],⟨areaIndex (0,1,8),true,(281081/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(281081/1000000)⟩, ⟨areaIndex (1,4,7),true,(311/1600)⟩, ⟨areaIndex (1,3,8),true,(118111/500000)⟩,
   ⟨areaIndex (5,7,8),true,(927/5000)⟩, ⟨areaIndex (2,4,7),true,(9603/62500)⟩, ⟨areaIndex (1,5,8),true,(281731/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(4459/31250)⟩, ⟨areaIndex (0,3,5),true,(14601/125000)⟩, ⟨areaIndex (0,2,5),true,(14377/125000)⟩,
   ⟨areaIndex (4,8,9),true,(87433/500000)⟩, ⟨areaIndex (2,4,8),true,(6333/40000)⟩, ⟨areaIndex (1,3,4),true,(255777/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 64,[50, 37, 21, 351, 16, 38, 315],⟨areaIndex (0,3,7),true,(197561/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 10, 330, 22, 359, 331, 313],⟨areaIndex (0,3,8),true,(5989/50000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 31, 23, 338, 17, 30, 324],⟨areaIndex (7,8,9),true,(120189/1000000)⟩⟩, .regular ⟨.polynomial 57,[372, 39, 20, 360, 53, 338, 325],⟨areaIndex (1,7,9),true,(126521/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 364, 352],⟨areaIndex (0,1,4),true,(467081/1000000)⟩⟩, .regular ⟨.polynomial 65,[11, 35, 9],⟨areaIndex (0,2,4),true,(711139/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[328, 36, 10],⟨areaIndex (0,2,7),false,(147403/500000)⟩⟩, .regular ⟨.polynomial 58,[13, 36, 343],⟨areaIndex (0,2,8),true,(445547/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 368, 339],⟨areaIndex (0,3,4),true,(15289/50000)⟩⟩, .regular ⟨.polynomial 30,[8, 366, 46],⟨areaIndex (0,3,9),true,(229057/500000)⟩⟩,
   .regular ⟨.polynomial 59,[39, 367, 7],⟨areaIndex (0,8,9),true,(52881/125000)⟩⟩, .regular ⟨.polynomial 32,[42, 362, 23],⟨areaIndex (1,2,3),true,(45491/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(45491/125000)⟩, ⟨areaIndex (0,8,9),true,(52881/125000)⟩, ⟨areaIndex (0,3,9),true,(229057/500000)⟩,
   ⟨areaIndex (0,3,4),true,(15289/50000)⟩, ⟨areaIndex (0,2,8),true,(445547/1000000)⟩, ⟨areaIndex (0,2,7),false,(147403/500000)⟩,
   ⟨areaIndex (0,2,4),true,(711139/1000000)⟩, ⟨areaIndex (0,1,4),true,(467081/1000000)⟩, ⟨areaIndex (1,7,9),true,(126521/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(120189/1000000)⟩, ⟨areaIndex (0,3,8),true,(5989/50000)⟩, ⟨areaIndex (0,3,7),true,(197561/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 33,[43, 13, 16],⟨areaIndex (1,2,4),true,(485987/1000000)⟩⟩, .regular ⟨.polynomial 60,[364, 9, 50],⟨areaIndex (1,3,9),true,(193537/500000)⟩⟩,
   .regular ⟨.polynomial 68,[328, 18, 351],⟨areaIndex (4,5,7),false,(616609/1000000)⟩⟩, .regular ⟨.polynomial 36,[352, 351, 18],⟨areaIndex (2,5,8),true,(1857/5000)⟩⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (1,2,5),true,(45491/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[341, 365, 377, 17, 25, 0, 331],⟨areaIndex (2,5,8),false,(287019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[342, 366, 378, 18, 8, 4, 348],⟨areaIndex (3,8,9),true,(44861/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[341, 29, 379, 11, 381, 42],⟨areaIndex (4,5,8),true,(93021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[55, 356, 49, 26, 11, 364, 351],⟨areaIndex (3,4,7),true,(70293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[56, 357, 50, 27, 11, 362, 2],⟨areaIndex (3,7,9),true,(169041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[57, 358, 51, 28, 43, 35, 31],⟨areaIndex (4,7,9),true,(28223/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[55, 51, 52, 383, 345, 16],⟨areaIndex (0,2,8),false,(12131/20000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(12131/20000)⟩, ⟨areaIndex (4,7,9),true,(28223/125000)⟩, ⟨areaIndex (3,7,9),true,(169041/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(70293/500000)⟩, ⟨areaIndex (4,5,8),true,(93021/1000000)⟩, ⟨areaIndex (3,8,9),true,(44861/250000)⟩,
   ⟨areaIndex (2,5,8),false,(287019/500000)⟩, ⟨areaIndex (1,2,5),true,(45491/125000)⟩, ⟨areaIndex (2,5,8),true,(1857/5000)⟩,
   ⟨areaIndex (4,5,7),false,(616609/1000000)⟩, ⟨areaIndex (1,3,9),true,(193537/500000)⟩, ⟨areaIndex (1,2,4),true,(485987/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,9, true⟩,[56, 52, 53, 384, 344, 44],⟨areaIndex (0,8,9),false,(303077/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[57, 53, 54, 385, 19, 29],⟨areaIndex (2,4,8),true,(79609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[58, 54, 55, 386, 47, 3],⟨areaIndex (4,8,9),true,(1401/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[347, 4, 384, 57, 347],⟨areaIndex (0,4,7),false,(558421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[3, 25, 385, 57, 397, 53, 382],⟨areaIndex (1,2,7),true,(138679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[346, 7, 25, 380, 24, 20, 50],⟨areaIndex (0,4,7),true,(207917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[347, 8, 26, 381, 30, 28, 19],⟨areaIndex (0,7,8),true,(105511/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[348, 9, 27, 382, 379, 362, 4],⟨areaIndex (4,7,8),true,(52781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 35, 368, 369, 375, 56],⟨areaIndex (2,3,7),true,(66509/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[346, 13, 362, 364, 21, 20, 16],⟨areaIndex (1,2,8),true,(392759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[19, 37, 2, 14, 378, 377, 1],⟨areaIndex (2,3,8),true,(215157/1000000)⟩⟩, .regular ⟨.polynomial 41,[371, 3],⟨areaIndex (2,4,5),true,(176353/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(176353/250000)⟩, ⟨areaIndex (2,3,8),true,(215157/1000000)⟩, ⟨areaIndex (1,2,8),true,(392759/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(66509/500000)⟩, ⟨areaIndex (4,7,8),true,(52781/500000)⟩, ⟨areaIndex (0,7,8),true,(105511/500000)⟩,
   ⟨areaIndex (0,4,7),true,(207917/500000)⟩, ⟨areaIndex (1,2,7),true,(138679/1000000)⟩, ⟨areaIndex (0,4,7),false,(558421/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(1401/8000)⟩, ⟨areaIndex (2,4,8),true,(79609/500000)⟩, ⟨areaIndex (0,8,9),false,(303077/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 67,[42, 6, 40],⟨areaIndex (0,2,4),true,(71217/100000)⟩⟩, .regular ⟨.polynomial 42,[7, 394, 14],⟨areaIndex (0,4,9),true,(367309/500000)⟩⟩,
   .regular ⟨.polynomial 42,[358, 8, 15],⟨areaIndex (0,7,9),false,(235587/1000000)⟩⟩, .regular ⟨.polynomial 42,[359, 9, 396],⟨areaIndex (4,7,9),false,(368371/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 391, 7],⟨areaIndex (1,2,3),true,(364697/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 42, 45],⟨areaIndex (1,2,4),true,(243351/500000)⟩⟩,
   .regular ⟨.polynomial 69,[43, 38, 19],⟨areaIndex (1,4,9),true,(13667/25000)⟩⟩, .regular ⟨.polynomial 4,[374, 372, 23],⟨areaIndex (3,4,5),true,(279021/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[413, 6, 39, 59, 366],⟨areaIndex (0,1,9),true,(67041/500000)⟩⟩, .regular ⟨.polynomial 8,[414, 58, 8, 399, 363],⟨areaIndex (0,2,9),true,(102087/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[29, 387, 400, 389, 365],⟨areaIndex (2,5,9),true,(29683/200000)⟩⟩, .regular ⟨.polynomial 47,[391, 0, 388, 11, 320],⟨areaIndex (2,4,9),true,(119137/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(119137/1000000)⟩, ⟨areaIndex (2,5,9),true,(29683/200000)⟩, ⟨areaIndex (0,2,9),true,(102087/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(67041/500000)⟩, ⟨areaIndex (3,4,5),true,(279021/1000000)⟩, ⟨areaIndex (1,4,9),true,(13667/25000)⟩,
   ⟨areaIndex (1,2,4),true,(243351/500000)⟩, ⟨areaIndex (1,2,3),true,(364697/1000000)⟩, ⟨areaIndex (4,7,9),false,(368371/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(235587/1000000)⟩, ⟨areaIndex (0,4,9),true,(367309/500000)⟩, ⟨areaIndex (0,2,4),true,(71217/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 9,[391, 384, 13, 385, 30],⟨areaIndex (2,3,7),true,(133079/1000000)⟩⟩, .regular ⟨.polynomial 49,[8, 5, 401, 393, 322],⟨areaIndex (1,3,4),true,(64029/250000)⟩⟩,
   .regular ⟨.polynomial 70,[412, 24, 410, 14, 372],⟨areaIndex (4,5,8),true,(93147/1000000)⟩⟩, .regular ⟨.polynomial 66,[14, 19, 411, 55, 23],⟨areaIndex (2,4,8),true,(80107/500000)⟩⟩,
   .regular ⟨.polynomial 51,[412, 29, 14, 20, 24],⟨areaIndex (4,8,9),true,(176471/1000000)⟩⟩, .regular ⟨.polynomial 52,[421, 17, 415, 36, 369],⟨areaIndex (0,2,5),true,(115201/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 383, 412, 397, 36],⟨areaIndex (0,3,5),true,(23377/200000)⟩⟩, .regular ⟨.polynomial 54,[25, 390, 412, 59, 15],⟨areaIndex (0,2,7),true,(143773/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[39, 416, 40, 51, 22, 418, 378],⟨areaIndex (1,5,8),true,(282471/1000000)⟩⟩, .regular ⟨.polynomial 17,[25, 11, 393, 19, 5, 414, 32],⟨areaIndex (2,4,7),true,(155069/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[395, 60, 394, 410, 42, 409, 377],⟨areaIndex (5,7,8),true,(185693/1000000)⟩⟩, .regular ⟨.polynomial 63,[403, 2, 15, 25, 402, 407, 373],⟨areaIndex (1,3,8),true,(118503/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(118503/500000)⟩, ⟨areaIndex (5,7,8),true,(185693/1000000)⟩, ⟨areaIndex (2,4,7),true,(155069/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(282471/1000000)⟩, ⟨areaIndex (0,2,7),true,(143773/1000000)⟩, ⟨areaIndex (0,3,5),true,(23377/200000)⟩,
   ⟨areaIndex (0,2,5),true,(115201/1000000)⟩, ⟨areaIndex (4,8,9),true,(176471/1000000)⟩, ⟨areaIndex (2,4,8),true,(80107/500000)⟩,
   ⟨areaIndex (4,5,8),true,(93147/1000000)⟩, ⟨areaIndex (1,3,4),true,(64029/250000)⟩, ⟨areaIndex (2,3,7),true,(133079/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 56,[10, 397, 39, 43, 411, 24, 333],⟨areaIndex (1,4,7),true,(97493/500000)⟩⟩, .regular ⟨.polynomial 22,[56, 390, 409, 6, 421, 413, 374],⟨areaIndex (0,1,8),true,(281141/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[57, 40, 24, 413, 17, 41, 377],⟨areaIndex (0,3,7),true,(99443/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 10, 392, 25, 421, 393, 375],⟨areaIndex (0,3,8),true,(4813/40000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 33, 26, 400, 18, 32, 386],⟨areaIndex (7,8,9),true,(120747/1000000)⟩⟩, .regular ⟨.polynomial 57,[434, 42, 23, 422, 60, 400, 387],⟨areaIndex (1,7,9),true,(31769/250000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 426, 414],⟨areaIndex (0,1,4),true,(467141/1000000)⟩⟩, .regular ⟨.polynomial 71,[0, 387, 24],⟨areaIndex (0,1,9),true,(17077/125000)⟩⟩,
   .regular ⟨.polynomial 65,[12, 38, 10],⟨areaIndex (0,2,4),true,(178669/250000)⟩⟩, .regular ⟨.polynomial 65,[391, 39, 11],⟨areaIndex (0,2,7),false,(146177/500000)⟩⟩,
   .regular ⟨.polynomial 58,[14, 39, 406],⟨areaIndex (0,2,8),true,(89559/200000)⟩⟩, .regular ⟨.polynomial 29,[7, 431, 402],⟨areaIndex (0,3,4),true,(12253/40000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(12253/40000)⟩, ⟨areaIndex (0,2,8),true,(89559/200000)⟩, ⟨areaIndex (0,2,7),false,(146177/500000)⟩,
   ⟨areaIndex (0,2,4),true,(178669/250000)⟩, ⟨areaIndex (0,1,9),true,(17077/125000)⟩, ⟨areaIndex (0,1,4),true,(467141/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(31769/250000)⟩, ⟨areaIndex (7,8,9),true,(120747/1000000)⟩, ⟨areaIndex (0,3,8),true,(4813/40000)⟩,
   ⟨areaIndex (0,3,7),true,(99443/500000)⟩, ⟨areaIndex (0,1,8),true,(281141/1000000)⟩, ⟨areaIndex (1,4,7),true,(97493/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 30,[9, 429, 50],⟨areaIndex (0,3,9),true,(460927/1000000)⟩⟩, .regular ⟨.polynomial 59,[42, 430, 8],⟨areaIndex (0,8,9),true,(424769/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[45, 425, 25],⟨areaIndex (1,2,3),true,(182379/500000)⟩⟩, .regular ⟨.polynomial 33,[46, 14, 17],⟨areaIndex (1,2,4),true,(244367/500000)⟩⟩,
   .regular ⟨.polynomial 60,[427, 10, 54],⟨areaIndex (1,3,9),true,(389117/1000000)⟩⟩, .regular ⟨.polynomial 68,[391, 19, 414],⟨areaIndex (4,5,7),false,(153797/250000)⟩⟩,
   .regular ⟨.polynomial 36,[415, 414, 19],⟨areaIndex (2,5,8),true,(371693/1000000)⟩⟩, .regular ⟨.polynomial 72,[410, 408, 28],⟨areaIndex (3,4,5),true,(279147/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5],⟨areaIndex (1,2,5),true,(182379/500000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (2,3,5),false,(720853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[406, 430, 442, 20, 28, 1, 396],⟨areaIndex (2,5,8),false,(114781/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[407, 431, 443, 21, 10, 6, 413],⟨areaIndex (3,8,9),true,(180081/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(180081/1000000)⟩, ⟨areaIndex (2,5,8),false,(114781/200000)⟩, ⟨areaIndex (2,3,5),false,(720853/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(182379/500000)⟩, ⟨areaIndex (3,4,5),true,(279147/1000000)⟩, ⟨areaIndex (2,5,8),true,(371693/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(153797/250000)⟩, ⟨areaIndex (1,3,9),true,(389117/1000000)⟩, ⟨areaIndex (1,2,4),true,(244367/500000)⟩,
   ⟨areaIndex (1,2,3),true,(182379/500000)⟩, ⟨areaIndex (0,8,9),true,(424769/1000000)⟩, ⟨areaIndex (0,3,9),true,(460927/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[406, 32, 444, 13, 446, 48],⟨areaIndex (4,5,8),true,(18651/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[61, 421, 54, 29, 13, 429, 416],⟨areaIndex (3,4,7),true,(70463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[62, 422, 55, 30, 13, 427, 2],⟨areaIndex (3,7,9),true,(85027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[63, 423, 56, 31, 49, 39, 34],⟨areaIndex (4,7,9),true,(28387/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[60, 56, 57, 448, 410, 18],⟨areaIndex (0,2,8),false,(9453/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, true⟩,[61, 57, 58, 449, 409, 50],⟨areaIndex (0,8,9),false,(24181/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[62, 58, 59, 450, 21, 32],⟨areaIndex (2,4,8),true,(6437/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[63, 59, 60, 451, 53, 3],⟨areaIndex (4,8,9),true,(17669/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[412, 4, 449, 62, 412],⟨areaIndex (0,4,7),false,(557109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[3, 28, 450, 62, 462, 59, 447],⟨areaIndex (1,2,7),true,(69557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[411, 7, 28, 445, 27, 22, 56],⟨areaIndex (0,4,7),true,(16673/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[412, 8, 29, 446, 33, 31, 21],⟨areaIndex (0,7,8),true,(5297/25000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(5297/25000)⟩, ⟨areaIndex (0,4,7),true,(16673/40000)⟩, ⟨areaIndex (1,2,7),true,(69557/500000)⟩,
   ⟨areaIndex (0,4,7),false,(557109/1000000)⟩, ⟨areaIndex (4,8,9),true,(17669/100000)⟩, ⟨areaIndex (2,4,8),true,(6437/40000)⟩,
   ⟨areaIndex (0,8,9),false,(24181/40000)⟩, ⟨areaIndex (0,2,8),false,(9453/15625)⟩, ⟨areaIndex (4,7,9),true,(28387/125000)⟩,
   ⟨areaIndex (3,7,9),true,(85027/500000)⟩, ⟨areaIndex (3,4,7),true,(70463/500000)⟩, ⟨areaIndex (4,5,8),true,(18651/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[413, 9, 30, 447, 444, 427, 4],⟨areaIndex (4,7,8),true,(52901/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 38, 433, 434, 440, 62],⟨areaIndex (2,3,7),true,(13311/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[411, 13, 427, 429, 23, 22, 17],⟨areaIndex (1,2,8),true,(197021/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[21, 40, 2, 14, 443, 442, 1],⟨areaIndex (2,3,8),true,(107791/500000)⟩⟩,
   .regular ⟨.polynomial 41,[436, 3],⟨areaIndex (2,4,5),true,(176413/250000)⟩⟩, .regular ⟨.polynomial 67,[45, 6, 43],⟨areaIndex (0,2,4),true,(715667/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 459, 14],⟨areaIndex (0,4,9),true,(736921/1000000)⟩⟩, .regular ⟨.polynomial 42,[423, 8, 15],⟨areaIndex (0,7,9),false,(58321/250000)⟩⟩,
   .regular ⟨.polynomial 42,[424, 9, 461],⟨areaIndex (4,7,9),false,(18369/50000)⟩⟩, .regular ⟨.polynomial 43,[11, 456, 7],⟨areaIndex (1,2,3),true,(45653/125000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 45, 48],⟨areaIndex (1,2,4),true,(489169/1000000)⟩⟩, .regular ⟨.polynomial 69,[46, 41, 19],⟨areaIndex (1,4,9),true,(274579/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(274579/500000)⟩, ⟨areaIndex (1,2,4),true,(489169/1000000)⟩, ⟨areaIndex (1,2,3),true,(45653/125000)⟩,
   ⟨areaIndex (4,7,9),false,(18369/50000)⟩, ⟨areaIndex (0,7,9),false,(58321/250000)⟩, ⟨areaIndex (0,4,9),true,(736921/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(715667/1000000)⟩, ⟨areaIndex (2,4,5),true,(176413/250000)⟩, ⟨areaIndex (2,3,8),true,(107791/500000)⟩,
   ⟨areaIndex (1,2,8),true,(197021/500000)⟩, ⟨areaIndex (2,3,7),true,(13311/100000)⟩, ⟨areaIndex (4,7,8),true,(52901/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 4,[439, 437, 23],⟨areaIndex (3,4,5),true,(55851/200000)⟩⟩, .regular ⟨.polynomial 8,[478, 61, 7, 463, 427],⟨areaIndex (0,2,9),true,(51263/500000)⟩⟩,
   .regular ⟨.polynomial 46,[29, 451, 464, 453, 429],⟨areaIndex (2,5,9),true,(74271/500000)⟩⟩, .regular ⟨.polynomial 47,[455, 0, 452, 10, 29],⟨areaIndex (2,4,9),true,(7451/62500)⟩⟩,
   .regular ⟨.polynomial 9,[455, 448, 12, 449, 29],⟨areaIndex (2,3,7),true,(133179/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 4, 465, 457, 31],⟨areaIndex (1,3,4),true,(256491/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[476, 23, 474, 13, 436],⟨areaIndex (4,5,8),true,(93357/1000000)⟩⟩, .regular ⟨.polynomial 66,[13, 18, 475, 57, 22],⟨areaIndex (2,4,8),true,(809/5000)⟩⟩,
   .regular ⟨.polynomial 51,[476, 28, 13, 19, 23],⟨areaIndex (4,8,9),true,(8893/50000)⟩⟩, .regular ⟨.polynomial 52,[485, 16, 479, 36, 433],⟨areaIndex (0,2,5),true,(28829/250000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 447, 476, 461, 35],⟨areaIndex (0,3,5),true,(116931/1000000)⟩⟩, .regular ⟨.polynomial 54,[24, 454, 476, 61, 14],⟨areaIndex (0,2,7),true,(144771/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(144771/1000000)⟩, ⟨areaIndex (0,3,5),true,(116931/1000000)⟩, ⟨areaIndex (0,2,5),true,(28829/250000)⟩,
   ⟨areaIndex (4,8,9),true,(8893/50000)⟩, ⟨areaIndex (2,4,8),true,(809/5000)⟩, ⟨areaIndex (4,5,8),true,(93357/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(256491/1000000)⟩, ⟨areaIndex (2,3,7),true,(133179/1000000)⟩, ⟨areaIndex (2,4,9),true,(7451/62500)⟩,
   ⟨areaIndex (2,5,9),true,(74271/500000)⟩, ⟨areaIndex (0,2,9),true,(51263/500000)⟩, ⟨areaIndex (3,4,5),true,(55851/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 62,[39, 480, 41, 53, 21, 482, 442],⟨areaIndex (1,5,8),true,(282883/1000000)⟩⟩, .regular ⟨.polynomial 17,[24, 11, 457, 18, 5, 478, 31],⟨areaIndex (2,4,7),true,(78101/500000)⟩⟩,
   .regular ⟨.polynomial 18,[459, 62, 458, 474, 43, 473, 441],⟨areaIndex (5,7,8),true,(92929/500000)⟩⟩, .regular ⟨.polynomial 63,[467, 2, 14, 24, 466, 471, 437],⟨areaIndex (1,3,8),true,(29699/125000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 461, 38, 43, 475, 23, 42],⟨areaIndex (1,4,7),true,(195439/1000000)⟩⟩, .regular ⟨.polynomial 22,[58, 454, 473, 6, 485, 477, 438],⟨areaIndex (0,1,8),true,(140583/500000)⟩⟩,
   .regular ⟨.polynomial 64,[59, 39, 23, 477, 58, 40, 441],⟨areaIndex (0,3,7),true,(200203/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 10, 456, 24, 485, 457, 439],⟨areaIndex (0,3,8),true,(151/1250)⟩⟩,
   .regular ⟨.polynomial 27,[16, 32, 25, 464, 18, 31, 450],⟨areaIndex (7,8,9),true,(1894/15625)⟩⟩, .regular ⟨.polynomial 57,[498, 41, 22, 486, 62, 464, 451],⟨areaIndex (1,7,9),true,(12749/100000)⟩⟩,
   .regular ⟨.polynomial 73,[63, 452, 23],⟨areaIndex (0,1,2),true,(93053/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 491, 479],⟨areaIndex (0,1,4),true,(233583/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(233583/500000)⟩, ⟨areaIndex (0,1,2),true,(93053/1000000)⟩, ⟨areaIndex (1,7,9),true,(12749/100000)⟩,
   ⟨areaIndex (7,8,9),true,(1894/15625)⟩, ⟨areaIndex (0,3,8),true,(151/1250)⟩, ⟨areaIndex (0,3,7),true,(200203/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(140583/500000)⟩, ⟨areaIndex (1,4,7),true,(195439/1000000)⟩, ⟨areaIndex (1,3,8),true,(29699/125000)⟩,
   ⟨areaIndex (5,7,8),true,(92929/500000)⟩, ⟨areaIndex (2,4,7),true,(78101/500000)⟩, ⟨areaIndex (1,5,8),true,(282883/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 71,[0, 452, 24],⟨areaIndex (0,1,9),true,(139119/1000000)⟩⟩, .regular ⟨.polynomial 65,[13, 38, 11],⟨areaIndex (0,2,4),true,(358899/500000)⟩⟩,
   .regular ⟨.polynomial 65,[456, 39, 12],⟨areaIndex (0,2,7),false,(29023/100000)⟩⟩, .regular ⟨.polynomial 58,[15, 39, 471],⟨areaIndex (0,2,8),true,(449651/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 496, 467],⟨areaIndex (0,3,4),true,(767/2500)⟩⟩, .regular ⟨.polynomial 30,[10, 494, 50],⟨areaIndex (0,3,9),true,(463257/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[42, 495, 9],⟨areaIndex (0,8,9),true,(26631/62500)⟩⟩, .regular ⟨.polynomial 32,[45, 490, 26],⟨areaIndex (1,2,3),true,(365293/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[46, 15, 18],⟨areaIndex (1,2,4),true,(98151/200000)⟩⟩, .regular ⟨.polynomial 60,[492, 11, 54],⟨areaIndex (1,3,9),true,(24409/62500)⟩⟩,
   .regular ⟨.polynomial 36,[479, 478, 19],⟨areaIndex (2,5,8),true,(185929/500000)⟩⟩, .regular ⟨.polynomial 72,[474, 472, 28],⟨areaIndex (3,4,5),true,(279357/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(279357/1000000)⟩, ⟨areaIndex (2,5,8),true,(185929/500000)⟩, ⟨areaIndex (1,3,9),true,(24409/62500)⟩,
   ⟨areaIndex (1,2,4),true,(98151/200000)⟩, ⟨areaIndex (1,2,3),true,(365293/1000000)⟩, ⟨areaIndex (0,8,9),true,(26631/62500)⟩,
   ⟨areaIndex (0,3,9),true,(463257/1000000)⟩, ⟨areaIndex (0,3,4),true,(767/2500)⟩, ⟨areaIndex (0,2,8),true,(449651/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(29023/100000)⟩, ⟨areaIndex (0,2,4),true,(358899/500000)⟩, ⟨areaIndex (0,1,9),true,(139119/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 37,[4],⟨areaIndex (1,2,5),true,(365293/1000000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (2,3,5),false,(720643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[470, 494, 506, 20, 28, 1, 460],⟨areaIndex (2,5,8),false,(573819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[471, 495, 507, 21, 9, 5, 477],⟨areaIndex (3,8,9),true,(90287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[470, 32, 508, 12, 510, 47],⟨areaIndex (4,5,8),true,(93451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[60, 485, 53, 29, 12, 493, 480],⟨areaIndex (3,4,7),true,(28237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[61, 486, 54, 30, 12, 491, 2],⟨areaIndex (3,7,9),true,(21359/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[62, 487, 55, 31, 48, 39, 34],⟨areaIndex (4,7,9),true,(228203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[59, 55, 56, 512, 474, 17],⟨areaIndex (0,2,8),false,(603657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, true⟩,[60, 56, 57, 513, 473, 49],⟨areaIndex (0,8,9),false,(603121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[61, 57, 58, 514, 20, 32],⟨areaIndex (2,4,8),true,(81197/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[62, 58, 59, 515, 52, 3],⟨areaIndex (4,8,9),true,(35609/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(35609/200000)⟩, ⟨areaIndex (2,4,8),true,(81197/500000)⟩, ⟨areaIndex (0,8,9),false,(603121/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(603657/1000000)⟩, ⟨areaIndex (4,7,9),true,(228203/1000000)⟩, ⟨areaIndex (3,7,9),true,(21359/125000)⟩,
   ⟨areaIndex (3,4,7),true,(28237/200000)⟩, ⟨areaIndex (4,5,8),true,(93451/1000000)⟩, ⟨areaIndex (3,8,9),true,(90287/500000)⟩,
   ⟨areaIndex (2,5,8),false,(573819/1000000)⟩, ⟨areaIndex (2,3,5),false,(720643/1000000)⟩, ⟨areaIndex (1,2,5),true,(365293/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[476, 4, 513, 61, 476],⟨areaIndex (0,4,7),false,(278001/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[3, 28, 514, 61, 26, 58, 511],⟨areaIndex (1,2,7),true,(13943/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[475, 7, 28, 509, 26, 21, 55],⟨areaIndex (0,4,7),true,(41767/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[476, 8, 29, 510, 33, 31, 20],⟨areaIndex (0,7,8),true,(8503/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[477, 9, 30, 511, 508, 491, 4],⟨areaIndex (4,7,8),true,(106009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 38, 497, 498, 504, 61],⟨areaIndex (2,3,7),true,(133199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[475, 13, 491, 493, 22, 21, 17],⟨areaIndex (1,2,8),true,(24683/62500)⟩⟩, .regular ⟨.polynomial 41,[499, 2],⟨areaIndex (2,4,5),true,(705859/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[44, 5, 42],⟨areaIndex (0,2,4),true,(718643/1000000)⟩⟩, .regular ⟨.polynomial 74,[38, 522, 14],⟨areaIndex (0,3,9),true,(18563/40000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 523, 14],⟨areaIndex (0,4,9),true,(738873/1000000)⟩⟩, .regular ⟨.polynomial 42,[487, 8, 15],⟨areaIndex (0,7,9),false,(57833/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(57833/250000)⟩, ⟨areaIndex (0,4,9),true,(738873/1000000)⟩, ⟨areaIndex (0,3,9),true,(18563/40000)⟩,
   ⟨areaIndex (0,2,4),true,(718643/1000000)⟩, ⟨areaIndex (2,4,5),true,(705859/1000000)⟩, ⟨areaIndex (1,2,8),true,(24683/62500)⟩,
   ⟨areaIndex (2,3,7),true,(133199/1000000)⟩, ⟨areaIndex (4,7,8),true,(106009/1000000)⟩, ⟨areaIndex (0,7,8),true,(8503/40000)⟩,
   ⟨areaIndex (0,4,7),true,(41767/100000)⟩, ⟨areaIndex (1,2,7),true,(13943/100000)⟩, ⟨areaIndex (0,4,7),false,(278001/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 42,[488, 9, 525],⟨areaIndex (4,7,9),false,(73307/200000)⟩⟩, .regular ⟨.polynomial 43,[11, 520, 7],⟨areaIndex (1,2,3),true,(365629/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 45, 48],⟨areaIndex (1,2,4),true,(491071/1000000)⟩⟩, .regular ⟨.polynomial 69,[46, 41, 19],⟨areaIndex (1,4,9),true,(137783/250000)⟩⟩,
   .regular ⟨.polynomial 4,[503, 501, 23],⟨areaIndex (3,4,5),true,(279451/1000000)⟩⟩, .regular ⟨.polynomial 8,[42, 61, 8, 527, 491],⟨areaIndex (0,2,9),true,(102909/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[29, 515, 528, 517, 493],⟨areaIndex (2,5,9),true,(9289/62500)⟩⟩, .regular ⟨.polynomial 47,[519, 0, 516, 11, 29],⟨areaIndex (2,4,9),true,(119293/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 3, 528, 520, 30],⟨areaIndex (1,3,4),true,(128411/500000)⟩⟩, .regular ⟨.polynomial 70,[539, 22, 537, 13, 499],⟨areaIndex (4,5,8),true,(46769/500000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 17, 538, 56, 21],⟨areaIndex (2,4,8),true,(32629/200000)⟩⟩, .regular ⟨.polynomial 51,[539, 27, 12, 18, 22],⟨areaIndex (4,8,9),true,(89523/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(89523/500000)⟩, ⟨areaIndex (2,4,8),true,(32629/200000)⟩, ⟨areaIndex (4,5,8),true,(46769/500000)⟩,
   ⟨areaIndex (1,3,4),true,(128411/500000)⟩, ⟨areaIndex (2,4,9),true,(119293/1000000)⟩, ⟨areaIndex (2,5,9),true,(9289/62500)⟩,
   ⟨areaIndex (0,2,9),true,(102909/1000000)⟩, ⟨areaIndex (3,4,5),true,(279451/1000000)⟩, ⟨areaIndex (1,4,9),true,(137783/250000)⟩,
   ⟨areaIndex (1,2,4),true,(491071/1000000)⟩, ⟨areaIndex (1,2,3),true,(365629/1000000)⟩, ⟨areaIndex (4,7,9),false,(73307/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 52,[548, 16, 542, 35, 496],⟨areaIndex (0,2,5),true,(28849/250000)⟩⟩, .regular ⟨.polynomial 53,[0, 510, 539, 524, 34],⟨areaIndex (0,3,5),true,(58481/500000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 517, 539, 60, 13],⟨areaIndex (0,2,7),true,(145607/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 9, 519, 16, 4, 540, 29],⟨areaIndex (2,4,7),true,(157177/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[521, 60, 520, 536, 41, 535, 503],⟨areaIndex (5,7,8),true,(46493/250000)⟩⟩, .regular ⟨.polynomial 56,[8, 522, 35, 40, 536, 21, 39],⟨areaIndex (1,4,7),true,(195801/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[58, 521, 38, 3, 20, 522, 32],⟨areaIndex (2,3,7),true,(133781/1000000)⟩⟩, .regular ⟨.polynomial 22,[55, 516, 535, 5, 547, 539, 500],⟨areaIndex (0,1,8),true,(14059/50000)⟩⟩,
   .regular ⟨.polynomial 64,[56, 37, 21, 539, 55, 38, 503],⟨areaIndex (0,3,7),true,(50337/250000)⟩⟩, .regular ⟨.polynomial 26,[7, 9, 518, 22, 547, 519, 501],⟨areaIndex (0,3,8),true,(121201/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 30, 23, 526, 16, 29, 512],⟨areaIndex (7,8,9),true,(30403/250000)⟩⟩, .regular ⟨.polynomial 57,[60, 39, 20, 548, 59, 526, 513],⟨areaIndex (1,7,9),true,(127831/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(127831/1000000)⟩, ⟨areaIndex (7,8,9),true,(30403/250000)⟩, ⟨areaIndex (0,3,8),true,(121201/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(50337/250000)⟩, ⟨areaIndex (0,1,8),true,(14059/50000)⟩, ⟨areaIndex (2,3,7),true,(133781/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(195801/1000000)⟩, ⟨areaIndex (5,7,8),true,(46493/250000)⟩, ⟨areaIndex (2,4,7),true,(157177/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(145607/1000000)⟩, ⟨areaIndex (0,3,5),true,(58481/500000)⟩, ⟨areaIndex (0,2,5),true,(28849/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 73,[60, 514, 21],⟨areaIndex (0,1,2),true,(4749/50000)⟩⟩, .regular ⟨.polynomial 28,[5, 553, 541],⟨areaIndex (0,1,4),true,(23359/50000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 514, 22],⟨areaIndex (0,1,9),true,(141107/1000000)⟩⟩, .regular ⟨.polynomial 65,[12, 36, 11],⟨areaIndex (0,2,4),true,(360227/500000)⟩⟩,
   .regular ⟨.polynomial 65,[518, 37, 12],⟨areaIndex (0,2,7),false,(28841/100000)⟩⟩, .regular ⟨.polynomial 58,[14, 37, 533],⟨areaIndex (0,2,8),true,(225591/500000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 558, 529],⟨areaIndex (0,3,4),true,(307201/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 556, 48],⟨areaIndex (0,3,9),true,(23261/50000)⟩⟩,
   .regular ⟨.polynomial 59,[40, 557, 9],⟨areaIndex (0,8,9),true,(427187/1000000)⟩⟩, .regular ⟨.polynomial 32,[43, 552, 14],⟨areaIndex (1,2,3),true,(366211/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[44, 16, 18],⟨areaIndex (1,2,4),true,(61551/125000)⟩⟩, .regular ⟨.polynomial 60,[554, 11, 52],⟨areaIndex (1,3,9),true,(391703/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(391703/1000000)⟩, ⟨areaIndex (1,2,4),true,(61551/125000)⟩, ⟨areaIndex (1,2,3),true,(366211/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(427187/1000000)⟩, ⟨areaIndex (0,3,9),true,(23261/50000)⟩, ⟨areaIndex (0,3,4),true,(307201/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(225591/500000)⟩, ⟨areaIndex (0,2,7),false,(28841/100000)⟩, ⟨areaIndex (0,2,4),true,(360227/500000)⟩,
   ⟨areaIndex (0,1,9),true,(141107/1000000)⟩, ⟨areaIndex (0,1,4),true,(23359/50000)⟩, ⟨areaIndex (0,1,2),true,(4749/50000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 36,[541, 540, 19],⟨areaIndex (2,5,8),true,(92993/250000)⟩⟩, .regular ⟨.polynomial 72,[536, 534, 27],⟨areaIndex (3,4,5),true,(139769/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (1,2,5),true,(366211/1000000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (2,3,5),false,(360231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[532, 556, 568, 20, 27, 1, 522],⟨areaIndex (2,5,8),false,(573689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[533, 557, 569, 21, 9, 5, 539],⟨areaIndex (3,8,9),true,(180983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[532, 31, 570, 12, 572, 46],⟨areaIndex (4,5,8),true,(93619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[58, 547, 51, 28, 12, 555, 542],⟨areaIndex (3,4,7),true,(141403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[59, 548, 52, 29, 12, 553, 2],⟨areaIndex (3,7,9),true,(85783/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[60, 549, 53, 30, 46, 37, 33],⟨areaIndex (4,7,9),true,(229159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[57, 53, 54, 574, 536, 17],⟨areaIndex (0,2,8),false,(301257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, true⟩,[58, 54, 55, 575, 535, 47],⟨areaIndex (0,8,9),false,(300961/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(300961/500000)⟩, ⟨areaIndex (0,2,8),false,(301257/500000)⟩, ⟨areaIndex (4,7,9),true,(229159/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(85783/500000)⟩, ⟨areaIndex (3,4,7),true,(141403/1000000)⟩, ⟨areaIndex (4,5,8),true,(93619/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(180983/1000000)⟩, ⟨areaIndex (2,5,8),false,(573689/1000000)⟩, ⟨areaIndex (2,3,5),false,(360231/500000)⟩,
   ⟨areaIndex (1,2,5),true,(366211/1000000)⟩, ⟨areaIndex (3,4,5),true,(139769/500000)⟩, ⟨areaIndex (2,5,8),true,(92993/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[59, 55, 56, 576, 20, 32],⟨areaIndex (2,4,8),true,(81827/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[60, 56, 57, 577, 50, 3],⟨areaIndex (4,8,9),true,(89603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[538, 4, 575, 59, 538],⟨areaIndex (0,4,7),false,(277523/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[3, 28, 576, 59, 26, 56, 573],⟨areaIndex (1,2,7),true,(140049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[537, 7, 28, 571, 26, 21, 53],⟨areaIndex (0,4,7),true,(209191/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[538, 8, 29, 572, 33, 31, 20],⟨areaIndex (0,7,8),true,(42631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[539, 9, 30, 573, 570, 553, 4],⟨areaIndex (4,7,8),true,(106187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[536, 12, 552, 554, 21, 20, 16],⟨areaIndex (1,2,8),true,(396019/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[560, 1],⟨areaIndex (2,4,5),true,(706037/1000000)⟩⟩, .regular ⟨.polynomial 67,[42, 4, 41],⟨areaIndex (0,2,4),true,(360583/500000)⟩⟩,
   .regular ⟨.polynomial 74,[37, 583, 13],⟨areaIndex (0,3,9),true,(232957/500000)⟩⟩, .regular ⟨.polynomial 42,[6, 584, 13],⟨areaIndex (0,4,9),true,(740541/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(740541/1000000)⟩, ⟨areaIndex (0,3,9),true,(232957/500000)⟩, ⟨areaIndex (0,2,4),true,(360583/500000)⟩,
   ⟨areaIndex (2,4,5),true,(706037/1000000)⟩, ⟨areaIndex (1,2,8),true,(396019/1000000)⟩, ⟨areaIndex (4,7,8),true,(106187/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(42631/200000)⟩, ⟨areaIndex (0,4,7),true,(209191/500000)⟩, ⟨areaIndex (1,2,7),true,(140049/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(277523/500000)⟩, ⟨areaIndex (4,8,9),true,(89603/500000)⟩, ⟨areaIndex (2,4,8),true,(81827/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 42,[548, 7, 14],⟨areaIndex (0,7,9),false,(7177/31250)⟩⟩, .regular ⟨.polynomial 42,[549, 8, 586],⟨areaIndex (4,7,9),false,(365823/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 581, 43],⟨areaIndex (1,2,3),true,(36683/100000)⟩⟩, .regular ⟨.polynomial 44,[11, 45, 47],⟨areaIndex (1,2,4),true,(493027/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[563, 561, 21],⟨areaIndex (3,4,5),true,(279619/1000000)⟩⟩, .regular ⟨.polynomial 8,[40, 57, 7, 587, 551],⟨areaIndex (0,2,9),true,(25883/250000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 575, 588, 577, 553],⟨areaIndex (2,5,9),true,(29753/200000)⟩⟩, .regular ⟨.polynomial 47,[579, 0, 576, 10, 27],⟨areaIndex (2,4,9),true,(119373/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 3, 588, 580, 28],⟨areaIndex (1,3,4),true,(128719/500000)⟩⟩, .regular ⟨.polynomial 70,[599, 20, 597, 12, 559],⟨areaIndex (4,5,8),true,(93693/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[12, 15, 598, 54, 19],⟨areaIndex (2,4,8),true,(164303/1000000)⟩⟩, .regular ⟨.polynomial 51,[599, 25, 11, 16, 20],⟨areaIndex (4,8,9),true,(18007/100000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(18007/100000)⟩, ⟨areaIndex (2,4,8),true,(164303/1000000)⟩, ⟨areaIndex (4,5,8),true,(93693/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(128719/500000)⟩, ⟨areaIndex (2,4,9),true,(119373/1000000)⟩, ⟨areaIndex (2,5,9),true,(29753/200000)⟩,
   ⟨areaIndex (0,2,9),true,(25883/250000)⟩, ⟨areaIndex (3,4,5),true,(279619/1000000)⟩, ⟨areaIndex (1,2,4),true,(493027/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(36683/100000)⟩, ⟨areaIndex (4,7,9),false,(365823/1000000)⟩, ⟨areaIndex (0,7,9),false,(7177/31250)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 52,[608, 15, 602, 33, 556],⟨areaIndex (0,2,5),true,(57757/500000)⟩⟩, .regular ⟨.polynomial 53,[0, 570, 599, 584, 32],⟨areaIndex (0,3,5),true,(117007/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 577, 599, 58, 12],⟨areaIndex (0,2,7),true,(146319/1000000)⟩⟩, .regular ⟨.polynomial 62,[36, 603, 38, 49, 19, 605, 565],⟨areaIndex (1,5,8),true,(283421/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 10, 580, 16, 5, 601, 28],⟨areaIndex (2,4,7),true,(158067/1000000)⟩⟩, .regular ⟨.polynomial 56,[8, 582, 33, 38, 596, 20, 37],⟨areaIndex (1,4,7),true,(49061/250000)⟩⟩,
   .regular ⟨.polynomial 75,[56, 581, 36, 3, 19, 582, 30],⟨areaIndex (2,3,7),true,(67353/500000)⟩⟩, .regular ⟨.polynomial 22,[53, 576, 595, 5, 607, 599, 560],⟨areaIndex (0,1,8),true,(281193/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[54, 35, 20, 599, 53, 36, 563],⟨areaIndex (0,3,7),true,(101149/500000)⟩⟩, .regular ⟨.polynomial 27,[13, 27, 21, 585, 15, 26, 571],⟨areaIndex (7,8,9),true,(12199/100000)⟩⟩,
   .regular ⟨.polynomial 57,[57, 36, 18, 607, 56, 585, 572],⟨areaIndex (1,7,9),true,(128657/1000000)⟩⟩, .regular ⟨.polynomial 73,[57, 573, 19],⟨areaIndex (0,1,2),true,(1939/20000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(1939/20000)⟩, ⟨areaIndex (1,7,9),true,(128657/1000000)⟩, ⟨areaIndex (7,8,9),true,(12199/100000)⟩,
   ⟨areaIndex (0,3,7),true,(101149/500000)⟩, ⟨areaIndex (0,1,8),true,(281193/1000000)⟩, ⟨areaIndex (2,3,7),true,(67353/500000)⟩,
   ⟨areaIndex (1,4,7),true,(49061/250000)⟩, ⟨areaIndex (2,4,7),true,(158067/1000000)⟩, ⟨areaIndex (1,5,8),true,(283421/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(146319/1000000)⟩, ⟨areaIndex (0,3,5),true,(117007/1000000)⟩, ⟨areaIndex (0,2,5),true,(57757/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 28,[4, 612, 600],⟨areaIndex (0,1,4),true,(467193/1000000)⟩⟩, .regular ⟨.polynomial 65,[10, 32, 8],⟨areaIndex (0,2,4),true,(45173/62500)⟩⟩,
   .regular ⟨.polynomial 58,[11, 32, 590],⟨areaIndex (0,2,8),true,(226237/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 612, 42],⟨areaIndex (0,3,9),true,(29179/62500)⟩⟩,
   .regular ⟨.polynomial 32,[36, 607, 9],⟨areaIndex (1,2,3),true,(73551/200000)⟩⟩, .regular ⟨.polynomial 33,[37, 11, 12],⟨areaIndex (1,2,4),true,(12359/25000)⟩⟩,
   .regular ⟨.polynomial 60,[609, 7, 45],⟨areaIndex (1,3,9),true,(393223/1000000)⟩⟩, .regular ⟨.polynomial 72,[590, 588, 21],⟨areaIndex (3,4,5),true,(279693/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0],⟨areaIndex (2,3,5),false,(720307/1000000)⟩⟩, .regular ⟨.polynomial 76,[36],⟨areaIndex (2,3,4),false,(293963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[586, 610, 622, 14, 6, 3, 592],⟨areaIndex (3,8,9),true,(90699/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[585, 24, 623, 8, 586, 1],⟨areaIndex (2,3,8),false,(445141/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(445141/1000000)⟩, ⟨areaIndex (3,8,9),true,(90699/500000)⟩, ⟨areaIndex (2,3,4),false,(293963/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(720307/1000000)⟩, ⟨areaIndex (3,4,5),true,(279693/1000000)⟩, ⟨areaIndex (1,3,9),true,(393223/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(12359/25000)⟩, ⟨areaIndex (1,2,3),true,(73551/200000)⟩, ⟨areaIndex (0,3,9),true,(29179/62500)⟩,
   ⟨areaIndex (0,2,8),true,(226237/500000)⟩, ⟨areaIndex (0,2,4),true,(45173/62500)⟩, ⟨areaIndex (0,1,4),true,(467193/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,2,4, true⟩,[586, 25, 624, 9, 586],⟨areaIndex (2,4,8),false,(317783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[587, 26, 625, 10, 627, 40],⟨areaIndex (4,5,8),true,(93763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[51, 602, 44, 23, 10, 607, 3],⟨areaIndex (3,7,9),true,(86087/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[52, 603, 45, 24, 39, 31, 27],⟨areaIndex (4,7,9),true,(28749/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, true⟩,[49, 45, 46, 628, 588, 39],⟨areaIndex (0,8,9),false,(600887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[50, 46, 47, 629, 15, 24],⟨areaIndex (2,4,8),true,(82379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[51, 47, 48, 630, 42, 2],⟨areaIndex (4,8,9),true,(18021/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 21, 628, 49, 19, 47, 625],⟨areaIndex (1,2,7),true,(1407/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[589, 5, 21, 623, 620, 603, 1],⟨areaIndex (4,7,8),true,(5317/50000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(5317/50000)⟩, ⟨areaIndex (1,2,7),true,(1407/10000)⟩, ⟨areaIndex (4,8,9),true,(18021/100000)⟩,
   ⟨areaIndex (2,4,8),true,(82379/500000)⟩, ⟨areaIndex (0,8,9),false,(600887/1000000)⟩, ⟨areaIndex (4,7,9),true,(28749/125000)⟩,
   ⟨areaIndex (3,7,9),true,(86087/500000)⟩, ⟨areaIndex (4,5,8),true,(93763/1000000)⟩, ⟨areaIndex (2,4,8),false,(317783/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(1939/20000)⟩, ⟨areaIndex (0,1,4),true,(467193/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(281193/1000000)⟩, ⟨areaIndex (0,3,9),true,(29179/62500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(740541/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(73551/200000)⟩,
   ⟨areaIndex (1,2,4),true,(12359/25000)⟩, ⟨areaIndex (1,2,7),true,(1407/10000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(283421/1000000)⟩, ⟨areaIndex (2,3,4),false,(293963/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(720307/1000000)⟩, ⟨areaIndex (2,3,8),false,(445141/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(158067/1000000)⟩, ⟨areaIndex (2,4,8),true,(82379/500000)⟩, ⟨areaIndex (2,4,8),false,(317783/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(86087/500000)⟩, ⟨areaIndex (4,5,8),true,(93763/1000000)⟩, ⟨areaIndex (4,7,8),true,(5317/50000)⟩]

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
  have hsub : exported.all (state48.contains) = true := by decide +kernel
  intro e he
  exact hb49 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmmpStage0
