module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpmmpHL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphlStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15027/125000),(36963/62500)), ((21603/200000),(78551/200000)), ((11671/20000),(881577/1000000)), ((303819/500000),(907/1000)), ((21603/200000),(78551/200000)), ((607607/1000000),(490603/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((84007/200000),(684453/1000000)), ((6663/31250),(481953/1000000)), ((150123/250000),(907/1000)), ((50589/100000),(421823/500000)), ((741283/1000000),(1)), ((15027/125000),(51049/100000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(402991176851/500000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,5),false,(292282665523/500000000000)⟩,
   ⟨areaIndex (2,3,8),false,(177425592629/500000000000)⟩, ⟨areaIndex (2,3,4),false,(169552049/200000000)⟩, ⟨areaIndex (1,5,9),false,(46518080563/50000000000)⟩,
   ⟨areaIndex (1,3,9),false,(4386247039/6250000000)⟩, ⟨areaIndex (1,3,5),false,(97319063891/100000000000)⟩, ⟨areaIndex (1,2,4),false,(386781/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(109973/125000)⟩, ⟨areaIndex (0,3,9),false,(24587/31250)⟩,
   ⟨areaIndex (0,2,4),false,(51425798403/62500000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(103862455609/250000000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(207737/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(121522069693/200000000000)⟩, ⟨areaIndex (1,3,4),true,(121449/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(73144245787/500000000000)⟩, ⟨areaIndex (0,4,7),true,(36689144509/200000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(5594901417/20000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21603/200000)⟩, ⟨areaIndex (0,1,3),true,(17286488733/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (402991176851/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (292282665523/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (177425592629/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169552049/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (46518080563/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (4386247039/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (97319063891/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (386781/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (109973/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (24587/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (51425798403/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (103862455609/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (207737/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (121522069693/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (121449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (73144245787/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (36689144509/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (5594901417/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21603/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17286488733/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 9 1 3 4 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 0 5 7 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 4 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 1 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 9 2 4 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 8 2 3 5 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 8 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,5,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((109973/125000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,3,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,4,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 3 2 4 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 4 0 3 5 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 5 1 3 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,3,4,7)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,2,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[51, 47, 31],⟨areaIndex (0,2,4),true,(73889/200000)⟩⟩, .regular ⟨.polynomial 1,[50, 47, 23],⟨areaIndex (0,3,4),true,(5192/15625)⟩⟩,
   .regular ⟨.polynomial 2,[49, 46, 17],⟨areaIndex (0,4,9),true,(73889/200000)⟩⟩, .regular ⟨.polynomial 3,[38, 33, 37, 34, 5],⟨areaIndex (2,3,7),true,(35301/200000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 24, 53, 33, 7],⟨areaIndex (0,5,8),true,(36609/250000)⟩⟩, .regular ⟨.polynomial 5,[46, 49, 28, 57, 44, 2, 16],⟨areaIndex (1,4,7),true,(5937/40000)⟩⟩,
   .regular ⟨.polynomial 6,[19, 62, 50, 46, 51, 45, 12],⟨areaIndex (0,5,7),true,(140397/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 46, 37, 48, 38, 47, 16],⟨areaIndex (4,5,7),true,(40037/200000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 46, 35, 48, 37, 47, 17],⟨areaIndex (5,7,8),true,(131273/1000000)⟩⟩, .regular ⟨.polynomial 9,[65, 40, 48, 8, 62, 44, 17],⟨areaIndex (0,3,7),true,(14393/125000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 43, 40, 31, 41, 29, 12],⟨areaIndex (3,7,9),true,(120621/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 25, 39, 33, 44, 27, 11],⟨areaIndex (2,4,8),true,(61501/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(61501/500000)⟩, ⟨areaIndex (3,7,9),true,(120621/1000000)⟩, ⟨areaIndex (0,3,7),true,(14393/125000)⟩,
   ⟨areaIndex (5,7,8),true,(131273/1000000)⟩, ⟨areaIndex (4,5,7),true,(40037/200000)⟩, ⟨areaIndex (0,5,7),true,(140397/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(5937/40000)⟩, ⟨areaIndex (0,5,8),true,(36609/250000)⟩, ⟨areaIndex (2,3,7),true,(35301/200000)⟩,
   ⟨areaIndex (0,4,9),true,(73889/200000)⟩, ⟨areaIndex (0,3,4),true,(5192/15625)⟩, ⟨areaIndex (0,2,4),true,(73889/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[36, 37, 44, 29, 46, 26, 16],⟨areaIndex (5,8,9),true,(116941/1000000)⟩⟩, .regular ⟨.polynomial 13,[62, 8, 33],⟨areaIndex (0,3,5),true,(83109/250000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 58, 3],⟨areaIndex (0,3,9),true,(65753/200000)⟩⟩, .regular ⟨.polynomial 15,[8, 59, 28],⟨areaIndex (0,5,9),true,(326397/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 55, 12],⟨areaIndex (1,2,3),true,(72501/200000)⟩⟩, .regular ⟨.polynomial 17,[60, 11, 48],⟨areaIndex (1,2,4),true,(13377/40000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 54, 7],⟨areaIndex (1,3,9),true,(306621/1000000)⟩⟩, .regular ⟨.polynomial 19,[50, 49, 11],⟨areaIndex (2,4,5),true,(77237/200000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 38, 11],⟨areaIndex (3,5,7),true,(317273/1000000)⟩⟩, .regular ⟨.polynomial 21,[41, 38, 8],⟨areaIndex (3,5,9),true,(302941/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[46],⟨areaIndex (3,5,9),false,(24587/31250)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(72501/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(72501/200000)⟩, ⟨areaIndex (3,5,9),false,(24587/31250)⟩, ⟨areaIndex (3,5,9),true,(302941/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(317273/1000000)⟩, ⟨areaIndex (2,4,5),true,(77237/200000)⟩, ⟨areaIndex (1,3,9),true,(306621/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(13377/40000)⟩, ⟨areaIndex (1,2,3),true,(72501/200000)⟩, ⟨areaIndex (0,5,9),true,(326397/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(65753/200000)⟩, ⟨areaIndex (0,3,5),true,(83109/250000)⟩, ⟨areaIndex (5,8,9),true,(116941/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[59],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 25,[61],⟨areaIndex (2,4,5),false,(584551/1000000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,3,4),false,(122763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[40, 59, 75, 79, 13, 61, 49],⟨areaIndex (3,7,9),true,(14067/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[40, 0, 73, 19, 86, 12, 71],⟨areaIndex (1,2,7),true,(15607/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, true⟩,[39, 26, 69, 0, 12, 71],⟨areaIndex (1,4,7),true,(77031/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, true⟩,[40, 27, 70, 1, 7, 71],⟨areaIndex (1,5,7),true,(157891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[40, 63, 1, 2, 13, 65, 53],⟨areaIndex (3,7,9),true,(148703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[39, 0, 69, 72, 87, 19, 17],⟨areaIndex (0,5,7),true,(77829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[39, 47, 70, 2, 71, 50, 48],⟨areaIndex (4,7,8),true,(104469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 27, 65, 66, 70, 69],⟨areaIndex (2,3,7),true,(176509/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(176509/1000000)⟩, ⟨areaIndex (4,7,8),true,(104469/1000000)⟩, ⟨areaIndex (0,5,7),true,(77829/500000)⟩,
   ⟨areaIndex (3,7,9),true,(148703/1000000)⟩, ⟨areaIndex (1,5,7),true,(157891/1000000)⟩, ⟨areaIndex (1,4,7),true,(77031/500000)⟩,
   ⟨areaIndex (1,2,7),true,(15607/125000)⟩, ⟨areaIndex (3,7,9),true,(14067/100000)⟩, ⟨areaIndex (2,3,4),false,(122763/200000)⟩,
   ⟨areaIndex (2,4,5),false,(584551/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 28, 66, 67, 8, 10],⟨areaIndex (3,4,7),false,(467187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 29, 67, 68, 12, 61],⟨areaIndex (3,5,7),false,(150901/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 30, 68, 69, 71, 59, 16],⟨areaIndex (3,7,9),true,(19499/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 4, 57, 61, 25, 87, 5],⟨areaIndex (0,5,8),true,(159013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[41, 54, 57, 62, 4, 71, 66],⟨areaIndex (2,7,8),true,(10419/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[42, 55, 58, 63, 20, 33, 54],⟨areaIndex (5,7,8),true,(137417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 60, 62, 75, 70, 68],⟨areaIndex (2,8,9),true,(121657/1000000)⟩⟩, .regular ⟨.polynomial 26,[2, 61],⟨areaIndex (2,3,5),true,(17601/25000)⟩⟩,
   .regular ⟨.polynomial 27,[93, 4, 64],⟨areaIndex (0,3,5),true,(345013/1000000)⟩⟩, .regular ⟨.polynomial 28,[84, 81, 6],⟨areaIndex (1,3,9),true,(42749/125000)⟩⟩,
   .regular ⟨.polynomial 29,[68, 64, 11],⟨areaIndex (3,4,7),true,(290469/1000000)⟩⟩, .regular ⟨.polynomial 3,[82, 77, 3, 78, 20],⟨areaIndex (2,3,7),true,(89053/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(89053/500000)⟩, ⟨areaIndex (3,4,7),true,(290469/1000000)⟩, ⟨areaIndex (1,3,9),true,(42749/125000)⟩,
   ⟨areaIndex (0,3,5),true,(345013/1000000)⟩, ⟨areaIndex (2,3,5),true,(17601/25000)⟩, ⟨areaIndex (2,8,9),true,(121657/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(137417/1000000)⟩, ⟨areaIndex (2,7,8),true,(10419/100000)⟩, ⟨areaIndex (0,5,8),true,(159013/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(19499/125000)⟩, ⟨areaIndex (3,5,7),false,(150901/250000)⟩, ⟨areaIndex (3,4,7),false,(467187/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[83, 76, 81, 28, 23],⟨areaIndex (2,4,9),true,(167393/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 26, 82, 73, 5],⟨areaIndex (3,4,9),false,(673671/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[30, 89, 80, 91, 81, 90, 59],⟨areaIndex (4,5,7),true,(53637/250000)⟩⟩, .regular ⟨.polynomial 32,[82, 5, 77, 92, 2, 90, 60],⟨areaIndex (4,7,9),true,(74817/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 40, 72, 51, 101, 32, 24],⟨areaIndex (0,5,8),true,(183623/1000000)⟩⟩, .regular ⟨.polynomial 34,[94, 83, 6, 29, 92, 33, 28],⟨areaIndex (1,4,7),true,(43591/200000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 68, 82, 76, 87, 70, 31],⟨areaIndex (2,4,8),true,(12719/100000)⟩⟩, .regular ⟨.polynomial 13,[104, 2, 75],⟨areaIndex (0,3,5),true,(369623/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[26, 95, 8],⟨areaIndex (1,2,3),true,(197981/500000)⟩⟩, .regular ⟨.polynomial 17,[27, 3, 88],⟨areaIndex (1,2,4),true,(435811/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[99, 97, 21],⟨areaIndex (1,4,7),true,(116529/500000)⟩⟩, .regular ⟨.polynomial 19,[90, 89, 8],⟨areaIndex (2,4,5),true,(100137/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(100137/250000)⟩, ⟨areaIndex (1,4,7),true,(116529/500000)⟩, ⟨areaIndex (1,2,4),true,(435811/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(197981/500000)⟩, ⟨areaIndex (0,3,5),true,(369623/1000000)⟩, ⟨areaIndex (2,4,8),true,(12719/100000)⟩,
   ⟨areaIndex (1,4,7),true,(43591/200000)⟩, ⟨areaIndex (0,5,8),true,(183623/1000000)⟩, ⟨areaIndex (4,7,9),true,(74817/500000)⟩,
   ⟨areaIndex (4,5,7),true,(53637/250000)⟩, ⟨areaIndex (3,4,9),false,(673671/1000000)⟩, ⟨areaIndex (2,4,9),true,(167393/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (1,2,5),true,(197981/500000)⟩⟩, .regular ⟨.polynomial 24,[17],⟨areaIndex (3,4,5),false,(7399/25000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(149863/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[73, 11, 107, 110, 120, 5, 105],⟨areaIndex (1,2,7),true,(129237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[73, 16, 103, 0, 119, 63, 62],⟨areaIndex (0,4,7),true,(46203/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[38, 14, 95, 96, 7, 4],⟨areaIndex (1,2,7),true,(33083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[39, 15, 96, 97, 3, 4],⟨areaIndex (3,4,7),false,(455797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[17, 81, 84, 89, 19, 98, 93],⟨areaIndex (2,7,8),true,(26187/250000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 86],⟨areaIndex (2,3,5),true,(352299/500000)⟩⟩, .regular ⟨.polynomial 0,[120, 4, 100],⟨areaIndex (0,2,4),true,(92703/250000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 11, 101],⟨areaIndex (1,2,4),true,(45839/100000)⟩⟩, .regular ⟨.polynomial 37,[0, 101, 10, 102, 44],⟨areaIndex (1,2,7),true,(33981/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(33981/250000)⟩, ⟨areaIndex (1,2,4),true,(45839/100000)⟩, ⟨areaIndex (0,2,4),true,(92703/250000)⟩,
   ⟨areaIndex (2,3,5),true,(352299/500000)⟩, ⟨areaIndex (2,7,8),true,(26187/250000)⟩, ⟨areaIndex (3,4,7),false,(455797/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(33083/250000)⟩, ⟨areaIndex (0,4,7),true,(46203/250000)⟩, ⟨areaIndex (1,2,7),true,(129237/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(149863/250000)⟩, ⟨areaIndex (3,4,5),false,(7399/25000)⟩, ⟨areaIndex (1,2,5),true,(197981/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 3,[107, 102, 3, 103, 45],⟨areaIndex (2,3,7),true,(35639/200000)⟩⟩, .regular ⟨.polynomial 31,[10, 50, 106, 97, 4],⟨areaIndex (3,4,9),false,(657099/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[128, 5, 18, 13, 81],⟨areaIndex (0,2,5),true,(217721/1000000)⟩⟩, .regular ⟨.polynomial 7,[15, 114, 105, 116, 106, 115, 84],⟨areaIndex (4,5,7),true,(216473/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[20, 21, 96, 6, 125, 16, 13],⟨areaIndex (0,5,8),true,(39619/200000)⟩⟩, .regular ⟨.polynomial 11,[8, 91, 105, 99, 110, 93, 54],⟨areaIndex (2,4,8),true,(15907/125000)⟩⟩,
   .regular ⟨.polynomial 13,[127, 1, 98],⟨areaIndex (0,3,5),true,(76819/200000)⟩⟩, .regular ⟨.polynomial 16,[7, 118, 6],⟨areaIndex (1,2,3),true,(407119/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 21, 111],⟨areaIndex (1,2,4),true,(230991/500000)⟩⟩, .regular ⟨.polynomial 35,[122, 120, 14],⟨areaIndex (1,4,7),true,(7639/31250)⟩⟩,
   .regular ⟨.polynomial 19,[113, 112, 6],⟨areaIndex (2,4,5),true,(402473/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (1,2,5),true,(407119/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(407119/1000000)⟩, ⟨areaIndex (2,4,5),true,(402473/1000000)⟩, ⟨areaIndex (1,4,7),true,(7639/31250)⟩,
   ⟨areaIndex (1,2,4),true,(230991/500000)⟩, ⟨areaIndex (1,2,3),true,(407119/1000000)⟩, ⟨areaIndex (0,3,5),true,(76819/200000)⟩,
   ⟨areaIndex (2,4,8),true,(15907/125000)⟩, ⟨areaIndex (0,5,8),true,(39619/200000)⟩, ⟨areaIndex (4,5,7),true,(216473/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(217721/1000000)⟩, ⟨areaIndex (3,4,9),false,(657099/1000000)⟩, ⟨areaIndex (2,3,7),true,(35639/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[15],⟨areaIndex (3,4,5),false,(147701/500000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(597527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[95, 13, 125, 14, 141, 16, 84],⟨areaIndex (0,4,7),true,(46789/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[60, 11, 117, 118, 17, 12],⟨areaIndex (0,2,7),true,(93633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[61, 12, 118, 119, 7, 4],⟨areaIndex (1,2,7),true,(13827/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[62, 13, 119, 120, 3, 4],⟨areaIndex (3,4,7),false,(113599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[16, 104, 107, 112, 17, 121, 116],⟨areaIndex (2,7,8),true,(105057/1000000)⟩⟩, .regular ⟨.polynomial 26,[0, 109],⟨areaIndex (2,3,5),true,(704907/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 5, 123],⟨areaIndex (0,2,4),true,(373789/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 11, 124],⟨areaIndex (1,2,4),true,(237859/500000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 124, 19, 125, 67],⟨areaIndex (0,2,7),true,(94107/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 125, 11, 126, 68],⟨areaIndex (1,2,7),true,(17557/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(17557/125000)⟩, ⟨areaIndex (0,2,7),true,(94107/1000000)⟩, ⟨areaIndex (1,2,4),true,(237859/500000)⟩,
   ⟨areaIndex (0,2,4),true,(373789/1000000)⟩, ⟨areaIndex (2,3,5),true,(704907/1000000)⟩, ⟨areaIndex (2,7,8),true,(105057/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(113599/250000)⟩, ⟨areaIndex (1,2,7),true,(13827/100000)⟩, ⟨areaIndex (0,2,7),true,(93633/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(46789/250000)⟩, ⟨areaIndex (2,3,4),false,(597527/1000000)⟩, ⟨areaIndex (3,4,5),false,(147701/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 3,[131, 126, 4, 127, 69],⟨areaIndex (2,3,7),true,(44561/250000)⟩⟩, .regular ⟨.polynomial 31,[11, 74, 130, 121, 5],⟨areaIndex (3,4,9),false,(327331/500000)⟩⟩,
   .regular ⟨.polynomial 38,[152, 6, 19, 14, 105],⟨areaIndex (0,2,5),true,(114021/500000)⟩⟩, .regular ⟨.polynomial 7,[16, 138, 129, 140, 130, 139, 108],⟨areaIndex (4,5,7),true,(216731/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 22, 120, 7, 149, 17, 14],⟨areaIndex (0,5,8),true,(202619/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 115, 129, 123, 134, 117, 78],⟨areaIndex (2,4,8),true,(127293/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 15, 133],⟨areaIndex (0,2,4),true,(374263/1000000)⟩⟩, .regular ⟨.polynomial 13,[152, 2, 123],⟨areaIndex (0,3,5),true,(388619/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 143, 7],⟨areaIndex (1,2,3),true,(4117/10000)⟩⟩, .regular ⟨.polynomial 17,[9, 23, 136],⟨areaIndex (1,2,4),true,(29869/62500)⟩⟩,
   .regular ⟨.polynomial 35,[147, 145, 16],⟨areaIndex (1,4,7),true,(245849/1000000)⟩⟩, .regular ⟨.polynomial 19,[138, 137, 7],⟨areaIndex (2,4,5),true,(402731/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(402731/1000000)⟩, ⟨areaIndex (1,4,7),true,(245849/1000000)⟩, ⟨areaIndex (1,2,4),true,(29869/62500)⟩,
   ⟨areaIndex (1,2,3),true,(4117/10000)⟩, ⟨areaIndex (0,3,5),true,(388619/1000000)⟩, ⟨areaIndex (0,2,4),true,(374263/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(127293/1000000)⟩, ⟨areaIndex (0,5,8),true,(202619/1000000)⟩, ⟨areaIndex (4,5,7),true,(216731/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(114021/500000)⟩, ⟨areaIndex (3,4,9),false,(327331/500000)⟩, ⟨areaIndex (2,3,7),true,(44561/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (1,2,5),true,(4117/10000)⟩⟩, .regular ⟨.polynomial 24,[17],⟨areaIndex (3,4,5),false,(295093/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(597269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[120, 14, 150, 15, 166, 8, 109],⟨areaIndex (0,4,7),true,(189083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[85, 12, 142, 143, 9, 13],⟨areaIndex (0,2,7),true,(5989/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[86, 13, 143, 144, 7, 4],⟨areaIndex (1,2,7),true,(35383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[87, 14, 144, 145, 3, 4],⟨areaIndex (3,4,7),false,(454171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[17, 129, 132, 137, 18, 146, 141],⟨areaIndex (2,7,8),true,(105109/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 134],⟨areaIndex (2,3,5),true,(704959/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 5, 148],⟨areaIndex (0,2,4),true,(377907/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 11, 149],⟨areaIndex (1,2,4),true,(480381/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 149, 20, 150, 92],⟨areaIndex (0,2,7),true,(24101/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(24101/250000)⟩, ⟨areaIndex (1,2,4),true,(480381/1000000)⟩, ⟨areaIndex (0,2,4),true,(377907/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(704959/1000000)⟩, ⟨areaIndex (2,7,8),true,(105109/1000000)⟩, ⟨areaIndex (3,4,7),false,(454171/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(35383/250000)⟩, ⟨areaIndex (0,2,7),true,(5989/62500)⟩, ⟨areaIndex (0,4,7),true,(189083/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(597269/1000000)⟩, ⟨areaIndex (3,4,5),false,(295093/1000000)⟩, ⟨areaIndex (1,2,5),true,(4117/10000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[1, 150, 11, 151, 93],⟨areaIndex (1,2,7),true,(70963/500000)⟩⟩, .regular ⟨.polynomial 3,[156, 151, 4, 152, 94],⟨areaIndex (2,3,7),true,(178253/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 99, 155, 146, 5],⟨areaIndex (3,4,9),false,(327163/500000)⟩⟩, .regular ⟨.polynomial 38,[177, 6, 19, 14, 130],⟨areaIndex (0,2,5),true,(231769/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[16, 163, 154, 165, 155, 164, 133],⟨areaIndex (4,5,7),true,(43353/200000)⟩⟩, .regular ⟨.polynomial 33,[21, 23, 145, 7, 174, 17, 14],⟨areaIndex (0,5,8),true,(25547/125000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 140, 154, 148, 159, 142, 103],⟨areaIndex (2,4,8),true,(127299/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 15, 158],⟨areaIndex (0,2,4),true,(378487/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[177, 2, 148],⟨areaIndex (0,3,5),true,(48797/125000)⟩⟩, .regular ⟨.polynomial 16,[8, 168, 7],⟨areaIndex (1,2,3),true,(413179/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 23, 161],⟨areaIndex (1,2,4),true,(19231/40000)⟩⟩, .regular ⟨.polynomial 35,[172, 170, 16],⟨areaIndex (1,4,7),true,(123037/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(123037/500000)⟩, ⟨areaIndex (1,2,4),true,(19231/40000)⟩, ⟨areaIndex (1,2,3),true,(413179/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(48797/125000)⟩, ⟨areaIndex (0,2,4),true,(378487/1000000)⟩, ⟨areaIndex (2,4,8),true,(127299/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(25547/125000)⟩, ⟨areaIndex (4,5,7),true,(43353/200000)⟩, ⟨areaIndex (0,2,5),true,(231769/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(327163/500000)⟩, ⟨areaIndex (2,3,7),true,(178253/1000000)⟩, ⟨areaIndex (1,2,7),true,(70963/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 19,[163, 162, 7],⟨areaIndex (2,4,5),true,(80553/200000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (1,2,5),true,(413179/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[17],⟨areaIndex (3,4,5),false,(295041/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(119447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[145, 14, 175, 15, 191, 8, 134],⟨areaIndex (0,4,7),true,(47531/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[110, 12, 167, 168, 9, 13],⟨areaIndex (0,2,7),true,(97089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[111, 13, 168, 169, 7, 4],⟨areaIndex (1,2,7),true,(8889/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[112, 14, 169, 170, 3, 4],⟨areaIndex (3,4,7),false,(22707/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[17, 154, 157, 162, 18, 171, 166],⟨areaIndex (2,7,8),true,(105117/1000000)⟩⟩, .regular ⟨.polynomial 26,[0, 159],⟨areaIndex (2,3,5),true,(704967/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 5, 173],⟨areaIndex (0,2,4),true,(380213/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 11, 174],⟨areaIndex (1,2,4),true,(240649/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(240649/500000)⟩, ⟨areaIndex (0,2,4),true,(380213/1000000)⟩, ⟨areaIndex (2,3,5),true,(704967/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(105117/1000000)⟩, ⟨areaIndex (3,4,7),false,(22707/50000)⟩, ⟨areaIndex (1,2,7),true,(8889/62500)⟩,
   ⟨areaIndex (0,2,7),true,(97089/1000000)⟩, ⟨areaIndex (0,4,7),true,(47531/250000)⟩, ⟨areaIndex (2,3,4),false,(119447/200000)⟩,
   ⟨areaIndex (3,4,5),false,(295041/1000000)⟩, ⟨areaIndex (1,2,5),true,(413179/1000000)⟩, ⟨areaIndex (2,4,5),true,(80553/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 39,[1, 174, 20, 175, 117],⟨areaIndex (0,2,7),true,(24341/250000)⟩⟩, .regular ⟨.polynomial 37,[1, 175, 11, 176, 118],⟨areaIndex (1,2,7),true,(35577/250000)⟩⟩,
   .regular ⟨.polynomial 3,[181, 176, 4, 177, 119],⟨areaIndex (2,3,7),true,(89127/500000)⟩⟩, .regular ⟨.polynomial 31,[11, 124, 180, 171, 5],⟨areaIndex (3,4,9),false,(654281/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[202, 6, 19, 14, 155],⟨areaIndex (0,2,5),true,(116553/500000)⟩⟩, .regular ⟨.polynomial 7,[16, 188, 179, 190, 180, 189, 158],⟨areaIndex (4,5,7),true,(21677/100000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 23, 170, 7, 199, 17, 14],⟨areaIndex (0,5,8),true,(205131/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 165, 179, 173, 184, 167, 128],⟨areaIndex (2,4,8),true,(1273/10000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 15, 183],⟨areaIndex (0,2,4),true,(47561/125000)⟩⟩, .regular ⟨.polynomial 13,[202, 2, 173],⟨areaIndex (0,3,5),true,(391131/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 193, 7],⟨areaIndex (1,2,3),true,(206781/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 23, 186],⟨areaIndex (1,2,4),true,(240691/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(240691/500000)⟩, ⟨areaIndex (1,2,3),true,(206781/500000)⟩, ⟨areaIndex (0,3,5),true,(391131/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(47561/125000)⟩, ⟨areaIndex (2,4,8),true,(1273/10000)⟩, ⟨areaIndex (0,5,8),true,(205131/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(21677/100000)⟩, ⟨areaIndex (0,2,5),true,(116553/500000)⟩, ⟨areaIndex (3,4,9),false,(654281/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(89127/500000)⟩, ⟨areaIndex (1,2,7),true,(35577/250000)⟩, ⟨areaIndex (0,2,7),true,(24341/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[197, 195, 16],⟨areaIndex (1,4,7),true,(49221/200000)⟩⟩, .regular ⟨.polynomial 19,[188, 187, 7],⟨areaIndex (2,4,5),true,(40277/100000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (1,2,5),true,(206781/500000)⟩⟩, .regular ⟨.polynomial 24,[17],⟨areaIndex (3,4,5),false,(295033/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(59723/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[170, 14, 200, 15, 216, 8, 159],⟨areaIndex (0,4,7),true,(47629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[135, 12, 192, 193, 9, 13],⟨areaIndex (0,2,7),true,(4881/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[136, 13, 193, 194, 7, 4],⟨areaIndex (1,2,7),true,(71191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[137, 14, 194, 195, 3, 4],⟨areaIndex (3,4,7),false,(90827/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[17, 179, 182, 187, 18, 196, 191],⟨areaIndex (2,7,8),true,(52559/500000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 184],⟨areaIndex (2,3,5),true,(88121/125000)⟩⟩, .regular ⟨.polynomial 0,[4, 5, 198],⟨areaIndex (0,2,4),true,(23821/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(23821/62500)⟩, ⟨areaIndex (2,3,5),true,(88121/125000)⟩, ⟨areaIndex (2,7,8),true,(52559/500000)⟩,
   ⟨areaIndex (3,4,7),false,(90827/200000)⟩, ⟨areaIndex (1,2,7),true,(71191/500000)⟩, ⟨areaIndex (0,2,7),true,(4881/50000)⟩,
   ⟨areaIndex (0,4,7),true,(47629/250000)⟩, ⟨areaIndex (2,3,4),false,(59723/100000)⟩, ⟨areaIndex (3,4,5),false,(295033/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(206781/500000)⟩, ⟨areaIndex (2,4,5),true,(40277/100000)⟩, ⟨areaIndex (1,4,7),true,(49221/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[4, 11, 199],⟨areaIndex (1,2,4),true,(481487/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 199, 20, 200, 142],⟨areaIndex (0,2,7),true,(97723/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 200, 11, 201, 143],⟨areaIndex (1,2,7),true,(142399/1000000)⟩⟩, .regular ⟨.polynomial 38,[225, 4, 17, 12, 178],⟨areaIndex (0,2,5),true,(233581/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 211, 202, 213, 203, 212, 181],⟨areaIndex (4,5,7),true,(216771/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 21, 193, 5, 222, 15, 12],⟨areaIndex (0,5,8),true,(102719/500000)⟩⟩,
   .regular ⟨.polynomial 12,[198, 131, 16, 191, 7, 188, 13],⟨areaIndex (5,8,9),true,(2393/12500)⟩⟩, .regular ⟨.polynomial 40,[5, 13, 206],⟨areaIndex (0,2,4),true,(381239/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[225, 2, 196],⟨areaIndex (0,3,5),true,(195719/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 216, 30],⟨areaIndex (1,2,3),true,(413653/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 21, 209],⟨areaIndex (1,2,4),true,(15047/31250)⟩⟩, .regular ⟨.polynomial 35,[220, 218, 14],⟨areaIndex (1,4,7),true,(24611/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(24611/100000)⟩, ⟨areaIndex (1,2,4),true,(15047/31250)⟩, ⟨areaIndex (1,2,3),true,(413653/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(195719/500000)⟩, ⟨areaIndex (0,2,4),true,(381239/1000000)⟩, ⟨areaIndex (5,8,9),true,(2393/12500)⟩,
   ⟨areaIndex (0,5,8),true,(102719/500000)⟩, ⟨areaIndex (4,5,7),true,(216771/1000000)⟩, ⟨areaIndex (0,2,5),true,(233581/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(142399/1000000)⟩, ⟨areaIndex (0,2,7),true,(97723/1000000)⟩, ⟨areaIndex (1,2,4),true,(481487/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[211, 210, 7],⟨areaIndex (2,4,5),true,(402771/1000000)⟩⟩, .regular ⟨.polynomial 21,[201, 198, 6],⟨areaIndex (3,5,9),true,(2359/6250)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (1,2,5),true,(413653/1000000)⟩⟩, .regular ⟨.polynomial 24,[16],⟨areaIndex (3,4,5),false,(36879/125000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(597229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[194, 38, 224, 14, 240, 9, 183],⟨areaIndex (0,4,7),true,(95323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[159, 13, 216, 217, 10, 14],⟨areaIndex (0,2,7),true,(19563/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[160, 14, 217, 218, 8, 4],⟨areaIndex (1,2,7),true,(8901/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[161, 15, 218, 219, 3, 4],⟨areaIndex (3,4,7),false,(227067/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[162, 16, 219, 220, 222, 210, 7],⟨areaIndex (3,7,9),true,(33569/200000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 4, 221],⟨areaIndex (0,2,4),true,(381461/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 11, 222],⟨areaIndex (1,2,4),true,(240763/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(240763/500000)⟩, ⟨areaIndex (0,2,4),true,(381461/1000000)⟩, ⟨areaIndex (3,7,9),true,(33569/200000)⟩,
   ⟨areaIndex (3,4,7),false,(227067/500000)⟩, ⟨areaIndex (1,2,7),true,(8901/62500)⟩, ⟨areaIndex (0,2,7),true,(19563/200000)⟩,
   ⟨areaIndex (0,4,7),true,(95323/500000)⟩, ⟨areaIndex (2,3,4),false,(597229/1000000)⟩, ⟨areaIndex (3,4,5),false,(36879/125000)⟩,
   ⟨areaIndex (1,2,5),true,(413653/1000000)⟩, ⟨areaIndex (3,5,9),true,(2359/6250)⟩, ⟨areaIndex (2,4,5),true,(402771/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[231, 228, 2],⟨areaIndex (1,3,9),true,(70769/200000)⟩⟩, .regular ⟨.polynomial 39,[2, 223, 21, 224, 166],⟨areaIndex (0,2,7),true,(97851/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 224, 11, 225, 167],⟨areaIndex (1,2,7),true,(142419/1000000)⟩⟩, .regular ⟨.polynomial 38,[249, 28, 18, 12, 202],⟨areaIndex (0,2,5),true,(58437/250000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 44, 216, 5, 245, 15, 11],⟨areaIndex (0,5,8),true,(41111/200000)⟩⟩, .regular ⟨.polynomial 40,[3, 11, 228],⟨areaIndex (0,2,4),true,(381497/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[247, 1, 218],⟨areaIndex (0,3,5),true,(78311/200000)⟩⟩, .regular ⟨.polynomial 16,[4, 238, 52],⟨areaIndex (1,2,3),true,(413673/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 20, 231],⟨areaIndex (1,2,4),true,(481529/1000000)⟩⟩, .regular ⟨.polynomial 35,[242, 240, 12],⟨areaIndex (1,4,7),true,(246111/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (1,2,5),true,(413673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[212, 56, 242, 8, 258, 5, 201],⟨areaIndex (0,4,7),true,(190687/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(190687/1000000)⟩, ⟨areaIndex (1,2,5),true,(413673/1000000)⟩, ⟨areaIndex (1,4,7),true,(246111/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(481529/1000000)⟩, ⟨areaIndex (1,2,3),true,(413673/1000000)⟩, ⟨areaIndex (0,3,5),true,(78311/200000)⟩,
   ⟨areaIndex (0,2,4),true,(381497/1000000)⟩, ⟨areaIndex (0,5,8),true,(41111/200000)⟩, ⟨areaIndex (0,2,5),true,(58437/250000)⟩,
   ⟨areaIndex (1,2,7),true,(142419/1000000)⟩, ⟨areaIndex (0,2,7),true,(97851/1000000)⟩, ⟨areaIndex (1,3,9),true,(70769/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[177, 31, 234, 235, 6, 8],⟨areaIndex (0,2,7),true,(97883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[178, 32, 235, 236, 4, 2],⟨areaIndex (1,2,7),true,(142423/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 2, 237],⟨areaIndex (0,2,4),true,(38157/100000)⟩⟩, .regular ⟨.polynomial 36,[1, 5, 238],⟨areaIndex (1,2,4),true,(240767/500000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 238, 12, 239, 181],⟨areaIndex (0,2,7),true,(48947/500000)⟩⟩, .regular ⟨.polynomial 37,[1, 239, 6, 240, 182],⟨areaIndex (1,2,7),true,(17803/125000)⟩⟩,
   .regular ⟨.polynomial 38,[264, 43, 11, 7, 217],⟨areaIndex (0,2,5),true,(46761/200000)⟩⟩, .regular ⟨.polynomial 33,[12, 59, 231, 4, 260, 30, 26],⟨areaIndex (0,5,8),true,(205597/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 8, 243],⟨areaIndex (0,2,4),true,(381581/1000000)⟩⟩, .regular ⟨.polynomial 13,[262, 1, 233],⟨areaIndex (0,3,5),true,(391597/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 253, 67],⟨areaIndex (1,2,3),true,(206839/500000)⟩⟩, .regular ⟨.polynomial 17,[5, 13, 246],⟨areaIndex (1,2,4),true,(96307/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(96307/200000)⟩, ⟨areaIndex (1,2,3),true,(206839/500000)⟩, ⟨areaIndex (0,3,5),true,(391597/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(381581/1000000)⟩, ⟨areaIndex (0,5,8),true,(205597/1000000)⟩, ⟨areaIndex (0,2,5),true,(46761/200000)⟩,
   ⟨areaIndex (1,2,7),true,(17803/125000)⟩, ⟨areaIndex (0,2,7),true,(48947/500000)⟩, ⟨areaIndex (1,2,4),true,(240767/500000)⟩,
   ⟨areaIndex (0,2,4),true,(38157/100000)⟩, ⟨areaIndex (1,2,7),true,(142423/1000000)⟩, ⟨areaIndex (0,2,7),true,(97883/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 23,[1],⟨areaIndex (1,2,5),true,(206839/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[226, 70, 256, 7, 272, 4, 215],⟨areaIndex (0,4,7),true,(1907/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[191, 45, 248, 249, 5, 7],⟨areaIndex (0,2,7),true,(19581/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[192, 46, 249, 250, 3, 2],⟨areaIndex (1,2,7),true,(5697/40000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 2, 251],⟨areaIndex (0,2,4),true,(76321/200000)⟩⟩, .regular ⟨.polynomial 36,[1, 19, 252],⟨areaIndex (1,2,4),true,(7524/15625)⟩⟩,
   .regular ⟨.polynomial 33,[8, 70, 242, 1, 271, 41, 37],⟨areaIndex (0,5,8),true,(205611/1000000)⟩⟩, .regular ⟨.polynomial 13,[272, 0, 243],⟨areaIndex (0,3,5),true,(391611/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(391611/1000000)⟩, ⟨areaIndex (0,5,8),true,(205611/1000000)⟩, ⟨areaIndex (1,2,4),true,(7524/15625)⟩,
   ⟨areaIndex (0,2,4),true,(76321/200000)⟩, ⟨areaIndex (1,2,7),true,(5697/40000)⟩, ⟨areaIndex (0,2,7),true,(19581/200000)⟩,
   ⟨areaIndex (0,4,7),true,(1907/10000)⟩, ⟨areaIndex (1,2,5),true,(206839/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(391611/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(7524/15625)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(70769/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(402771/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphlStage1
