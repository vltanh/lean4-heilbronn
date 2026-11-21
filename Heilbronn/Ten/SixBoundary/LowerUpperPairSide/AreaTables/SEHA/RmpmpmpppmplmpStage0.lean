module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmpmpppmpLmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmplmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((2033/15625),(477467/1000000)), ((8289/50000),(201211/500000)), ((587459/1000000),(176057/200000)), ((649713/1000000),(907/1000)), ((32989/125000),(123409/250000)), ((163473/250000),(1)), ((388031/1000000),(168177/250000)), ((1627/12500),(134957/500000)), ((19419/40000),(438819/500000)), ((201859/500000),(380721/500000)), ((107659/1000000),(95863/250000)), ((403031/1000000),(811603/1000000)), ((797803/1000000),(1)), ((130157/1000000),(1407/2500))]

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
   Bracket.fact (0,6,8) true, Bracket.fact (1,4,7) false, Bracket.fact (1,6,8) true,
   Bracket.fact (2,6,7) false, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (6,7,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (2,4,6) true, Bracket.fact (6,7,9) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (1,6,7) true,
   Bracket.fact (3,6,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,6),false,(7677540469/15625000000)⟩, ⟨areaIndex (3,7,9),false,(15988205783/40000000000)⟩, ⟨areaIndex (3,5,9),false,(795647321/1000000000)⟩,
   ⟨areaIndex (2,4,5),false,(156864578023/250000000000)⟩, ⟨areaIndex (2,3,9),false,(320479588063/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(945366313/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(705998129/1000000000)⟩, ⟨areaIndex (1,4,5),false,(123409/250000)⟩, ⟨areaIndex (1,3,5),false,(49229123/50000000)⟩,
   ⟨areaIndex (1,2,6),false,(19285490257/100000000000)⟩, ⟨areaIndex (1,2,4),false,(142901/200000)⟩, ⟨areaIndex (1,2,3),false,(129611207/200000000)⟩,
   ⟨areaIndex (0,4,9),false,(21746903099/25000000000)⟩, ⟨areaIndex (0,4,6),false,(4571624601/7812500000)⟩, ⟨areaIndex (0,3,6),false,(159064321341/250000000000)⟩,
   ⟨areaIndex (0,3,5),false,(13592/15625)⟩, ⟨areaIndex (0,2,6),false,(105296493433/500000000000)⟩, ⟨areaIndex (0,2,5),false,(299120843/390625000)⟩,
   ⟨areaIndex (0,2,4),false,(3242098927/3906250000)⟩, ⟨areaIndex (0,2,3),false,(171115691381/200000000000)⟩, ⟨areaIndex (0,1,4),false,(222986837469/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(325160264463/500000000000)⟩, ⟨areaIndex (0,1,2),false,(68230511767/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,7),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,6),true,(347/500)⟩, ⟨areaIndex (3,4,6),true,(7674066841/25000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(370925881737/1000000000000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(257423451/500000000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(279/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(77625012003/250000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(2713113147/25000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (7677540469/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (15988205783/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (795647321/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (156864578023/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (320479588063/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (945366313/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (705998129/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (123409/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (49229123/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,6) true false
      [((1),[2, 7]), ((-1),[1, 7])] (19285490257/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (142901/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (129611207/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (21746903099/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,6) false false
      [((-1),[4, 7]), ((1),[0, 4]), ((1),[6]), ((-1),[0, 6])] (4571624601/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,6) false false
      [((-1),[7]), ((1),[0]), ((1),[3, 6]), ((-1),[0, 6])] (159064321341/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (13592/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,6) true false
      [((1),[2, 7]), ((-1),[0, 2]), ((1),[0, 6])] (105296493433/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (299120843/390625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (3242098927/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (171115691381/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (222986837469/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (325160264463/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (68230511767/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (7674066841/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (370925881737/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (257423451/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (77625012003/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (2713113147/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,3) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,2,3) 6

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,5,6⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,5,6⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,5,6,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨6,0,2,3,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,0,1,2,4⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 2 1 3 4 6

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 2 1 3 5 6

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 1 2 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 0 2 6 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 5 6 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 8 0 2 4 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 4 0 1 3 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 0 3 6 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 6 0 1 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 5 2 4 6 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 3 7 0 2 4 6

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 8 1 3 5 6

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 6 0 1 4 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 5 8 0 2 3 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 9 0 2 4 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,1,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,1,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,2,5,6)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,2,6,7)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,6,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,3,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,6,7)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,3,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,6,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,2,3,6)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,2,4,6)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,2,5,6)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,3,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (3,4,6,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (5,6,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,6,7)]), ((1),[(3,6,7)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,6,8)]), ((1),[(4,6,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,2,8) 6

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,3,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,3,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,3,6) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (0,5,7) 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (1,2,4) 6

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,2,7) 6

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,3,8) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,5,7) 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,3,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,3,8) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (2,5,7) 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (3,4,6) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (3,6,8) 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (5,6,7) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨2,0,3,6,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨2,0,4,6,8⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨3,0,4,6,7⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 0 2 1 3 6 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 1 4 2 5 7 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 1 6 0 2 4 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 2 5 0 1 4 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 7 8 2 3 4 5

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,3,5,6)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,4,7,8)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (0,5,7,8)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (1,2,6,8)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (1,3,5,7)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (2,3,4,7)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (2,3,5,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (2,5,7,8)

def clause86 : Clause := [(relation86.index facts false).getD []]

def terms87 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause87 : Clause := [(terms87.index facts).getD []]

theorem clause87_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause87).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms87 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms87,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation88 : Relation := .fan (0,2,5) 6

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (0,2,7) 6

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (0,4,7) 8

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨2,0,6,7,8⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨6,0,2,3,8⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (1,2,6,7)

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 2 5 0 1 3 7

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 2 5 0 3 6 7

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 2 5 0 3 7 8

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (0,2,3,6)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .fan (0,2,3) 6

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨3,0,2,6,7⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .affine (0,1,5,8)

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .fan (0,2,4) 8

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .fan (1,3,5) 7

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (0,2,4,8)

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .fan (2,3,5) 7

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨5,2,3,6,8⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .affine (0,1,6,7)

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .affine (2,3,7,8)

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨6,1,2,3,5⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .six 0 3 1 5 6 7

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .affine (0,1,2,3)

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .six 0 3 1 4 6 7

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .affine (2,4,7,9)

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .affine (0,2,4,9)

def clause115 : Clause := [(relation115.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   clause87_holds S hs,
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[77, 69, 54],⟨areaIndex (0,1,3),true,(73631/250000)⟩⟩, .regular ⟨.polynomial 1,[21, 66, 53],⟨areaIndex (0,1,8),false,(129987/500000)⟩⟩,
   .regular ⟨.polynomial 2,[21, 71, 50],⟨areaIndex (0,2,7),false,(669579/1000000)⟩⟩, .regular ⟨.polynomial 3,[14, 63, 58],⟨areaIndex (2,3,6),false,(462057/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 47, 34],⟨areaIndex (2,4,8),false,(441459/1000000)⟩⟩, .regular ⟨.polynomial 5,[86, 50, 80, 64, 15],⟨areaIndex (0,2,7),true,(141549/500000)⟩⟩,
   .regular ⟨.polynomial 5,[87, 51, 81, 65, 3],⟨areaIndex (1,2,4),true,(75523/250000)⟩⟩, .regular ⟨.polynomial 6,[83, 51, 81, 56, 3],⟨areaIndex (0,2,5),true,(34921/125000)⟩⟩,
   .regular ⟨.polynomial 6,[84, 52, 82, 57, 25],⟨areaIndex (2,3,6),true,(42143/250000)⟩⟩, .regular ⟨.polynomial 7,[84, 53, 83, 55, 26],⟨areaIndex (2,4,6),true,(11817/100000)⟩⟩,
   .regular ⟨.polynomial 8,[82, 64, 79, 67, 31],⟨areaIndex (3,4,7),true,(118029/1000000)⟩⟩, .regular ⟨.polynomial 9,[82, 45, 80, 47, 25],⟨areaIndex (3,5,7),true,(7111/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(7111/50000)⟩, ⟨areaIndex (3,4,7),true,(118029/1000000)⟩, ⟨areaIndex (2,4,6),true,(11817/100000)⟩,
   ⟨areaIndex (2,3,6),true,(42143/250000)⟩, ⟨areaIndex (0,2,5),true,(34921/125000)⟩, ⟨areaIndex (1,2,4),true,(75523/250000)⟩,
   ⟨areaIndex (0,2,7),true,(141549/500000)⟩, ⟨areaIndex (2,4,8),false,(441459/1000000)⟩, ⟨areaIndex (2,3,6),false,(462057/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(669579/1000000)⟩, ⟨areaIndex (0,1,8),false,(129987/500000)⟩, ⟨areaIndex (0,1,3),true,(73631/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[87, 64, 77, 5, 32],⟨areaIndex (2,4,8),true,(207717/1000000)⟩⟩, .regular ⟨.polynomial 11,[85, 65, 78, 70, 33],⟨areaIndex (3,4,8),true,(172111/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[75, 49, 70, 57, 19],⟨areaIndex (1,5,8),true,(47859/500000)⟩⟩, .regular ⟨.polynomial 13,[89, 51, 85, 59, 11],⟨areaIndex (0,5,6),true,(195839/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[89, 68, 81, 74, 11],⟨areaIndex (0,1,8),true,(117551/1000000)⟩⟩, .regular ⟨.polynomial 15,[74, 91, 54, 98, 72, 92, 36],⟨areaIndex (1,4,6),true,(82383/500000)⟩⟩,
   .regular ⟨.polynomial 16,[74, 92, 54, 99, 73, 10, 37],⟨areaIndex (1,5,6),true,(4531/25000)⟩⟩, .regular ⟨.polynomial 17,[12, 88, 64, 18, 78, 91, 38],⟨areaIndex (1,4,7),true,(166103/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[94, 73, 61, 19, 93, 75, 31],⟨areaIndex (0,6,8),true,(61171/500000)⟩⟩, .regular ⟨.polynomial 19,[48, 73, 46, 3, 47, 1, 28],⟨areaIndex (6,7,8),true,(57449/500000)⟩⟩,
   .regular ⟨.polynomial 20,[67, 5, 88, 80, 16, 74, 40],⟨areaIndex (1,7,8),true,(3467/25000)⟩⟩, .regular ⟨.polynomial 21,[22, 68, 77, 98, 92, 16, 29],⟨areaIndex (0,1,7),true,(17001/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(17001/100000)⟩, ⟨areaIndex (1,7,8),true,(3467/25000)⟩, ⟨areaIndex (6,7,8),true,(57449/500000)⟩,
   ⟨areaIndex (0,6,8),true,(61171/500000)⟩, ⟨areaIndex (1,4,7),true,(166103/1000000)⟩, ⟨areaIndex (1,5,6),true,(4531/25000)⟩,
   ⟨areaIndex (1,4,6),true,(82383/500000)⟩, ⟨areaIndex (0,1,8),true,(117551/1000000)⟩, ⟨areaIndex (0,5,6),true,(195839/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(47859/500000)⟩, ⟨areaIndex (3,4,8),true,(172111/1000000)⟩, ⟨areaIndex (2,4,8),true,(207717/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[94, 69, 58, 99, 93, 14, 30],⟨areaIndex (0,6,7),true,(71869/500000)⟩⟩, .regular ⟨.polynomial 23,[105, 66, 77, 99, 90, 85, 23],⟨areaIndex (2,4,6),true,(166343/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 14, 68, 64, 71, 62, 31],⟨areaIndex (4,6,7),true,(20489/200000)⟩⟩, .regular ⟨.polynomial 25,[102, 61, 1, 96, 101, 16, 40],⟨areaIndex (2,3,7),true,(155491/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[64, 80, 9, 14, 83, 58, 36],⟨areaIndex (4,6,8),true,(53009/500000)⟩⟩, .regular ⟨.polynomial 27,[109, 55, 81, 13, 94, 10, 29],⟨areaIndex (0,1,8),true,(4967/40000)⟩⟩,
   .regular ⟨.polynomial 28,[106, 55, 2, 93, 99, 73, 27],⟨areaIndex (3,5,8),true,(26181/200000)⟩⟩, .regular ⟨.polynomial 29,[106, 55, 98, 70, 23, 59, 34],⟨areaIndex (0,7,9),true,(158053/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 101, 86],⟨areaIndex (0,1,3),true,(35601/100000)⟩⟩, .regular ⟨.polynomial 31,[3, 98, 85],⟨areaIndex (0,1,4),true,(12407/40000)⟩⟩,
   .regular ⟨.polynomial 31,[54, 4, 86],⟨areaIndex (0,4,8),false,(228799/1000000)⟩⟩, .regular ⟨.polynomial 32,[109, 19, 79],⟨areaIndex (0,2,5),true,(381839/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(381839/1000000)⟩, ⟨areaIndex (0,4,8),false,(228799/1000000)⟩, ⟨areaIndex (0,1,4),true,(12407/40000)⟩,
   ⟨areaIndex (0,1,3),true,(35601/100000)⟩, ⟨areaIndex (0,7,9),true,(158053/1000000)⟩, ⟨areaIndex (3,5,8),true,(26181/200000)⟩,
   ⟨areaIndex (0,1,8),true,(4967/40000)⟩, ⟨areaIndex (4,6,8),true,(53009/500000)⟩, ⟨areaIndex (2,3,7),true,(155491/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(20489/200000)⟩, ⟨areaIndex (2,4,6),true,(166343/1000000)⟩, ⟨areaIndex (0,6,7),true,(71869/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[110, 11, 78],⟨areaIndex (0,2,7),true,(164869/500000)⟩⟩, .regular ⟨.polynomial 34,[111, 16, 78],⟨areaIndex (0,2,8),true,(154171/500000)⟩⟩,
   .regular ⟨.polynomial 35,[106, 103, 24],⟨areaIndex (0,3,4),true,(358111/1000000)⟩⟩, .regular ⟨.polynomial 36,[107, 102, 8],⟨areaIndex (0,3,5),true,(63381/200000)⟩⟩,
   .regular ⟨.polynomial 37,[109, 15, 74],⟨areaIndex (0,3,6),true,(164869/500000)⟩⟩, .regular ⟨.polynomial 38,[110, 9, 73],⟨areaIndex (0,3,9),true,(344053/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[107, 21, 13],⟨areaIndex (0,4,6),true,(4017/12500)⟩⟩, .regular ⟨.polynomial 40,[103, 98, 34],⟨areaIndex (1,2,3),true,(88643/250000)⟩⟩,
   .regular ⟨.polynomial 41,[104, 26, 18],⟨areaIndex (1,2,4),true,(424109/1000000)⟩⟩, .regular ⟨.polynomial 42,[105, 26, 89],⟨areaIndex (1,2,5),true,(9181/25000)⟩⟩,
   .regular ⟨.polynomial 43,[100, 23, 79],⟨areaIndex (1,3,8),true,(8117/25000)⟩⟩, .regular ⟨.polynomial 44,[99, 32, 77],⟨areaIndex (1,4,5),true,(140859/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(140859/500000)⟩, ⟨areaIndex (1,3,8),true,(8117/25000)⟩, ⟨areaIndex (1,2,5),true,(9181/25000)⟩,
   ⟨areaIndex (1,2,4),true,(424109/1000000)⟩, ⟨areaIndex (1,2,3),true,(88643/250000)⟩, ⟨areaIndex (0,4,6),true,(4017/12500)⟩,
   ⟨areaIndex (0,3,9),true,(344053/1000000)⟩, ⟨areaIndex (0,3,6),true,(164869/500000)⟩, ⟨areaIndex (0,3,5),true,(63381/200000)⟩,
   ⟨areaIndex (0,3,4),true,(358111/1000000)⟩, ⟨areaIndex (0,2,8),true,(154171/500000)⟩, ⟨areaIndex (0,2,7),true,(164869/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[35, 91, 78],⟨areaIndex (2,4,5),true,(393717/1000000)⟩⟩, .regular ⟨.polynomial 46,[38, 83, 22],⟨areaIndex (3,4,6),true,(156737/500000)⟩⟩,
   .regular ⟨.polynomial 47,[76, 75, 28],⟨areaIndex (5,6,7),true,(150449/500000)⟩⟩, .regular ⟨.polynomial 48,[89],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 49,[3],⟨areaIndex (2,3,4),false,(606283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[73, 105, 118, 23, 134, 71],⟨areaIndex (0,2,8),false,(46443/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[74, 106, 119, 24, 133, 61],⟨areaIndex (1,5,8),false,(53673/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[75, 107, 120, 25, 131, 11, 105],⟨areaIndex (2,3,8),true,(429907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[76, 108, 121, 26, 131, 11],⟨areaIndex (2,4,8),true,(116581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[77, 109, 122, 27, 20, 116, 102],⟨areaIndex (2,7,8),true,(90577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[78, 110, 123, 28, 19, 115],⟨areaIndex (3,4,8),true,(4551/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,8, true⟩,[78, 50, 18, 133, 21, 127],⟨areaIndex (0,6,8),true,(128943/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(128943/1000000)⟩, ⟨areaIndex (3,4,8),true,(4551/25000)⟩, ⟨areaIndex (2,7,8),true,(90577/500000)⟩,
   ⟨areaIndex (2,4,8),true,(116581/500000)⟩, ⟨areaIndex (2,3,8),true,(429907/1000000)⟩, ⟨areaIndex (1,5,8),false,(53673/200000)⟩,
   ⟨areaIndex (0,2,8),false,(46443/100000)⟩, ⟨areaIndex (2,3,4),false,(606283/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (5,6,7),true,(150449/500000)⟩, ⟨areaIndex (3,4,6),true,(156737/500000)⟩, ⟨areaIndex (2,4,5),true,(393717/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[79, 51, 19, 134, 79],⟨areaIndex (2,3,6),false,(432841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,3,5, true⟩,[79, 35, 18, 135, 76, 9, 99],⟨areaIndex (3,5,6),false,(787511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,1, false⟩,[80, 5, 127, 24, 143, 28],⟨areaIndex (0,1,8),true,(31413/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[81, 6, 128, 25, 82, 10],⟨areaIndex (2,3,8),false,(133419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,0,3, false⟩,[10, 105, 4, 138, 83, 132],⟨areaIndex (0,3,6),false,(98861/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,4, false⟩,[11, 106, 5, 139, 83, 30],⟨areaIndex (0,4,6),false,(108679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,0,8, false⟩,[12, 107, 6, 140, 12],⟨areaIndex (0,6,8),false,(27843/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,3, false⟩,[13, 108, 7, 141, 143, 11],⟨areaIndex (2,3,6),true,(225057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,2,4, false⟩,[14, 109, 8, 142, 143, 11],⟨areaIndex (2,4,6),true,(185659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,7, false⟩,[15, 110, 9, 143, 32, 11],⟨areaIndex (2,6,7),true,(102303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,9, true⟩,[16, 111, 10, 144, 28, 117, 101],⟨areaIndex (3,6,9),true,(180517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[17, 112, 11, 145, 137, 116, 100],⟨areaIndex (4,6,7),true,(26049/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(26049/200000)⟩, ⟨areaIndex (3,6,9),true,(180517/1000000)⟩, ⟨areaIndex (2,6,7),true,(102303/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(185659/1000000)⟩, ⟨areaIndex (2,3,6),true,(225057/1000000)⟩, ⟨areaIndex (0,6,8),false,(27843/100000)⟩,
   ⟨areaIndex (0,4,6),false,(108679/200000)⟩, ⟨areaIndex (0,3,6),false,(98861/200000)⟩, ⟨areaIndex (2,3,8),false,(133419/200000)⟩,
   ⟨areaIndex (0,1,8),true,(31413/250000)⟩, ⟨areaIndex (3,5,6),false,(787511/1000000)⟩, ⟨areaIndex (2,3,6),false,(432841/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[7, 106, 47, 141, 91, 88],⟨areaIndex (0,2,7),false,(286629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,0,6, true⟩,[8, 107, 48, 142, 8],⟨areaIndex (0,6,7),false,(61661/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,1,2, true⟩,[9, 108, 49, 143, 96, 85, 83],⟨areaIndex (1,2,7),false,(15771/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[10, 109, 50, 144, 151, 7],⟨areaIndex (2,3,7),true,(86457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[11, 110, 51, 145, 40, 24, 120],⟨areaIndex (2,5,7),false,(119093/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[12, 111, 52, 146, 38, 27],⟨areaIndex (3,4,7),true,(126353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[13, 112, 53, 147, 38, 114],⟨areaIndex (3,5,7),true,(95097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,9, true⟩,[14, 113, 54, 148, 37, 8],⟨areaIndex (3,7,9),true,(49347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,5,6, true⟩,[15, 114, 55, 149, 64, 18],⟨areaIndex (5,6,7),false,(7099/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[92, 13, 136, 141, 133, 24, 22],⟨areaIndex (4,6,8),true,(125891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,0,8, true⟩,[7, 12, 133, 142, 19, 44, 144],⟨areaIndex (0,6,8),true,(139301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[90, 113, 68, 135, 134, 11, 32],⟨areaIndex (6,7,8),true,(139389/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(139389/1000000)⟩, ⟨areaIndex (0,6,8),true,(139301/1000000)⟩, ⟨areaIndex (4,6,8),true,(125891/1000000)⟩,
   ⟨areaIndex (5,6,7),false,(7099/15625)⟩, ⟨areaIndex (3,7,9),true,(49347/500000)⟩, ⟨areaIndex (3,5,7),true,(95097/500000)⟩,
   ⟨areaIndex (3,4,7),true,(126353/1000000)⟩, ⟨areaIndex (2,5,7),false,(119093/250000)⟩, ⟨areaIndex (2,3,7),true,(86457/500000)⟩,
   ⟨areaIndex (1,2,7),false,(15771/31250)⟩, ⟨areaIndex (0,6,7),false,(61661/200000)⟩, ⟨areaIndex (0,2,7),false,(286629/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[31, 6, 129, 8, 165, 51, 50],⟨areaIndex (0,1,7),true,(195283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[32, 7, 130, 9, 39, 141, 37],⟨areaIndex (1,5,7),true,(181391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[33, 8, 131, 10, 144, 39, 138],⟨areaIndex (1,7,8),true,(167301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[34, 9, 132, 11, 34],⟨areaIndex (2,3,7),false,(38693/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[24, 121, 30, 12, 39, 126, 118],⟨areaIndex (4,5,7),true,(134923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[12, 114, 31, 132, 53, 153],⟨areaIndex (0,5,8),true,(32253/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[13, 115, 32, 133, 44, 4],⟨areaIndex (1,5,8),true,(71259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[14, 116, 33, 134, 39, 3],⟨areaIndex (2,3,8),false,(1571/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, false⟩,[15, 117, 34, 135, 96, 94, 93],⟨areaIndex (3,8,9),false,(125117/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[16, 118, 35, 136, 44, 4],⟨areaIndex (4,5,8),true,(25801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,0,6, false⟩,[32, 43, 128, 15, 53, 78],⟨areaIndex (0,6,7),true,(37279/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[2, 118, 15, 128, 27, 136, 135],⟨areaIndex (2,6,7),true,(112631/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(112631/1000000)⟩, ⟨areaIndex (0,6,7),true,(37279/250000)⟩, ⟨areaIndex (4,5,8),true,(25801/250000)⟩,
   ⟨areaIndex (3,8,9),false,(125117/200000)⟩, ⟨areaIndex (2,3,8),false,(1571/2500)⟩, ⟨areaIndex (1,5,8),true,(71259/500000)⟩,
   ⟨areaIndex (0,5,8),true,(32253/250000)⟩, ⟨areaIndex (4,5,7),true,(134923/1000000)⟩, ⟨areaIndex (2,3,7),false,(38693/100000)⟩,
   ⟨areaIndex (1,7,8),true,(167301/1000000)⟩, ⟨areaIndex (1,5,7),true,(181391/500000)⟩, ⟨areaIndex (0,1,7),true,(195283/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,6), 8,0,1, false⟩,[96, 122, 14, 2, 62, 175, 174],⟨areaIndex (0,1,8),true,(16763/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[16, 13, 122, 123, 133, 18],⟨areaIndex (3,5,8),true,(180989/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[2, 132],⟨areaIndex (0,2,3),true,(712481/1000000)⟩⟩, .regular ⟨.polynomial 51,[140, 17],⟨areaIndex (0,2,4),true,(725741/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[15, 169, 154],⟨areaIndex (0,1,3),true,(381283/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 166, 153],⟨areaIndex (0,1,4),true,(40013/125000)⟩⟩,
   .regular ⟨.polynomial 52,[176, 19, 143],⟨areaIndex (0,2,8),true,(325301/1000000)⟩⟩, .regular ⟨.polynomial 53,[171, 168, 44],⟨areaIndex (0,3,4),true,(9201/25000)⟩⟩,
   .regular ⟨.polynomial 54,[172, 14, 6],⟨areaIndex (0,3,5),true,(403001/1000000)⟩⟩, .regular ⟨.polynomial 55,[174, 10, 139],⟨areaIndex (0,3,6),true,(83779/250000)⟩⟩,
   .regular ⟨.polynomial 56,[16, 168, 131],⟨areaIndex (0,5,7),true,(78753/250000)⟩⟩, .regular ⟨.polynomial 57,[167, 89, 38],⟨areaIndex (1,2,4),true,(17737/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(17737/40000)⟩, ⟨areaIndex (0,5,7),true,(78753/250000)⟩, ⟨areaIndex (0,3,6),true,(83779/250000)⟩,
   ⟨areaIndex (0,3,5),true,(403001/1000000)⟩, ⟨areaIndex (0,3,4),true,(9201/25000)⟩, ⟨areaIndex (0,2,8),true,(325301/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(40013/125000)⟩, ⟨areaIndex (0,1,3),true,(381283/1000000)⟩, ⟨areaIndex (0,2,4),true,(725741/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(712481/1000000)⟩, ⟨areaIndex (3,5,8),true,(180989/1000000)⟩, ⟨areaIndex (0,1,8),true,(16763/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 58,[168, 159, 12],⟨areaIndex (1,2,7),true,(298631/1000000)⟩⟩, .regular ⟨.polynomial 59,[163, 22, 142],⟨areaIndex (1,3,8),true,(353301/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[19, 23, 135],⟨areaIndex (1,5,7),true,(402819/1000000)⟩⟩, .regular ⟨.polynomial 61,[35, 156, 33],⟨areaIndex (2,3,4),true,(392267/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[36, 54, 145],⟨areaIndex (2,3,8),true,(111767/250000)⟩⟩, .regular ⟨.polynomial 4,[56, 156, 19],⟨areaIndex (2,4,5),true,(214683/500000)⟩⟩,
   .regular ⟨.polynomial 63,[157, 56, 139],⟨areaIndex (2,5,7),true,(183577/500000)⟩⟩, .regular ⟨.polynomial 64,[37, 149, 43],⟨areaIndex (3,4,6),true,(174799/500000)⟩⟩,
   .regular ⟨.polynomial 65,[150, 149, 32],⟨areaIndex (3,6,8),true,(325389/1000000)⟩⟩, .regular ⟨.polynomial 66,[143, 142, 33],⟨areaIndex (5,6,7),true,(325389/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[19, 159, 192, 5, 64],⟨areaIndex (2,3,6),true,(116097/500000)⟩⟩, .regular ⟨.polynomial 68,[19, 160, 193, 62, 65],⟨areaIndex (2,4,6),true,(38403/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(38403/200000)⟩, ⟨areaIndex (2,3,6),true,(116097/500000)⟩, ⟨areaIndex (5,6,7),true,(325389/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(325389/1000000)⟩, ⟨areaIndex (3,4,6),true,(174799/500000)⟩, ⟨areaIndex (2,5,7),true,(183577/500000)⟩,
   ⟨areaIndex (2,4,5),true,(214683/500000)⟩, ⟨areaIndex (2,3,8),true,(111767/250000)⟩, ⟨areaIndex (2,3,4),true,(392267/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(402819/1000000)⟩, ⟨areaIndex (1,3,8),true,(353301/1000000)⟩, ⟨areaIndex (1,2,7),true,(298631/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 69,[16, 154, 189, 4, 55],⟨areaIndex (3,4,7),true,(67509/500000)⟩⟩, .regular ⟨.polynomial 9,[16, 155, 190, 157, 56],⟨areaIndex (3,5,7),true,(206393/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 174, 187, 14, 142],⟨areaIndex (2,4,8),true,(243809/1000000)⟩⟩, .regular ⟨.polynomial 11,[19, 175, 188, 180, 143],⟨areaIndex (3,4,8),true,(18411/100000)⟩⟩,
   .regular ⟨.polynomial 70,[88, 149, 17, 167, 47],⟨areaIndex (0,5,8),true,(136043/1000000)⟩⟩, .regular ⟨.polynomial 71,[79, 150, 14, 168, 48],⟨areaIndex (1,5,8),true,(30067/200000)⟩⟩,
   .regular ⟨.polynomial 72,[12, 4, 11, 164, 74],⟨areaIndex (4,5,7),true,(135351/1000000)⟩⟩, .regular ⟨.polynomial 73,[13, 152, 170, 0, 50],⟨areaIndex (4,5,8),true,(110247/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[202, 164, 22, 172, 67],⟨areaIndex (0,5,6),true,(44223/200000)⟩⟩, .regular ⟨.polynomial 74,[184, 26, 12, 210, 19, 203, 148],⟨areaIndex (1,6,8),true,(27283/250000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 199, 175, 29, 21, 26, 149],⟨areaIndex (1,4,7),true,(43621/200000)⟩⟩, .regular ⟨.polynomial 18,[205, 21, 172, 30, 28, 186, 142],⟨areaIndex (0,6,8),true,(152099/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(152099/1000000)⟩, ⟨areaIndex (1,4,7),true,(43621/200000)⟩, ⟨areaIndex (1,6,8),true,(27283/250000)⟩,
   ⟨areaIndex (0,5,6),true,(44223/200000)⟩, ⟨areaIndex (4,5,8),true,(110247/1000000)⟩, ⟨areaIndex (4,5,7),true,(135351/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(30067/200000)⟩, ⟨areaIndex (0,5,8),true,(136043/1000000)⟩, ⟨areaIndex (3,4,8),true,(18411/100000)⟩,
   ⟨areaIndex (2,4,8),true,(243809/1000000)⟩, ⟨areaIndex (3,5,7),true,(206393/1000000)⟩, ⟨areaIndex (3,4,7),true,(67509/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 75,[17, 184, 157, 24, 175, 1, 139],⟨areaIndex (2,7,8),true,(193801/1000000)⟩⟩, .regular ⟨.polynomial 76,[33, 184, 178, 211, 199, 193, 60],⟨areaIndex (1,4,6),true,(178087/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[33, 179, 188, 34, 203, 26, 81],⟨areaIndex (0,1,7),true,(237829/1000000)⟩⟩, .regular ⟨.polynomial 22,[29, 180, 169, 35, 204, 15, 82],⟨areaIndex (0,6,7),true,(96091/500000)⟩⟩,
   .regular ⟨.polynomial 77,[34, 179, 188, 100, 201, 90, 139],⟨areaIndex (0,1,8),true,(158471/1000000)⟩⟩, .regular ⟨.polynomial 25,[37, 171, 17, 206, 211, 16, 71],⟨areaIndex (2,3,7),true,(90089/500000)⟩⟩,
   .regular ⟨.polynomial 78,[26, 163, 176, 5, 24, 171, 86],⟨areaIndex (4,7,8),true,(52059/500000)⟩⟩, .regular ⟨.polynomial 30,[4, 208, 193],⟨areaIndex (0,1,3),true,(423829/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 205, 192],⟨areaIndex (0,1,4),true,(344471/1000000)⟩⟩, .regular ⟨.polynomial 31,[161, 4, 193],⟨areaIndex (0,4,8),false,(194503/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[216, 13, 186],⟨areaIndex (0,2,5),true,(81423/200000)⟩⟩, .regular ⟨.polynomial 33,[217, 7, 47],⟨areaIndex (0,2,7),true,(397813/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(397813/1000000)⟩, ⟨areaIndex (0,2,5),true,(81423/200000)⟩, ⟨areaIndex (0,4,8),false,(194503/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(344471/1000000)⟩, ⟨areaIndex (0,1,3),true,(423829/1000000)⟩, ⟨areaIndex (4,7,8),true,(52059/500000)⟩,
   ⟨areaIndex (2,3,7),true,(90089/500000)⟩, ⟨areaIndex (0,1,8),true,(158471/1000000)⟩, ⟨areaIndex (0,6,7),true,(96091/500000)⟩,
   ⟨areaIndex (0,1,7),true,(237829/1000000)⟩, ⟨areaIndex (1,4,6),true,(178087/1000000)⟩, ⟨areaIndex (2,7,8),true,(193801/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[218, 12, 185],⟨areaIndex (0,2,8),true,(338099/1000000)⟩⟩, .regular ⟨.polynomial 35,[213, 210, 21],⟨areaIndex (0,3,4),true,(37011/100000)⟩⟩,
   .regular ⟨.polynomial 79,[81, 17, 182],⟨areaIndex (0,3,5),true,(42081/100000)⟩⟩, .regular ⟨.polynomial 37,[216, 11, 181],⟨areaIndex (0,3,6),true,(189091/500000)⟩⟩,
   .regular ⟨.polynomial 80,[213, 210, 9],⟨areaIndex (0,4,7),true,(145059/500000)⟩⟩, .regular ⟨.polynomial 81,[24, 211, 174],⟨areaIndex (0,5,7),true,(322043/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[210, 205, 31],⟨areaIndex (1,2,3),true,(209097/500000)⟩⟩, .regular ⟨.polynomial 41,[211, 17, 31],⟨areaIndex (1,2,4),true,(231551/500000)⟩⟩,
   .regular ⟨.polynomial 82,[212, 22, 193],⟨areaIndex (1,2,8),true,(73783/250000)⟩⟩, .regular ⟨.polynomial 83,[207, 42, 31],⟨areaIndex (1,3,5),true,(175553/250000)⟩⟩,
   .regular ⟨.polynomial 44,[206, 28, 26],⟨areaIndex (1,4,5),true,(176791/500000)⟩⟩, .regular ⟨.polynomial 84,[17, 200, 34],⟨areaIndex (2,3,4),true,(102049/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(102049/250000)⟩, ⟨areaIndex (1,4,5),true,(176791/500000)⟩, ⟨areaIndex (1,3,5),true,(175553/250000)⟩,
   ⟨areaIndex (1,2,8),true,(73783/250000)⟩, ⟨areaIndex (1,2,4),true,(231551/500000)⟩, ⟨areaIndex (1,2,3),true,(209097/500000)⟩,
   ⟨areaIndex (0,5,7),true,(322043/1000000)⟩, ⟨areaIndex (0,4,7),true,(145059/500000)⟩, ⟨areaIndex (0,3,6),true,(189091/500000)⟩,
   ⟨areaIndex (0,3,5),true,(42081/100000)⟩, ⟨areaIndex (0,3,4),true,(37011/100000)⟩, ⟨areaIndex (0,2,8),true,(338099/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 85,[18, 41, 34],⟨areaIndex (2,3,5),true,(30149/40000)⟩⟩, .regular ⟨.polynomial 45,[34, 200, 29],⟨areaIndex (2,4,5),true,(27941/62500)⟩⟩,
   .regular ⟨.polynomial 86,[201, 25, 183],⟨areaIndex (2,5,7),true,(379801/1000000)⟩⟩, .regular ⟨.polynomial 46,[38, 193, 87],⟨areaIndex (3,4,6),true,(358263/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[9],⟨areaIndex (1,2,5),true,(209097/500000)⟩⟩, .regular ⟨.polynomial 49,[5],⟨areaIndex (2,4,5),false,(147951/250000)⟩⟩,
   .regular ⟨.polynomial 49,[4],⟨areaIndex (2,3,4),false,(34559/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[183, 215, 228, 26, 64, 12, 7],⟨areaIndex (2,3,8),true,(236867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[184, 216, 229, 27, 64, 12],⟨areaIndex (2,4,8),true,(30989/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[185, 217, 230, 28, 21, 56, 210],⟨areaIndex (2,7,8),true,(49861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[186, 218, 231, 29, 20, 223],⟨areaIndex (3,4,8),true,(92271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[187, 219, 232, 30, 18, 36],⟨areaIndex (4,7,8),true,(105981/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(105981/1000000)⟩, ⟨areaIndex (3,4,8),true,(92271/500000)⟩, ⟨areaIndex (2,7,8),true,(49861/250000)⟩,
   ⟨areaIndex (2,4,8),true,(30989/125000)⟩, ⟨areaIndex (2,3,8),true,(236867/500000)⟩, ⟨areaIndex (2,3,4),false,(34559/62500)⟩,
   ⟨areaIndex (2,4,5),false,(147951/250000)⟩, ⟨areaIndex (1,2,5),true,(209097/500000)⟩, ⟨areaIndex (3,4,6),true,(358263/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(379801/1000000)⟩, ⟨areaIndex (2,4,5),true,(27941/62500)⟩, ⟨areaIndex (2,3,5),true,(30149/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 6,0,5, true⟩,[187, 49, 20, 242, 25, 21],⟨areaIndex (0,5,6),true,(225693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,8, true⟩,[188, 50, 21, 243, 24, 237],⟨areaIndex (0,6,8),true,(31911/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[189, 51, 22, 244, 189],⟨areaIndex (2,3,6),false,(384397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,4, false⟩,[117, 212, 1, 245, 189, 29],⟨areaIndex (0,4,6),false,(33533/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,2,3, false⟩,[118, 213, 2, 246, 73, 8],⟨areaIndex (2,3,6),true,(118767/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,4, false⟩,[119, 214, 3, 247, 73, 8],⟨areaIndex (2,4,6),true,(194969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,2,7, false⟩,[120, 215, 4, 248, 30, 8],⟨areaIndex (2,6,7),true,(59799/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[121, 216, 5, 249, 26, 220, 7],⟨areaIndex (4,6,7),true,(135071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[111, 210, 40, 245, 33, 124, 220],⟨areaIndex (2,5,7),false,(7369/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[112, 211, 41, 246, 31, 17],⟨areaIndex (3,4,7),true,(68519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[113, 212, 42, 247, 31, 214],⟨areaIndex (3,5,7),true,(209743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[190, 6, 234, 239, 231, 14, 12],⟨areaIndex (4,6,8),true,(128367/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(128367/1000000)⟩, ⟨areaIndex (3,5,7),true,(209743/1000000)⟩, ⟨areaIndex (3,4,7),true,(68519/500000)⟩,
   ⟨areaIndex (2,5,7),false,(7369/15625)⟩, ⟨areaIndex (4,6,7),true,(135071/1000000)⟩, ⟨areaIndex (2,6,7),true,(59799/500000)⟩,
   ⟨areaIndex (2,4,6),true,(194969/1000000)⟩, ⟨areaIndex (2,3,6),true,(118767/500000)⟩, ⟨areaIndex (0,4,6),false,(33533/62500)⟩,
   ⟨areaIndex (2,3,6),false,(384397/1000000)⟩, ⟨areaIndex (0,6,8),true,(31911/200000)⟩, ⟨areaIndex (0,5,6),true,(225693/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[187, 52, 54, 232, 29, 24, 23],⟨areaIndex (2,3,8),true,(19021/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[188, 53, 55, 233, 232, 5, 63],⟨areaIndex (6,7,8),true,(74797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[19, 4, 227, 44, 21, 28, 27],⟨areaIndex (1,5,7),true,(428231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[20, 5, 228, 45, 30, 73, 235],⟨areaIndex (1,7,8),true,(299/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[132, 5, 25, 46, 132],⟨areaIndex (2,3,7),false,(19841/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[93, 218, 19, 47, 27, 223, 57],⟨areaIndex (4,5,7),true,(150343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[9, 211, 20, 229, 43, 36],⟨areaIndex (0,5,8),true,(28757/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[10, 212, 21, 230, 26, 4],⟨areaIndex (1,5,8),true,(16691/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[11, 213, 22, 231, 136, 3],⟨areaIndex (2,3,8),false,(611891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 214, 23, 232, 32, 10],⟨areaIndex (3,5,8),true,(18999/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[13, 215, 24, 233, 32, 4],⟨areaIndex (4,5,8),true,(117803/1000000)⟩⟩, .regular ⟨.polynomial 50,[16, 225],⟨areaIndex (0,2,3),true,(89931/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(89931/125000)⟩, ⟨areaIndex (4,5,8),true,(117803/1000000)⟩, ⟨areaIndex (3,5,8),true,(18999/100000)⟩,
   ⟨areaIndex (2,3,8),false,(611891/1000000)⟩, ⟨areaIndex (1,5,8),true,(16691/100000)⟩, ⟨areaIndex (0,5,8),true,(28757/200000)⟩,
   ⟨areaIndex (4,5,7),true,(150343/1000000)⟩, ⟨areaIndex (2,3,7),false,(19841/62500)⟩, ⟨areaIndex (1,7,8),true,(299/1600)⟩,
   ⟨areaIndex (1,5,7),true,(428231/1000000)⟩, ⟨areaIndex (6,7,8),true,(74797/500000)⟩, ⟨areaIndex (2,3,8),true,(19021/40000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 51,[233, 12],⟨areaIndex (0,2,4),true,(728217/1000000)⟩⟩, .regular ⟨.polynomial 88,[267, 24, 237],⟨areaIndex (0,2,5),true,(411693/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[268, 58, 19],⟨areaIndex (0,2,7),true,(20239/50000)⟩⟩, .regular ⟨.polynomial 52,[269, 25, 236],⟨areaIndex (0,2,8),true,(69111/200000)⟩⟩,
   .regular ⟨.polynomial 53,[264, 261, 29],⟨areaIndex (0,3,4),true,(185271/500000)⟩⟩, .regular ⟨.polynomial 54,[265, 10, 7],⟨areaIndex (0,3,5),true,(17071/40000)⟩⟩,
   .regular ⟨.polynomial 90,[263, 260, 30],⟨areaIndex (0,4,7),true,(291981/1000000)⟩⟩, .regular ⟨.polynomial 56,[12, 261, 224],⟨areaIndex (0,5,7),true,(65957/200000)⟩⟩,
   .regular ⟨.polynomial 57,[260, 66, 26],⟨areaIndex (1,2,4),true,(58257/125000)⟩⟩, .regular ⟨.polynomial 58,[261, 252, 26],⟨areaIndex (1,2,7),true,(152799/500000)⟩⟩,
   .regular ⟨.polynomial 59,[256, 18, 235],⟨areaIndex (1,3,8),true,(2983/8000)⟩⟩, .regular ⟨.polynomial 60,[15, 19, 228],⟨areaIndex (1,5,7),true,(89357/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(89357/200000)⟩, ⟨areaIndex (1,3,8),true,(2983/8000)⟩, ⟨areaIndex (1,2,7),true,(152799/500000)⟩,
   ⟨areaIndex (1,2,4),true,(58257/125000)⟩, ⟨areaIndex (0,5,7),true,(65957/200000)⟩, ⟨areaIndex (0,4,7),true,(291981/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(17071/40000)⟩, ⟨areaIndex (0,3,4),true,(185271/500000)⟩, ⟨areaIndex (0,2,8),true,(69111/200000)⟩,
   ⟨areaIndex (0,2,7),true,(20239/50000)⟩, ⟨areaIndex (0,2,5),true,(411693/1000000)⟩, ⟨areaIndex (0,2,4),true,(728217/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 61,[66, 249, 26],⟨areaIndex (2,3,4),true,(51277/125000)⟩⟩, .regular ⟨.polynomial 4,[40, 248, 14],⟨areaIndex (2,4,5),true,(91743/200000)⟩⟩,
   .regular ⟨.polynomial 63,[249, 40, 231],⟨areaIndex (2,5,7),true,(96361/250000)⟩⟩, .regular ⟨.polynomial 64,[29, 241, 31],⟨areaIndex (3,4,6),true,(365109/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[242, 241, 26],⟨areaIndex (3,6,8),true,(167797/500000)⟩⟩, .regular ⟨.polynomial 66,[235, 234, 27],⟨areaIndex (5,6,7),true,(167797/500000)⟩⟩,
   .regular ⟨.polynomial 67,[18, 251, 284, 29, 156],⟨areaIndex (2,3,6),true,(239287/1000000)⟩⟩, .regular ⟨.polynomial 68,[18, 252, 285, 46, 157],⟨areaIndex (2,4,6),true,(39093/200000)⟩⟩,
   .regular ⟨.polynomial 91,[286, 46, 17, 253, 158],⟨areaIndex (2,6,7),true,(120993/1000000)⟩⟩, .regular ⟨.polynomial 69,[16, 247, 282, 5, 148],⟨areaIndex (3,4,7),true,(138407/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 248, 283, 250, 149],⟨areaIndex (3,5,7),true,(42173/200000)⟩⟩, .regular ⟨.polynomial 10,[22, 267, 280, 14, 235],⟨areaIndex (2,4,8),true,(62261/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(62261/250000)⟩, ⟨areaIndex (3,5,7),true,(42173/200000)⟩, ⟨areaIndex (3,4,7),true,(138407/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(120993/1000000)⟩, ⟨areaIndex (2,4,6),true,(39093/200000)⟩, ⟨areaIndex (2,3,6),true,(239287/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(167797/500000)⟩, ⟨areaIndex (3,6,8),true,(167797/500000)⟩, ⟨areaIndex (3,4,6),true,(365109/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(96361/250000)⟩, ⟨areaIndex (2,4,5),true,(91743/200000)⟩, ⟨areaIndex (2,3,4),true,(51277/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 11,[19, 268, 281, 273, 236],⟨areaIndex (3,4,8),true,(23079/125000)⟩⟩, .regular ⟨.polynomial 70,[23, 242, 17, 260, 40],⟨areaIndex (0,5,8),true,(29243/200000)⟩⟩,
   .regular ⟨.polynomial 71,[57, 243, 14, 261, 41],⟨areaIndex (1,5,8),true,(21321/125000)⟩⟩, .regular ⟨.polynomial 73,[13, 244, 262, 33, 42],⟨areaIndex (4,5,8),true,(60051/500000)⟩⟩,
   .regular ⟨.polynomial 13,[294, 256, 72, 264, 49],⟨areaIndex (0,5,6),true,(1297/5000)⟩⟩, .regular ⟨.polynomial 92,[295, 12, 73, 262, 50],⟨areaIndex (0,6,8),true,(172689/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[277, 26, 13, 303, 19, 296, 241],⟨areaIndex (1,6,8),true,(11457/100000)⟩⟩, .regular ⟨.polynomial 17,[22, 292, 268, 83, 21, 26, 242],⟨areaIndex (1,4,7),true,(5727/25000)⟩⟩,
   .regular ⟨.polynomial 75,[17, 276, 249, 23, 267, 0, 231],⟨areaIndex (2,7,8),true,(203579/1000000)⟩⟩, .regular ⟨.polynomial 76,[32, 276, 270, 303, 26, 285, 152],⟨areaIndex (1,4,6),true,(90297/500000)⟩⟩,
   .regular ⟨.polynomial 21,[86, 271, 280, 33, 295, 25, 63],⟨areaIndex (0,1,7),true,(272149/1000000)⟩⟩, .regular ⟨.polynomial 22,[79, 272, 261, 34, 296, 15, 64],⟨areaIndex (0,6,7),true,(218961/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(218961/1000000)⟩, ⟨areaIndex (0,1,7),true,(272149/1000000)⟩, ⟨areaIndex (1,4,6),true,(90297/500000)⟩,
   ⟨areaIndex (2,7,8),true,(203579/1000000)⟩, ⟨areaIndex (1,4,7),true,(5727/25000)⟩, ⟨areaIndex (1,6,8),true,(11457/100000)⟩,
   ⟨areaIndex (0,6,8),true,(172689/1000000)⟩, ⟨areaIndex (0,5,6),true,(1297/5000)⟩, ⟨areaIndex (4,5,8),true,(60051/500000)⟩,
   ⟨areaIndex (1,5,8),true,(21321/125000)⟩, ⟨areaIndex (0,5,8),true,(29243/200000)⟩, ⟨areaIndex (3,4,8),true,(23079/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 77,[87, 271, 280, 34, 293, 67, 66],⟨areaIndex (0,1,8),true,(92273/500000)⟩⟩, .regular ⟨.polynomial 25,[36, 263, 17, 298, 303, 15, 57],⟨areaIndex (2,3,7),true,(184099/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[25, 255, 268, 5, 24, 263, 178],⟨areaIndex (4,7,8),true,(10997/100000)⟩⟩, .regular ⟨.polynomial 30,[4, 300, 285],⟨areaIndex (0,1,3),true,(458149/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 297, 284],⟨areaIndex (0,1,4),true,(185273/500000)⟩⟩, .regular ⟨.polynomial 31,[253, 4, 285],⟨areaIndex (0,4,8),false,(42107/250000)⟩⟩,
   .regular ⟨.polynomial 32,[308, 13, 278],⟨areaIndex (0,2,5),true,(2227/5000)⟩⟩, .regular ⟨.polynomial 33,[309, 7, 22],⟨areaIndex (0,2,7),true,(216477/500000)⟩⟩,
   .regular ⟨.polynomial 34,[310, 14, 277],⟨areaIndex (0,2,8),true,(358689/1000000)⟩⟩, .regular ⟨.polynomial 35,[305, 302, 20],⟨areaIndex (0,3,4),true,(46329/125000)⟩⟩,
   .regular ⟨.polynomial 79,[173, 17, 274],⟨areaIndex (0,3,5),true,(91819/200000)⟩⟩, .regular ⟨.polynomial 37,[308, 11, 273],⟨areaIndex (0,3,6),true,(404961/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(404961/1000000)⟩, ⟨areaIndex (0,3,5),true,(91819/200000)⟩, ⟨areaIndex (0,3,4),true,(46329/125000)⟩,
   ⟨areaIndex (0,2,8),true,(358689/1000000)⟩, ⟨areaIndex (0,2,7),true,(216477/500000)⟩, ⟨areaIndex (0,2,5),true,(2227/5000)⟩,
   ⟨areaIndex (0,4,8),false,(42107/250000)⟩, ⟨areaIndex (0,1,4),true,(185273/500000)⟩, ⟨areaIndex (0,1,3),true,(458149/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(10997/100000)⟩, ⟨areaIndex (2,3,7),true,(184099/1000000)⟩, ⟨areaIndex (0,1,8),true,(92273/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 80,[305, 302, 9],⟨areaIndex (0,4,7),true,(29597/100000)⟩⟩, .regular ⟨.polynomial 81,[23, 303, 266],⟨areaIndex (0,5,7),true,(66443/200000)⟩⟩,
   .regular ⟨.polynomial 40,[302, 297, 31],⟨areaIndex (1,2,3),true,(425287/1000000)⟩⟩, .regular ⟨.polynomial 41,[303, 17, 31],⟨areaIndex (1,2,4),true,(469059/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[304, 295, 31],⟨areaIndex (1,2,7),true,(306993/1000000)⟩⟩, .regular ⟨.polynomial 82,[305, 22, 286],⟨areaIndex (1,2,8),true,(30057/100000)⟩⟩,
   .regular ⟨.polynomial 83,[300, 42, 31],⟨areaIndex (1,3,5),true,(15013/20000)⟩⟩, .regular ⟨.polynomial 44,[299, 28, 27],⟨areaIndex (1,4,5),true,(38367/100000)⟩⟩,
   .regular ⟨.polynomial 84,[18, 293, 34],⟨areaIndex (2,3,4),true,(207753/500000)⟩⟩, .regular ⟨.polynomial 45,[33, 292, 29],⟨areaIndex (2,4,5),true,(231073/500000)⟩⟩,
   .regular ⟨.polynomial 86,[293, 25, 275],⟨areaIndex (2,5,7),true,(389579/1000000)⟩⟩, .regular ⟨.polynomial 46,[37, 285, 75],⟨areaIndex (3,4,6),true,(183239/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(183239/500000)⟩, ⟨areaIndex (2,5,7),true,(389579/1000000)⟩, ⟨areaIndex (2,4,5),true,(231073/500000)⟩,
   ⟨areaIndex (2,3,4),true,(207753/500000)⟩, ⟨areaIndex (1,4,5),true,(38367/100000)⟩, ⟨areaIndex (1,3,5),true,(15013/20000)⟩,
   ⟨areaIndex (1,2,8),true,(30057/100000)⟩, ⟨areaIndex (1,2,7),true,(306993/1000000)⟩, ⟨areaIndex (1,2,4),true,(469059/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(425287/1000000)⟩, ⟨areaIndex (0,5,7),true,(66443/200000)⟩, ⟨areaIndex (0,4,7),true,(29597/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 87,[9],⟨areaIndex (1,2,5),true,(425287/1000000)⟩⟩, .regular ⟨.polynomial 49,[4],⟨areaIndex (2,4,5),false,(292247/500000)⟩⟩,
   .regular ⟨.polynomial 49,[4],⟨areaIndex (2,3,4),false,(268927/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[275, 307, 320, 26, 63, 12, 6],⟨areaIndex (2,3,8),true,(480927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[276, 308, 321, 27, 63, 12],⟨areaIndex (2,4,8),true,(24967/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[277, 309, 322, 28, 21, 12, 302],⟨areaIndex (2,7,8),true,(41703/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[278, 310, 323, 29, 20, 315],⟨areaIndex (3,4,8),true,(184651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,1, false⟩,[278, 48, 19, 333, 340, 27],⟨areaIndex (0,1,6),true,(46909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,0,5, true⟩,[279, 49, 20, 334, 25, 21],⟨areaIndex (0,5,6),true,(130359/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,8, true⟩,[280, 50, 21, 335, 24, 329],⟨areaIndex (0,6,8),true,(179883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[281, 51, 22, 336, 281],⟨areaIndex (2,3,6),false,(178809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,2, true⟩,[209, 304, 1, 337, 209],⟨areaIndex (0,2,6),false,(191547/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,6),false,(191547/1000000)⟩, ⟨areaIndex (2,3,6),false,(178809/500000)⟩, ⟨areaIndex (0,6,8),true,(179883/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(130359/500000)⟩, ⟨areaIndex (0,1,6),true,(46909/500000)⟩, ⟨areaIndex (3,4,8),true,(184651/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(41703/200000)⟩, ⟨areaIndex (2,4,8),true,(24967/100000)⟩, ⟨areaIndex (2,3,8),true,(480927/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(268927/500000)⟩, ⟨areaIndex (2,4,5),false,(292247/500000)⟩, ⟨areaIndex (1,2,5),true,(425287/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 6,0,4, false⟩,[210, 305, 2, 338, 282, 30],⟨areaIndex (0,4,6),false,(265653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,3, false⟩,[211, 306, 3, 339, 73, 9],⟨areaIndex (2,3,6),true,(240369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,2,4, false⟩,[212, 307, 4, 340, 73, 9],⟨areaIndex (2,4,6),true,(195817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,7, false⟩,[213, 308, 5, 341, 31, 9],⟨areaIndex (2,6,7),true,(128451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[214, 309, 6, 342, 27, 313, 37],⟨areaIndex (4,6,7),true,(137041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[204, 303, 41, 338, 288, 5],⟨areaIndex (0,2,7),false,(22787/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[205, 304, 42, 339, 35, 218, 314],⟨areaIndex (2,5,7),false,(464413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[206, 305, 43, 340, 33, 19],⟨areaIndex (3,4,7),true,(69341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[207, 306, 44, 341, 33, 308],⟨areaIndex (3,5,7),true,(108473/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[284, 7, 328, 333, 325, 16, 14],⟨areaIndex (4,6,8),true,(25727/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[281, 54, 55, 326, 325, 5, 64],⟨areaIndex (6,7,8),true,(153921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[20, 3, 320, 45, 22, 28, 27],⟨areaIndex (1,5,7),true,(228927/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(228927/500000)⟩, ⟨areaIndex (6,7,8),true,(153921/1000000)⟩, ⟨areaIndex (4,6,8),true,(25727/200000)⟩,
   ⟨areaIndex (3,5,7),true,(108473/500000)⟩, ⟨areaIndex (3,4,7),true,(69341/500000)⟩, ⟨areaIndex (2,5,7),false,(464413/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(22787/40000)⟩, ⟨areaIndex (4,6,7),true,(137041/1000000)⟩, ⟨areaIndex (2,6,7),true,(128451/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(195817/1000000)⟩, ⟨areaIndex (2,3,6),true,(240369/1000000)⟩, ⟨areaIndex (0,4,6),false,(265653/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[21, 4, 321, 46, 30, 73, 328],⟨areaIndex (1,7,8),true,(194913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[225, 4, 26, 47, 225],⟨areaIndex (2,3,7),false,(12019/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[89, 311, 20, 48, 28, 316, 58],⟨areaIndex (4,5,7),true,(157259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[8, 304, 21, 322, 44, 37],⟨areaIndex (0,5,8),true,(155719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[9, 305, 22, 323, 27, 4],⟨areaIndex (1,5,8),true,(176851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[10, 306, 23, 324, 229, 3],⟨areaIndex (2,3,8),false,(603913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[11, 307, 24, 325, 32, 3],⟨areaIndex (4,5,8),true,(124037/1000000)⟩⟩, .regular ⟨.polynomial 51,[324, 9],⟨areaIndex (0,2,4),true,(145697/200000)⟩⟩,
   .regular ⟨.polynomial 88,[358, 23, 328],⟨areaIndex (0,2,5),true,(223359/500000)⟩⟩, .regular ⟨.polynomial 89,[359, 57, 17],⟨areaIndex (0,2,7),true,(110103/250000)⟩⟩,
   .regular ⟨.polynomial 52,[360, 24, 327],⟨areaIndex (0,2,8),true,(365883/1000000)⟩⟩, .regular ⟨.polynomial 53,[355, 352, 28],⟨areaIndex (0,3,4),true,(370651/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(370651/1000000)⟩, ⟨areaIndex (0,2,8),true,(365883/1000000)⟩, ⟨areaIndex (0,2,7),true,(110103/250000)⟩,
   ⟨areaIndex (0,2,5),true,(223359/500000)⟩, ⟨areaIndex (0,2,4),true,(145697/200000)⟩, ⟨areaIndex (4,5,8),true,(124037/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(603913/1000000)⟩, ⟨areaIndex (1,5,8),true,(176851/1000000)⟩, ⟨areaIndex (0,5,8),true,(155719/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(157259/1000000)⟩, ⟨areaIndex (2,3,7),false,(12019/40000)⟩, ⟨areaIndex (1,7,8),true,(194913/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 56,[8, 350, 313],⟨areaIndex (0,5,7),true,(341719/1000000)⟩⟩, .regular ⟨.polynomial 57,[349, 63, 22],⟨areaIndex (1,2,4),true,(469411/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[350, 341, 22],⟨areaIndex (1,2,7),true,(314451/1000000)⟩⟩, .regular ⟨.polynomial 59,[345, 14, 324],⟨areaIndex (1,3,8),true,(380913/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 15, 317],⟨areaIndex (1,5,7),true,(116191/250000)⟩⟩, .regular ⟨.polynomial 61,[63, 338, 21],⟨areaIndex (2,3,4),true,(415781/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 337, 11],⟨areaIndex (2,4,5),true,(466707/1000000)⟩⟩, .regular ⟨.polynomial 63,[338, 37, 320],⟨areaIndex (2,5,7),true,(78903/200000)⟩⟩,
   .regular ⟨.polynomial 64,[24, 330, 27],⟨areaIndex (3,4,6),true,(368723/1000000)⟩⟩, .regular ⟨.polynomial 65,[331, 330, 22],⟨areaIndex (3,6,8),true,(339921/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[324, 323, 23],⟨areaIndex (5,6,7),true,(339921/1000000)⟩⟩, .regular ⟨.polynomial 91,[373, 41, 13, 340, 245],⟨areaIndex (2,6,7),true,(16243/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(16243/125000)⟩, ⟨areaIndex (5,6,7),true,(339921/1000000)⟩, ⟨areaIndex (3,6,8),true,(339921/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(368723/1000000)⟩, ⟨areaIndex (2,5,7),true,(78903/200000)⟩, ⟨areaIndex (2,4,5),true,(466707/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(415781/1000000)⟩, ⟨areaIndex (1,5,7),true,(116191/250000)⟩, ⟨areaIndex (1,3,8),true,(380913/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(314451/1000000)⟩, ⟨areaIndex (1,2,4),true,(469411/1000000)⟩, ⟨areaIndex (0,5,7),true,(341719/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 69,[12, 334, 369, 3, 235],⟨areaIndex (3,4,7),true,(34777/250000)⟩⟩, .regular ⟨.polynomial 10,[17, 353, 366, 11, 321],⟨areaIndex (2,4,8),true,(1249/5000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 354, 367, 359, 322],⟨areaIndex (3,4,8),true,(36931/200000)⟩⟩, .regular ⟨.polynomial 70,[18, 328, 14, 346, 32],⟨areaIndex (0,5,8),true,(78943/500000)⟩⟩,
   .regular ⟨.polynomial 71,[51, 329, 11, 347, 33],⟨areaIndex (1,5,8),true,(35647/200000)⟩⟩, .regular ⟨.polynomial 73,[10, 330, 348, 26, 34],⟨areaIndex (4,5,8),true,(2499/20000)⟩⟩,
   .regular ⟨.polynomial 13,[380, 342, 66, 350, 43],⟨areaIndex (0,5,6),true,(285789/1000000)⟩⟩, .regular ⟨.polynomial 92,[381, 9, 67, 348, 44],⟨areaIndex (0,6,8),true,(193709/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[382, 10, 68, 349, 241],⟨areaIndex (2,3,6),true,(124401/500000)⟩⟩, .regular ⟨.polynomial 74,[364, 22, 11, 390, 17, 383, 328],⟨areaIndex (1,6,8),true,(29531/250000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 379, 355, 78, 19, 22, 329],⟨areaIndex (1,4,7),true,(237049/1000000)⟩⟩, .regular ⟨.polynomial 76,[27, 362, 356, 51, 70, 371, 41],⟨areaIndex (1,4,6),true,(182559/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(182559/1000000)⟩, ⟨areaIndex (1,4,7),true,(237049/1000000)⟩, ⟨areaIndex (1,6,8),true,(29531/250000)⟩,
   ⟨areaIndex (2,3,6),true,(124401/500000)⟩, ⟨areaIndex (0,6,8),true,(193709/1000000)⟩, ⟨areaIndex (0,5,6),true,(285789/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(2499/20000)⟩, ⟨areaIndex (1,5,8),true,(35647/200000)⟩, ⟨areaIndex (0,5,8),true,(78943/500000)⟩,
   ⟨areaIndex (3,4,8),true,(36931/200000)⟩, ⟨areaIndex (2,4,8),true,(1249/5000)⟩, ⟨areaIndex (3,4,7),true,(34777/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 94,[80, 16, 366, 27, 381, 59, 260],⟨areaIndex (0,1,7),true,(288691/1000000)⟩⟩, .regular ⟨.polynomial 77,[80, 356, 365, 28, 378, 60, 59],⟨areaIndex (0,1,8),true,(24713/125000)⟩⟩,
   .regular ⟨.polynomial 95,[74, 18, 348, 29, 383, 358, 262],⟨areaIndex (0,6,7),true,(46297/200000)⟩⟩, .regular ⟨.polynomial 96,[384, 358, 348, 30, 383, 19, 263],⟨areaIndex (0,7,8),true,(5987/62500)⟩⟩,
   .regular ⟨.polynomial 23,[83, 357, 368, 390, 381, 376, 314],⟨areaIndex (2,4,6),true,(49773/250000)⟩⟩, .regular ⟨.polynomial 25,[33, 351, 0, 386, 391, 16, 52],⟨areaIndex (2,3,7),true,(23339/125000)⟩⟩,
   .regular ⟨.polynomial 78,[24, 343, 356, 60, 23, 351, 266],⟨areaIndex (4,7,8),true,(55933/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 388, 373],⟨areaIndex (0,1,3),true,(474691/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 385, 372],⟨areaIndex (0,1,4),true,(47963/125000)⟩⟩, .regular ⟨.polynomial 97,[395, 81, 12],⟨areaIndex (0,2,3),true,(746763/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[396, 15, 366],⟨areaIndex (0,2,5),true,(471789/1000000)⟩⟩, .regular ⟨.polynomial 33,[397, 8, 23],⟨areaIndex (0,2,7),true,(454429/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(454429/1000000)⟩, ⟨areaIndex (0,2,5),true,(471789/1000000)⟩, ⟨areaIndex (0,2,3),true,(746763/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(47963/125000)⟩, ⟨areaIndex (0,1,3),true,(474691/1000000)⟩, ⟨areaIndex (4,7,8),true,(55933/500000)⟩,
   ⟨areaIndex (2,3,7),true,(23339/125000)⟩, ⟨areaIndex (2,4,6),true,(49773/250000)⟩, ⟨areaIndex (0,7,8),true,(5987/62500)⟩,
   ⟨areaIndex (0,6,7),true,(46297/200000)⟩, ⟨areaIndex (0,1,8),true,(24713/125000)⟩, ⟨areaIndex (0,1,7),true,(288691/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 34,[398, 16, 365],⟨areaIndex (0,2,8),true,(379709/1000000)⟩⟩, .regular ⟨.polynomial 35,[393, 390, 22],⟨areaIndex (0,3,4),true,(74131/200000)⟩⟩,
   .regular ⟨.polynomial 79,[261, 19, 362],⟨areaIndex (0,3,5),true,(121371/250000)⟩⟩, .regular ⟨.polynomial 37,[396, 12, 361],⟨areaIndex (0,3,6),true,(83497/200000)⟩⟩,
   .regular ⟨.polynomial 80,[393, 12, 9],⟨areaIndex (0,4,7),true,(150329/500000)⟩⟩, .regular ⟨.polynomial 81,[25, 13, 354],⟨areaIndex (0,5,7),true,(173339/500000)⟩⟩,
   .regular ⟨.polynomial 40,[390, 385, 21],⟨areaIndex (1,2,3),true,(217401/500000)⟩⟩, .regular ⟨.polynomial 41,[391, 19, 14],⟨areaIndex (1,2,4),true,(474651/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[392, 383, 32],⟨areaIndex (1,2,7),true,(39493/125000)⟩⟩, .regular ⟨.polynomial 82,[393, 23, 374],⟨areaIndex (1,2,8),true,(76031/250000)⟩⟩,
   .regular ⟨.polynomial 83,[388, 41, 61],⟨areaIndex (1,3,5),true,(77471/100000)⟩⟩, .regular ⟨.polynomial 44,[387, 30, 29],⟨areaIndex (1,4,5),true,(79237/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(79237/200000)⟩, ⟨areaIndex (1,3,5),true,(77471/100000)⟩, ⟨areaIndex (1,2,8),true,(76031/250000)⟩,
   ⟨areaIndex (1,2,7),true,(39493/125000)⟩, ⟨areaIndex (1,2,4),true,(474651/1000000)⟩, ⟨areaIndex (1,2,3),true,(217401/500000)⟩,
   ⟨areaIndex (0,5,7),true,(173339/500000)⟩, ⟨areaIndex (0,4,7),true,(150329/500000)⟩, ⟨areaIndex (0,3,6),true,(83497/200000)⟩,
   ⟨areaIndex (0,3,5),true,(121371/250000)⟩, ⟨areaIndex (0,3,4),true,(74131/200000)⟩, ⟨areaIndex (0,2,8),true,(379709/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 84,[18, 381, 35],⟨areaIndex (2,3,4),true,(20941/50000)⟩⟩, .regular ⟨.polynomial 45,[35, 380, 31],⟨areaIndex (2,4,5),true,(1871/4000)⟩⟩,
   .regular ⟨.polynomial 46,[37, 372, 69],⟨areaIndex (3,4,6),true,(369149/1000000)⟩⟩, .regular ⟨.polynomial 87,[8],⟨areaIndex (1,2,5),true,(217401/500000)⟩⟩,
   .regular ⟨.polynomial 49,[3],⟨areaIndex (2,4,5),false,(29059/50000)⟩⟩, .regular ⟨.polynomial 49,[3],⟨areaIndex (2,3,4),false,(2129/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[362, 394, 407, 28, 58, 10],⟨areaIndex (2,4,8),true,(62723/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[363, 395, 408, 29, 19, 10, 388],⟨areaIndex (2,7,8),true,(10743/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[364, 396, 409, 30, 15, 33],⟨areaIndex (4,7,8),true,(112129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,1, false⟩,[364, 36, 17, 419, 426, 25],⟨areaIndex (0,1,6),true,(48489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,0,8, true⟩,[365, 37, 18, 420, 21, 414],⟨areaIndex (0,6,8),true,(19539/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[366, 38, 19, 421, 366],⟨areaIndex (2,3,6),false,(172547/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,6),false,(172547/500000)⟩, ⟨areaIndex (0,6,8),true,(19539/100000)⟩, ⟨areaIndex (0,1,6),true,(48489/500000)⟩,
   ⟨areaIndex (4,7,8),true,(112129/1000000)⟩, ⟨areaIndex (2,7,8),true,(10743/50000)⟩, ⟨areaIndex (2,4,8),true,(62723/250000)⟩,
   ⟨areaIndex (2,3,4),false,(2129/4000)⟩, ⟨areaIndex (2,4,5),false,(29059/50000)⟩, ⟨areaIndex (1,2,5),true,(217401/500000)⟩,
   ⟨areaIndex (3,4,6),true,(369149/1000000)⟩, ⟨areaIndex (2,4,5),true,(1871/4000)⟩, ⟨areaIndex (2,3,4),true,(20941/50000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 6,0,2, true⟩,[294, 389, 1, 422, 294],⟨areaIndex (0,2,6),false,(4401/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,7, false⟩,[295, 390, 2, 423, 25, 5],⟨areaIndex (2,6,7),true,(67011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[296, 391, 3, 424, 21, 395, 5],⟨areaIndex (4,6,7),true,(138413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[286, 385, 36, 420, 370, 2],⟨areaIndex (0,2,7),false,(283379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[287, 386, 37, 421, 30, 43],⟨areaIndex (2,3,7),true,(46827/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[288, 387, 38, 422, 30, 301, 397],⟨areaIndex (2,5,7),false,(57431/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[289, 388, 39, 423, 28, 15],⟨areaIndex (3,4,7),true,(34797/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[290, 389, 40, 424, 28, 391],⟨areaIndex (3,5,7),true,(221911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[367, 47, 411, 416, 408, 13, 53],⟨areaIndex (4,6,8),true,(128811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[364, 51, 52, 409, 408, 6, 58],⟨areaIndex (6,7,8),true,(38979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[16, 3, 403, 5, 18, 23, 22],⟨areaIndex (1,5,7),true,(472423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[17, 4, 404, 6, 25, 67, 411],⟨areaIndex (1,7,8),true,(198517/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(198517/1000000)⟩, ⟨areaIndex (1,5,7),true,(472423/1000000)⟩, ⟨areaIndex (6,7,8),true,(38979/250000)⟩,
   ⟨areaIndex (4,6,8),true,(128811/1000000)⟩, ⟨areaIndex (3,5,7),true,(221911/1000000)⟩, ⟨areaIndex (3,4,7),true,(34797/250000)⟩,
   ⟨areaIndex (2,5,7),false,(57431/125000)⟩, ⟨areaIndex (2,3,7),true,(46827/250000)⟩, ⟨areaIndex (0,2,7),false,(283379/500000)⟩,
   ⟨areaIndex (4,6,7),true,(138413/1000000)⟩, ⟨areaIndex (2,6,7),true,(67011/500000)⟩, ⟨areaIndex (0,2,6),false,(4401/25000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[308, 4, 64, 7, 308],⟨areaIndex (2,3,7),false,(145287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[79, 394, 17, 8, 23, 399, 55],⟨areaIndex (4,5,7),true,(160619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[8, 387, 18, 405, 39, 32],⟨areaIndex (0,5,8),true,(165671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[9, 388, 19, 406, 23, 4],⟨areaIndex (1,5,8),true,(183637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[10, 389, 20, 407, 312, 3],⟨areaIndex (2,3,8),false,(598633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[11, 390, 21, 408, 27, 3],⟨areaIndex (4,5,8),true,(15899/125000)⟩⟩,
   .regular ⟨.polynomial 51,[407, 9],⟨areaIndex (0,2,4),true,(728661/1000000)⟩⟩, .regular ⟨.polynomial 98,[441, 39, 58],⟨areaIndex (0,2,3),true,(759287/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[442, 53, 18],⟨areaIndex (0,2,7),true,(458507/1000000)⟩⟩, .regular ⟨.polynomial 90,[434, 53, 24],⟨areaIndex (0,4,7),true,(300921/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[7, 54, 395],⟨areaIndex (0,5,7),true,(354463/1000000)⟩⟩, .regular ⟨.polynomial 58,[431, 422, 21],⟨areaIndex (1,2,7),true,(160011/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(160011/500000)⟩, ⟨areaIndex (0,5,7),true,(354463/1000000)⟩, ⟨areaIndex (0,4,7),true,(300921/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(458507/1000000)⟩, ⟨areaIndex (0,2,3),true,(759287/1000000)⟩, ⟨areaIndex (0,2,4),true,(728661/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(15899/125000)⟩, ⟨areaIndex (2,3,8),false,(598633/1000000)⟩, ⟨areaIndex (1,5,8),true,(183637/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(165671/1000000)⟩, ⟨areaIndex (4,5,7),true,(160619/1000000)⟩, ⟨areaIndex (2,3,7),false,(145287/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 60,[8, 12, 397],⟨areaIndex (1,5,7),true,(237577/500000)⟩⟩, .regular ⟨.polynomial 61,[20, 418, 18],⟨areaIndex (2,3,4),true,(52437/125000)⟩⟩,
   .regular ⟨.polynomial 62,[21, 30, 407],⟨areaIndex (2,3,8),true,(7737/15625)⟩⟩, .regular ⟨.polynomial 4,[32, 418, 9],⟨areaIndex (2,4,5),true,(117771/250000)⟩⟩,
   .regular ⟨.polynomial 63,[419, 32, 401],⟨areaIndex (2,5,7),true,(20043/50000)⟩⟩, .regular ⟨.polynomial 64,[22, 411, 26],⟨areaIndex (3,4,6),true,(370601/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[412, 411, 20],⟨areaIndex (3,6,8),true,(85479/250000)⟩⟩, .regular ⟨.polynomial 66,[405, 404, 21],⟨areaIndex (5,6,7),true,(85479/250000)⟩⟩,
   .regular ⟨.polynomial 67,[12, 421, 454, 5, 326],⟨areaIndex (2,3,6),true,(125599/500000)⟩⟩, .regular ⟨.polynomial 91,[455, 37, 12, 422, 327],⟨areaIndex (2,6,7),true,(67419/500000)⟩⟩,
   .regular ⟨.polynomial 99,[14, 416, 451, 1, 317],⟨areaIndex (2,3,7),true,(38023/200000)⟩⟩, .regular ⟨.polynomial 69,[57, 417, 452, 5, 318],⟨areaIndex (3,4,7),true,(69731/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(69731/500000)⟩, ⟨areaIndex (2,3,7),true,(38023/200000)⟩, ⟨areaIndex (2,6,7),true,(67419/500000)⟩,
   ⟨areaIndex (2,3,6),true,(125599/500000)⟩, ⟨areaIndex (5,6,7),true,(85479/250000)⟩, ⟨areaIndex (3,6,8),true,(85479/250000)⟩,
   ⟨areaIndex (3,4,6),true,(370601/1000000)⟩, ⟨areaIndex (2,5,7),true,(20043/50000)⟩, ⟨areaIndex (2,4,5),true,(117771/250000)⟩,
   ⟨areaIndex (2,3,8),true,(7737/15625)⟩, ⟨areaIndex (2,3,4),true,(52437/125000)⟩, ⟨areaIndex (1,5,7),true,(237577/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 10,[17, 436, 449, 52, 404],⟨areaIndex (2,4,8),true,(250929/1000000)⟩⟩, .regular ⟨.polynomial 70,[62, 410, 14, 428, 31],⟨areaIndex (0,5,8),true,(167247/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[46, 411, 13, 429, 32],⟨areaIndex (1,5,8),true,(18419/100000)⟩⟩, .regular ⟨.polynomial 73,[11, 412, 430, 25, 33],⟨areaIndex (4,5,8),true,(127867/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[462, 424, 60, 432, 40],⟨areaIndex (0,5,6),true,(18721/62500)⟩⟩, .regular ⟨.polynomial 92,[463, 10, 61, 430, 41],⟨areaIndex (0,6,8),true,(51163/250000)⟩⟩,
   .regular ⟨.polynomial 92,[464, 11, 62, 431, 323],⟨areaIndex (2,3,6),true,(253651/1000000)⟩⟩, .regular ⟨.polynomial 17,[59, 460, 436, 71, 19, 65, 410],⟨areaIndex (1,4,7),true,(30229/125000)⟩⟩,
   .regular ⟨.polynomial 76,[25, 443, 437, 46, 22, 452, 40],⟨areaIndex (1,4,6),true,(92429/500000)⟩⟩, .regular ⟨.polynomial 94,[73, 16, 447, 70, 462, 53, 341],⟨areaIndex (0,1,7),true,(302753/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[73, 437, 446, 71, 459, 54, 53],⟨areaIndex (0,1,8),true,(25809/125000)⟩⟩, .regular ⟨.polynomial 95,[67, 18, 429, 72, 464, 439, 343],⟨areaIndex (0,6,7),true,(242423/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(242423/1000000)⟩, ⟨areaIndex (0,1,8),true,(25809/125000)⟩, ⟨areaIndex (0,1,7),true,(302753/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(92429/500000)⟩, ⟨areaIndex (1,4,7),true,(30229/125000)⟩, ⟨areaIndex (2,3,6),true,(253651/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(51163/250000)⟩, ⟨areaIndex (0,5,6),true,(18721/62500)⟩, ⟨areaIndex (4,5,8),true,(127867/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(18419/100000)⟩, ⟨areaIndex (0,5,8),true,(167247/1000000)⟩, ⟨areaIndex (2,4,8),true,(250929/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 96,[465, 439, 429, 73, 464, 19, 344],⟨areaIndex (0,7,8),true,(99013/1000000)⟩⟩, .regular ⟨.polynomial 23,[76, 438, 449, 471, 462, 457, 395],⟨areaIndex (2,4,6),true,(203799/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[24, 423, 436, 54, 22, 431, 346],⟨areaIndex (4,7,8),true,(113347/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 468, 453],⟨areaIndex (0,1,3),true,(488753/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 465, 452],⟨areaIndex (0,1,4),true,(49059/125000)⟩⟩, .regular ⟨.polynomial 100,[6, 15, 346],⟨areaIndex (0,1,5),true,(52677/500000)⟩⟩,
   .regular ⟨.polynomial 97,[476, 74, 11],⟨areaIndex (0,2,3),true,(95517/125000)⟩⟩, .regular ⟨.polynomial 32,[477, 14, 447],⟨areaIndex (0,2,5),true,(15173/31250)⟩⟩,
   .regular ⟨.polynomial 33,[478, 8, 22],⟨areaIndex (0,2,7),true,(470261/1000000)⟩⟩, .regular ⟨.polynomial 34,[479, 15, 446],⟨areaIndex (0,2,8),true,(97663/250000)⟩⟩,
   .regular ⟨.polynomial 79,[341, 17, 442],⟨areaIndex (0,3,5),true,(499231/1000000)⟩⟩, .regular ⟨.polynomial 37,[476, 11, 441],⟨areaIndex (0,3,6),true,(428423/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(428423/1000000)⟩, ⟨areaIndex (0,3,5),true,(499231/1000000)⟩, ⟨areaIndex (0,2,8),true,(97663/250000)⟩,
   ⟨areaIndex (0,2,7),true,(470261/1000000)⟩, ⟨areaIndex (0,2,5),true,(15173/31250)⟩, ⟨areaIndex (0,2,3),true,(95517/125000)⟩,
   ⟨areaIndex (0,1,5),true,(52677/500000)⟩, ⟨areaIndex (0,1,4),true,(49059/125000)⟩, ⟨areaIndex (0,1,3),true,(488753/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(113347/1000000)⟩, ⟨areaIndex (2,4,6),true,(203799/1000000)⟩, ⟨areaIndex (0,7,8),true,(99013/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 80,[473, 11, 9],⟨areaIndex (0,4,7),true,(3817/12500)⟩⟩, .regular ⟨.polynomial 81,[23, 12, 434],⟨areaIndex (0,5,7),true,(17963/50000)⟩⟩,
   .regular ⟨.polynomial 40,[470, 465, 19],⟨areaIndex (1,2,3),true,(439651/1000000)⟩⟩, .regular ⟨.polynomial 41,[471, 18, 13],⟨areaIndex (1,2,4),true,(481657/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[472, 463, 30],⟨areaIndex (1,2,7),true,(160419/500000)⟩⟩, .regular ⟨.polynomial 83,[467, 40, 57],⟨areaIndex (1,3,5),true,(158013/200000)⟩⟩,
   .regular ⟨.polynomial 44,[466, 27, 26],⟨areaIndex (1,4,5),true,(405057/1000000)⟩⟩, .regular ⟨.polynomial 84,[32, 460, 31],⟨areaIndex (2,3,4),true,(422577/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[31, 459, 28],⟨areaIndex (2,4,5),true,(117949/250000)⟩⟩, .regular ⟨.polynomial 46,[33, 451, 66],⟨areaIndex (3,4,6),true,(2967/8000)⟩⟩,
   .regular ⟨.polynomial 87,[7],⟨areaIndex (1,2,5),true,(439651/1000000)⟩⟩, .regular ⟨.polynomial 49,[3],⟨areaIndex (2,4,5),false,(577423/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(577423/1000000)⟩, ⟨areaIndex (1,2,5),true,(439651/1000000)⟩, ⟨areaIndex (3,4,6),true,(2967/8000)⟩,
   ⟨areaIndex (2,4,5),true,(117949/250000)⟩, ⟨areaIndex (2,3,4),true,(422577/1000000)⟩, ⟨areaIndex (1,4,5),true,(405057/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(158013/200000)⟩, ⟨areaIndex (1,2,7),true,(160419/500000)⟩, ⟨areaIndex (1,2,4),true,(481657/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(439651/1000000)⟩, ⟨areaIndex (0,5,7),true,(17963/50000)⟩, ⟨areaIndex (0,4,7),true,(3817/12500)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 49,[3],⟨areaIndex (2,3,4),false,(132051/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[441, 473, 486, 26, 19, 428],⟨areaIndex (1,5,8),false,(66447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[442, 474, 487, 27, 55, 10],⟨areaIndex (2,4,8),true,(25239/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[443, 475, 488, 28, 18, 10, 468],⟨areaIndex (2,7,8),true,(109591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[444, 476, 489, 29, 15, 32],⟨areaIndex (4,7,8),true,(114107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,1, false⟩,[444, 34, 17, 499, 506, 25],⟨areaIndex (0,1,6),true,(19939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,0,8, true⟩,[445, 35, 18, 500, 20, 494],⟨areaIndex (0,6,8),true,(51431/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[446, 36, 19, 501, 446],⟨areaIndex (2,3,6),false,(83539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,0,2, true⟩,[374, 469, 1, 502, 374],⟨areaIndex (0,2,6),false,(82853/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,7, false⟩,[375, 470, 2, 503, 24, 5],⟨areaIndex (2,6,7),true,(138057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[376, 471, 3, 504, 21, 475, 5],⟨areaIndex (4,6,7),true,(559/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[366, 465, 35, 500, 450, 2],⟨areaIndex (0,2,7),false,(564813/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(564813/1000000)⟩, ⟨areaIndex (4,6,7),true,(559/4000)⟩, ⟨areaIndex (2,6,7),true,(138057/1000000)⟩,
   ⟨areaIndex (0,2,6),false,(82853/500000)⟩, ⟨areaIndex (2,3,6),false,(83539/250000)⟩, ⟨areaIndex (0,6,8),true,(51431/250000)⟩,
   ⟨areaIndex (0,1,6),true,(19939/200000)⟩, ⟨areaIndex (4,7,8),true,(114107/1000000)⟩, ⟨areaIndex (2,7,8),true,(109591/500000)⟩,
   ⟨areaIndex (2,4,8),true,(25239/100000)⟩, ⟨areaIndex (1,5,8),false,(66447/250000)⟩, ⟨areaIndex (2,3,4),false,(132051/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[367, 466, 36, 501, 29, 41],⟨areaIndex (2,3,7),true,(191489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[368, 467, 37, 502, 29, 381, 477],⟨areaIndex (2,5,7),false,(228431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[369, 468, 38, 503, 108, 16],⟨areaIndex (3,4,7),true,(139513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[370, 469, 39, 504, 28, 471],⟨areaIndex (3,5,7),true,(224497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[443, 48, 49, 488, 487, 5, 56],⟨areaIndex (6,7,8),true,(157339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[16, 2, 482, 4, 18, 23, 22],⟨areaIndex (1,5,7),true,(481981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[386, 2, 61, 5, 386],⟨areaIndex (2,3,7),false,(281643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[74, 472, 15, 6, 22, 477, 51],⟨areaIndex (4,5,7),true,(163/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[6, 465, 16, 483, 36, 30],⟨areaIndex (0,5,8),true,(2687/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[7, 466, 17, 484, 22, 3],⟨areaIndex (1,5,8),true,(187609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[8, 467, 18, 485, 390, 3],⟨areaIndex (2,3,8),false,(59507/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[9, 468, 19, 486, 26, 3],⟨areaIndex (4,5,8),true,(6461/50000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(6461/50000)⟩, ⟨areaIndex (2,3,8),false,(59507/100000)⟩, ⟨areaIndex (1,5,8),true,(187609/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(2687/15625)⟩, ⟨areaIndex (4,5,7),true,(163/1000)⟩, ⟨areaIndex (2,3,7),false,(281643/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(481981/1000000)⟩, ⟨areaIndex (6,7,8),true,(157339/1000000)⟩, ⟨areaIndex (3,5,7),true,(224497/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(139513/1000000)⟩, ⟨areaIndex (2,5,7),false,(228431/500000)⟩, ⟨areaIndex (2,3,7),true,(191489/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 98,[518, 36, 53],⟨areaIndex (0,2,3),true,(387537/500000)⟩⟩, .regular ⟨.polynomial 101,[39, 510, 22],⟨areaIndex (0,2,4),true,(368021/500000)⟩⟩,
   .regular ⟨.polynomial 89,[520, 50, 16],⟨areaIndex (0,2,7),true,(11837/25000)⟩⟩, .regular ⟨.polynomial 52,[521, 20, 488],⟨areaIndex (0,2,8),true,(97931/250000)⟩⟩,
   .regular ⟨.polynomial 90,[513, 51, 23],⟨areaIndex (0,4,7),true,(7653/25000)⟩⟩, .regular ⟨.polynomial 56,[8, 52, 474],⟨areaIndex (0,5,7),true,(363981/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[510, 501, 20],⟨areaIndex (1,2,7),true,(324057/1000000)⟩⟩, .regular ⟨.polynomial 102,[505, 13, 15],⟨areaIndex (1,3,5),true,(399739/500000)⟩⟩,
   .regular ⟨.polynomial 61,[19, 497, 17],⟨areaIndex (2,3,4),true,(212001/500000)⟩⟩, .regular ⟨.polynomial 62,[20, 29, 486],⟨areaIndex (2,3,8),true,(503671/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 497, 10],⟨areaIndex (2,4,5),true,(47461/100000)⟩⟩, .regular ⟨.polynomial 63,[498, 31, 480],⟨areaIndex (2,5,7),true,(202591/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(202591/500000)⟩, ⟨areaIndex (2,4,5),true,(47461/100000)⟩, ⟨areaIndex (2,3,8),true,(503671/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(212001/500000)⟩, ⟨areaIndex (1,3,5),true,(399739/500000)⟩, ⟨areaIndex (1,2,7),true,(324057/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(363981/1000000)⟩, ⟨areaIndex (0,4,7),true,(7653/25000)⟩, ⟨areaIndex (0,2,8),true,(97931/250000)⟩,
   ⟨areaIndex (0,2,7),true,(11837/25000)⟩, ⟨areaIndex (0,2,4),true,(368021/500000)⟩, ⟨areaIndex (0,2,3),true,(387537/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 64,[21, 490, 25],⟨areaIndex (3,4,6),true,(372263/1000000)⟩⟩, .regular ⟨.polynomial 65,[491, 490, 20],⟨areaIndex (3,6,8),true,(343339/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[484, 483, 21],⟨areaIndex (5,6,7),true,(343339/1000000)⟩⟩, .regular ⟨.polynomial 67,[14, 500, 533, 5, 405],⟨areaIndex (2,3,6),true,(128031/500000)⟩⟩,
   .regular ⟨.polynomial 91,[534, 36, 13, 501, 406],⟨areaIndex (2,6,7),true,(69351/500000)⟩⟩, .regular ⟨.polynomial 99,[16, 495, 530, 1, 396],⟨areaIndex (2,3,7),true,(97/500)⟩⟩,
   .regular ⟨.polynomial 69,[136, 496, 531, 5, 397],⟨areaIndex (3,4,7),true,(69887/500000)⟩⟩, .regular ⟨.polynomial 10,[17, 515, 528, 51, 483],⟨areaIndex (2,4,8),true,(253929/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[60, 489, 14, 507, 30],⟨areaIndex (0,5,8),true,(172929/1000000)⟩⟩, .regular ⟨.polynomial 73,[10, 490, 508, 25, 31],⟨areaIndex (4,5,8),true,(129793/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[540, 502, 58, 510, 38],⟨areaIndex (0,5,6),true,(62477/200000)⟩⟩, .regular ⟨.polynomial 92,[541, 9, 59, 508, 39],⟨areaIndex (0,6,8),true,(214791/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(214791/1000000)⟩, ⟨areaIndex (0,5,6),true,(62477/200000)⟩, ⟨areaIndex (4,5,8),true,(129793/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(172929/1000000)⟩, ⟨areaIndex (2,4,8),true,(253929/1000000)⟩, ⟨areaIndex (3,4,7),true,(69887/500000)⟩,
   ⟨areaIndex (2,3,7),true,(97/500)⟩, ⟨areaIndex (2,6,7),true,(69351/500000)⟩, ⟨areaIndex (2,3,6),true,(128031/500000)⟩,
   ⟨areaIndex (5,6,7),true,(343339/1000000)⟩, ⟨areaIndex (3,6,8),true,(343339/1000000)⟩, ⟨areaIndex (3,4,6),true,(372263/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 92,[542, 10, 60, 509, 401],⟨areaIndex (2,3,6),true,(12889/50000)⟩⟩, .regular ⟨.polynomial 92,[402, 41, 61, 510, 11],⟨areaIndex (0,2,6),false,(154937/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[58, 539, 515, 70, 19, 144, 489],⟨areaIndex (1,4,7),true,(24587/100000)⟩⟩, .regular ⟨.polynomial 76,[25, 522, 516, 45, 22, 531, 39],⟨areaIndex (1,4,6),true,(188013/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[72, 16, 526, 68, 541, 53, 420],⟨areaIndex (0,1,7),true,(78301/250000)⟩⟩, .regular ⟨.polynomial 77,[72, 516, 525, 69, 538, 54, 53],⟨areaIndex (0,1,8),true,(106111/500000)⟩⟩,
   .regular ⟨.polynomial 95,[66, 18, 508, 70, 543, 518, 422],⟨areaIndex (0,6,7),true,(250709/1000000)⟩⟩, .regular ⟨.polynomial 96,[544, 518, 508, 71, 543, 19, 423],⟨areaIndex (0,7,8),true,(50433/500000)⟩⟩,
   .regular ⟨.polynomial 23,[75, 517, 528, 550, 541, 536, 474],⟨areaIndex (2,4,6),true,(41387/200000)⟩⟩, .regular ⟨.polynomial 78,[24, 502, 515, 53, 22, 510, 425],⟨areaIndex (4,7,8),true,(114613/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 547, 532],⟨areaIndex (0,1,3),true,(124801/250000)⟩⟩, .regular ⟨.polynomial 31,[5, 544, 531],⟨areaIndex (0,1,4),true,(199111/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(199111/500000)⟩, ⟨areaIndex (0,1,3),true,(124801/250000)⟩, ⟨areaIndex (4,7,8),true,(114613/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(41387/200000)⟩, ⟨areaIndex (0,7,8),true,(50433/500000)⟩, ⟨areaIndex (0,6,7),true,(250709/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(106111/500000)⟩, ⟨areaIndex (0,1,7),true,(78301/250000)⟩, ⟨areaIndex (1,4,6),true,(188013/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(24587/100000)⟩, ⟨areaIndex (0,2,6),false,(154937/1000000)⟩, ⟨areaIndex (2,3,6),true,(12889/50000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 100,[6, 15, 58],⟨areaIndex (0,1,5),true,(119363/1000000)⟩⟩, .regular ⟨.polynomial 97,[555, 73, 12],⟨areaIndex (0,2,3),true,(779203/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[34, 547, 18],⟨areaIndex (0,2,4),true,(738653/1000000)⟩⟩, .regular ⟨.polynomial 32,[557, 16, 527],⟨areaIndex (0,2,5),true,(99677/200000)⟩⟩,
   .regular ⟨.polynomial 33,[558, 9, 23],⟨areaIndex (0,2,7),true,(482411/1000000)⟩⟩, .regular ⟨.polynomial 34,[559, 17, 526],⟨areaIndex (0,2,8),true,(400791/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[421, 19, 522],⟨areaIndex (0,3,5),true,(6401/12500)⟩⟩, .regular ⟨.polynomial 37,[556, 12, 521],⟨areaIndex (0,3,6),true,(436709/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[553, 12, 10],⟨areaIndex (0,4,7),true,(308479/1000000)⟩⟩, .regular ⟨.polynomial 81,[24, 13, 514],⟨areaIndex (0,5,7),true,(73359/200000)⟩⟩,
   .regular ⟨.polynomial 40,[550, 545, 21],⟨areaIndex (1,2,3),true,(22189/50000)⟩⟩, .regular ⟨.polynomial 41,[551, 19, 14],⟨areaIndex (1,2,4),true,(121987/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(121987/250000)⟩, ⟨areaIndex (1,2,3),true,(22189/50000)⟩, ⟨areaIndex (0,5,7),true,(73359/200000)⟩,
   ⟨areaIndex (0,4,7),true,(308479/1000000)⟩, ⟨areaIndex (0,3,6),true,(436709/1000000)⟩, ⟨areaIndex (0,3,5),true,(6401/12500)⟩,
   ⟨areaIndex (0,2,8),true,(400791/1000000)⟩, ⟨areaIndex (0,2,7),true,(482411/1000000)⟩, ⟨areaIndex (0,2,5),true,(99677/200000)⟩,
   ⟨areaIndex (0,2,4),true,(738653/1000000)⟩, ⟨areaIndex (0,2,3),true,(779203/1000000)⟩, ⟨areaIndex (0,1,5),true,(119363/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 93,[552, 543, 31],⟨areaIndex (1,2,7),true,(162351/500000)⟩⟩, .regular ⟨.polynomial 44,[545, 51, 27],⟨areaIndex (1,4,5),true,(205201/500000)⟩⟩,
   .regular ⟨.polynomial 84,[32, 539, 31],⟨areaIndex (2,3,4),true,(213387/500000)⟩⟩, .regular ⟨.polynomial 85,[33, 39, 59],⟨areaIndex (2,3,5),true,(823679/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[32, 539, 30],⟨areaIndex (2,4,5),true,(238361/500000)⟩⟩, .regular ⟨.polynomial 46,[34, 531, 66],⟨areaIndex (3,4,6),true,(93131/250000)⟩⟩,
   .regular ⟨.polynomial 87,[7],⟨areaIndex (1,2,5),true,(22189/50000)⟩⟩, .regular ⟨.polynomial 49,[4],⟨areaIndex (2,4,5),false,(286613/500000)⟩⟩,
   .regular ⟨.polynomial 49,[3],⟨areaIndex (2,3,4),false,(261639/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[521, 553, 566, 27, 20, 508],⟨areaIndex (1,5,8),false,(262867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[522, 554, 567, 28, 19, 10],⟨areaIndex (2,4,8),true,(127893/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[523, 555, 568, 29, 18, 10, 548],⟨areaIndex (2,7,8),true,(111261/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(111261/500000)⟩, ⟨areaIndex (2,4,8),true,(127893/500000)⟩, ⟨areaIndex (1,5,8),false,(262867/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(261639/500000)⟩, ⟨areaIndex (2,4,5),false,(286613/500000)⟩, ⟨areaIndex (1,2,5),true,(22189/50000)⟩,
   ⟨areaIndex (3,4,6),true,(93131/250000)⟩, ⟨areaIndex (2,4,5),true,(238361/500000)⟩, ⟨areaIndex (2,3,5),true,(823679/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(213387/500000)⟩, ⟨areaIndex (1,4,5),true,(205201/500000)⟩, ⟨areaIndex (1,2,7),true,(162351/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[524, 556, 569, 30, 15, 33],⟨areaIndex (4,7,8),true,(115599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,1, false⟩,[524, 36, 17, 579, 586, 26],⟨areaIndex (0,1,6),true,(25433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[525, 37, 18, 580, 525],⟨areaIndex (2,3,6),false,(32587/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,7, false⟩,[453, 548, 39, 581, 22, 3],⟨areaIndex (2,6,7),true,(141159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[454, 549, 40, 582, 19, 553, 3],⟨areaIndex (4,6,7),true,(70337/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[444, 543, 34, 578, 528, 39],⟨areaIndex (0,2,7),false,(562787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[445, 544, 35, 579, 28, 41],⟨areaIndex (2,3,7),true,(195101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[446, 545, 36, 580, 27, 459, 555],⟨areaIndex (2,5,7),false,(113611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[447, 546, 37, 581, 186, 14],⟨areaIndex (3,4,7),true,(139823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[448, 547, 38, 582, 26, 549],⟨areaIndex (3,5,7),true,(45383/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[521, 48, 72, 566, 565, 5, 55],⟨areaIndex (6,7,8),true,(79141/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 2, 560, 4, 16, 63, 21],⟨areaIndex (1,5,7),true,(488469/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(488469/1000000)⟩, ⟨areaIndex (6,7,8),true,(79141/500000)⟩, ⟨areaIndex (3,5,7),true,(45383/200000)⟩,
   ⟨areaIndex (3,4,7),true,(139823/1000000)⟩, ⟨areaIndex (2,5,7),false,(113611/250000)⟩, ⟨areaIndex (2,3,7),true,(195101/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(562787/1000000)⟩, ⟨areaIndex (4,6,7),true,(70337/500000)⟩, ⟨areaIndex (2,6,7),true,(141159/1000000)⟩,
   ⟨areaIndex (2,3,6),false,(32587/100000)⟩, ⟨areaIndex (0,1,6),true,(25433/250000)⟩, ⟨areaIndex (4,7,8),true,(115599/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[464, 2, 60, 5, 464],⟨areaIndex (2,3,7),false,(274903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[74, 550, 13, 6, 20, 555, 51],⟨areaIndex (4,5,7),true,(20629/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[6, 543, 14, 561, 34, 28],⟨areaIndex (0,5,8),true,(35411/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[7, 544, 15, 562, 20, 3],⟨areaIndex (1,5,8),true,(9539/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[8, 545, 16, 563, 468, 3],⟨areaIndex (2,3,8),false,(592031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 546, 17, 564, 25, 7],⟨areaIndex (3,5,8),true,(214999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[10, 547, 18, 565, 25, 4],⟨areaIndex (4,5,8),true,(32833/250000)⟩⟩, .regular ⟨.polynomial 98,[597, 35, 54],⟨areaIndex (0,2,3),true,(787489/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[38, 589, 21],⟨areaIndex (0,2,4),true,(749577/1000000)⟩⟩, .regular ⟨.polynomial 89,[599, 50, 17],⟨areaIndex (0,2,7),true,(121217/250000)⟩⟩,
   .regular ⟨.polynomial 90,[591, 50, 21],⟨areaIndex (0,4,7),true,(61893/200000)⟩⟩, .regular ⟨.polynomial 56,[8, 51, 552],⟨areaIndex (0,5,7),true,(370921/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(370921/1000000)⟩, ⟨areaIndex (0,4,7),true,(61893/200000)⟩, ⟨areaIndex (0,2,7),true,(121217/250000)⟩,
   ⟨areaIndex (0,2,4),true,(749577/1000000)⟩, ⟨areaIndex (0,2,3),true,(787489/1000000)⟩, ⟨areaIndex (4,5,8),true,(32833/250000)⟩,
   ⟨areaIndex (3,5,8),true,(214999/1000000)⟩, ⟨areaIndex (2,3,8),false,(592031/1000000)⟩, ⟨areaIndex (1,5,8),true,(9539/50000)⟩,
   ⟨areaIndex (0,5,8),true,(35411/200000)⟩, ⟨areaIndex (4,5,7),true,(20629/125000)⟩, ⟨areaIndex (2,3,7),false,(274903/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 58,[588, 579, 20],⟨areaIndex (1,2,7),true,(327159/1000000)⟩⟩, .regular ⟨.polynomial 102,[583, 13, 15],⟨areaIndex (1,3,5),true,(12631/15625)⟩⟩,
   .regular ⟨.polynomial 61,[19, 575, 17],⟨areaIndex (2,3,4),true,(106981/250000)⟩⟩, .regular ⟨.polynomial 104,[20, 75, 17],⟨areaIndex (2,3,5),true,(413599/500000)⟩⟩,
   .regular ⟨.polynomial 62,[21, 28, 565],⟨areaIndex (2,3,8),true,(510623/1000000)⟩⟩, .regular ⟨.polynomial 4,[30, 576, 10],⟨areaIndex (2,4,5),true,(240059/500000)⟩⟩,
   .regular ⟨.polynomial 63,[577, 30, 559],⟨areaIndex (2,5,7),true,(204261/500000)⟩⟩, .regular ⟨.polynomial 64,[22, 569, 26],⟨areaIndex (3,4,6),true,(373497/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[570, 569, 21],⟨areaIndex (3,6,8),true,(172141/500000)⟩⟩, .regular ⟨.polynomial 67,[13, 578, 611, 4, 483],⟨areaIndex (2,3,6),true,(259941/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[612, 34, 12, 579, 484],⟨areaIndex (2,6,7),true,(141651/1000000)⟩⟩, .regular ⟨.polynomial 99,[15, 573, 608, 1, 474],⟨areaIndex (2,3,7),true,(98533/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(98533/500000)⟩, ⟨areaIndex (2,6,7),true,(141651/1000000)⟩, ⟨areaIndex (2,3,6),true,(259941/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(172141/500000)⟩, ⟨areaIndex (3,4,6),true,(373497/1000000)⟩, ⟨areaIndex (2,5,7),true,(204261/500000)⟩,
   ⟨areaIndex (2,4,5),true,(240059/500000)⟩, ⟨areaIndex (2,3,8),true,(510623/1000000)⟩, ⟨areaIndex (2,3,5),true,(413599/500000)⟩,
   ⟨areaIndex (2,3,4),true,(106981/250000)⟩, ⟨areaIndex (1,3,5),true,(12631/15625)⟩, ⟨areaIndex (1,2,7),true,(327159/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 69,[214, 574, 609, 4, 475],⟨areaIndex (3,4,7),true,(70003/500000)⟩⟩, .regular ⟨.polynomial 10,[16, 593, 606, 49, 561],⟨areaIndex (2,4,8),true,(16129/62500)⟩⟩,
   .regular ⟨.polynomial 70,[58, 567, 14, 585, 30],⟨areaIndex (0,5,8),true,(177899/1000000)⟩⟩, .regular ⟨.polynomial 105,[587, 21, 586, 579, 491],⟨areaIndex (5,6,8),true,(23301/250000)⟩⟩,
   .regular ⟨.polynomial 106,[12, 569, 587, 30, 32],⟨areaIndex (3,5,8),true,(215719/1000000)⟩⟩, .regular ⟨.polynomial 73,[11, 570, 588, 27, 33],⟨areaIndex (4,5,8),true,(132027/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[620, 582, 58, 590, 39],⟨areaIndex (0,5,6),true,(80673/250000)⟩⟩, .regular ⟨.polynomial 92,[621, 10, 59, 588, 40],⟨areaIndex (0,6,8),true,(111443/500000)⟩⟩,
   .regular ⟨.polynomial 92,[622, 11, 60, 589, 481],⟨areaIndex (2,3,6),true,(260863/1000000)⟩⟩, .regular ⟨.polynomial 92,[482, 42, 61, 590, 12],⟨areaIndex (0,2,6),false,(145573/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[58, 619, 595, 71, 21, 224, 569],⟨areaIndex (1,4,7),true,(124517/500000)⟩⟩, .regular ⟨.polynomial 76,[26, 602, 596, 45, 24, 611, 41],⟨areaIndex (1,4,6),true,(23977/125000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(23977/125000)⟩, ⟨areaIndex (1,4,7),true,(124517/500000)⟩, ⟨areaIndex (0,2,6),false,(145573/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(260863/1000000)⟩, ⟨areaIndex (0,6,8),true,(111443/500000)⟩, ⟨areaIndex (0,5,6),true,(80673/250000)⟩,
   ⟨areaIndex (4,5,8),true,(132027/1000000)⟩, ⟨areaIndex (3,5,8),true,(215719/1000000)⟩, ⟨areaIndex (5,6,8),true,(23301/250000)⟩,
   ⟨areaIndex (0,5,8),true,(177899/1000000)⟩, ⟨areaIndex (2,4,8),true,(16129/62500)⟩, ⟨areaIndex (3,4,7),true,(70003/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 94,[73, 17, 606, 68, 621, 53, 500],⟨areaIndex (0,1,7),true,(80363/250000)⟩⟩, .regular ⟨.polynomial 77,[73, 596, 605, 69, 618, 54, 53],⟨areaIndex (0,1,8),true,(217463/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[66, 19, 588, 70, 623, 598, 502],⟨areaIndex (0,6,7),true,(32167/125000)⟩⟩, .regular ⟨.polynomial 96,[624, 598, 588, 71, 623, 20, 503],⟨areaIndex (0,7,8),true,(51263/500000)⟩⟩,
   .regular ⟨.polynomial 23,[76, 597, 608, 630, 621, 616, 554],⟨areaIndex (2,4,6),true,(6531/31250)⟩⟩, .regular ⟨.polynomial 78,[26, 582, 595, 53, 23, 590, 505],⟨areaIndex (4,7,8),true,(115923/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 627, 612],⟨areaIndex (0,1,3),true,(126863/250000)⟩⟩, .regular ⟨.polynomial 31,[5, 624, 611],⟨areaIndex (0,1,4),true,(403463/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[6, 17, 58],⟨areaIndex (0,1,5),true,(26499/200000)⟩⟩, .regular ⟨.polynomial 107,[8, 487, 612],⟨areaIndex (0,1,6),true,(106147/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[636, 74, 13],⟨areaIndex (0,2,3),true,(197643/250000)⟩⟩, .regular ⟨.polynomial 103,[77, 628, 21],⟨areaIndex (0,2,4),true,(150371/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(150371/200000)⟩, ⟨areaIndex (0,2,3),true,(197643/250000)⟩, ⟨areaIndex (0,1,6),true,(106147/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(26499/200000)⟩, ⟨areaIndex (0,1,4),true,(403463/1000000)⟩, ⟨areaIndex (0,1,3),true,(126863/250000)⟩,
   ⟨areaIndex (4,7,8),true,(115923/1000000)⟩, ⟨areaIndex (2,4,6),true,(6531/31250)⟩, ⟨areaIndex (0,7,8),true,(51263/500000)⟩,
   ⟨areaIndex (0,6,7),true,(32167/125000)⟩, ⟨areaIndex (0,1,8),true,(217463/1000000)⟩, ⟨areaIndex (0,1,7),true,(80363/250000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 32,[638, 17, 608],⟨areaIndex (0,2,5),true,(127173/250000)⟩⟩, .regular ⟨.polynomial 33,[639, 10, 26],⟨areaIndex (0,2,7),true,(491987/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[640, 18, 607],⟨areaIndex (0,2,8),true,(204443/500000)⟩⟩, .regular ⟨.polynomial 79,[502, 20, 603],⟨areaIndex (0,3,5),true,(522387/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[637, 13, 602],⟨areaIndex (0,3,6),true,(55417/125000)⟩⟩, .regular ⟨.polynomial 80,[634, 13, 11],⟨areaIndex (0,4,7),true,(311449/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[27, 14, 595],⟨areaIndex (0,5,7),true,(14937/40000)⟩⟩, .regular ⟨.polynomial 40,[631, 626, 22],⟨areaIndex (1,2,3),true,(446863/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[632, 20, 15],⟨areaIndex (1,2,4),true,(30863/62500)⟩⟩, .regular ⟨.polynomial 93,[633, 624, 34],⟨areaIndex (1,2,7),true,(327651/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[626, 54, 28],⟨areaIndex (1,4,5),true,(415807/1000000)⟩⟩, .regular ⟨.polynomial 84,[35, 620, 34],⟨areaIndex (2,3,4),true,(53759/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(53759/125000)⟩, ⟨areaIndex (1,4,5),true,(415807/1000000)⟩, ⟨areaIndex (1,2,7),true,(327651/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(30863/62500)⟩, ⟨areaIndex (1,2,3),true,(446863/1000000)⟩, ⟨areaIndex (0,5,7),true,(14937/40000)⟩,
   ⟨areaIndex (0,4,7),true,(311449/1000000)⟩, ⟨areaIndex (0,3,6),true,(55417/125000)⟩, ⟨areaIndex (0,3,5),true,(522387/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(204443/500000)⟩, ⟨areaIndex (0,2,7),true,(491987/1000000)⟩, ⟨areaIndex (0,2,5),true,(127173/250000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 85,[36, 41, 62],⟨areaIndex (2,3,5),true,(832503/1000000)⟩⟩, .regular ⟨.polynomial 108,[37, 73, 610],⟨areaIndex (2,3,8),true,(128147/250000)⟩⟩,
   .regular ⟨.polynomial 45,[36, 621, 32],⟨areaIndex (2,4,5),true,(483091/1000000)⟩⟩, .regular ⟨.polynomial 46,[38, 613, 70],⟨areaIndex (3,4,6),true,(4671/12500)⟩⟩,
   .regular ⟨.polynomial 47,[36, 605, 65],⟨areaIndex (5,6,7),true,(172243/500000)⟩⟩, .regular ⟨.polynomial 87,[9],⟨areaIndex (1,2,5),true,(446863/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6],⟨areaIndex (2,4,5),false,(71241/125000)⟩⟩, .regular ⟨.polynomial 49,[4],⟨areaIndex (2,3,4),false,(516909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[604, 636, 649, 30, 23, 591],⟨areaIndex (1,5,8),false,(260129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[605, 637, 650, 31, 21, 12],⟨areaIndex (2,4,8),true,(259761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[606, 638, 651, 32, 20, 12, 631],⟨areaIndex (2,7,8),true,(112567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[607, 639, 652, 33, 17, 36],⟨areaIndex (4,7,8),true,(58439/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(58439/500000)⟩, ⟨areaIndex (2,7,8),true,(112567/500000)⟩, ⟨areaIndex (2,4,8),true,(259761/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(260129/1000000)⟩, ⟨areaIndex (2,3,4),false,(516909/1000000)⟩, ⟨areaIndex (2,4,5),false,(71241/125000)⟩,
   ⟨areaIndex (1,2,5),true,(446863/1000000)⟩, ⟨areaIndex (5,6,7),true,(172243/500000)⟩, ⟨areaIndex (3,4,6),true,(4671/12500)⟩,
   ⟨areaIndex (2,4,5),true,(483091/1000000)⟩, ⟨areaIndex (2,3,8),true,(128147/250000)⟩, ⟨areaIndex (2,3,5),true,(832503/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[607, 39, 19, 662, 607],⟨areaIndex (2,3,6),false,(319243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,3, false⟩,[535, 630, 41, 663, 26, 11],⟨areaIndex (2,3,6),true,(260951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,2,7, false⟩,[536, 631, 42, 664, 24, 3],⟨areaIndex (2,6,7),true,(359/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[537, 632, 43, 665, 21, 636, 3],⟨areaIndex (4,6,7),true,(35381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[527, 626, 37, 661, 611, 42],⟨areaIndex (0,2,7),false,(22441/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[528, 627, 38, 662, 30, 3],⟨areaIndex (2,3,7),true,(49459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[529, 628, 39, 663, 29, 542, 638],⟨areaIndex (2,5,7),false,(90501/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[530, 629, 40, 664, 269, 15],⟨areaIndex (3,4,7),true,(140041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[531, 630, 41, 665, 28, 632],⟨areaIndex (3,5,7),true,(114427/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[604, 51, 77, 649, 648, 5, 16],⟨areaIndex (6,7,8),true,(39783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 2, 643, 4, 16, 68, 23],⟨areaIndex (1,5,7),true,(494851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,6, false⟩,[547, 54, 642, 21, 643, 635],⟨areaIndex (5,6,8),true,(46639/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(46639/500000)⟩, ⟨areaIndex (1,5,7),true,(494851/1000000)⟩, ⟨areaIndex (6,7,8),true,(39783/250000)⟩,
   ⟨areaIndex (3,5,7),true,(114427/500000)⟩, ⟨areaIndex (3,4,7),true,(140041/1000000)⟩, ⟨areaIndex (2,5,7),false,(90501/200000)⟩,
   ⟨areaIndex (2,3,7),true,(49459/250000)⟩, ⟨areaIndex (0,2,7),false,(22441/40000)⟩, ⟨areaIndex (4,6,7),true,(35381/250000)⟩,
   ⟨areaIndex (2,6,7),true,(359/2500)⟩, ⟨areaIndex (2,3,6),true,(260951/1000000)⟩, ⟨areaIndex (2,3,6),false,(319243/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[79, 633, 13, 6, 21, 638, 54],⟨areaIndex (4,5,7),true,(167319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[6, 626, 14, 644, 36, 30],⟨areaIndex (0,5,8),true,(90647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[7, 627, 15, 645, 20, 3],⟨areaIndex (1,5,8),true,(193543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 628, 16, 646, 26, 6],⟨areaIndex (3,5,8),true,(54533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[9, 629, 17, 647, 25, 3],⟨areaIndex (4,5,8),true,(133673/1000000)⟩⟩, .regular ⟨.polynomial 98,[679, 36, 15],⟨areaIndex (0,2,3),true,(797287/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[39, 671, 20],⟨areaIndex (0,2,4),true,(761647/1000000)⟩⟩, .regular ⟨.polynomial 89,[681, 52, 16],⟨areaIndex (0,2,7),true,(30871/62500)⟩⟩,
   .regular ⟨.polynomial 90,[673, 52, 20],⟨areaIndex (0,4,7),true,(78101/250000)⟩⟩, .regular ⟨.polynomial 56,[7, 53, 634],⟨areaIndex (0,5,7),true,(18841/50000)⟩⟩,
   .regular ⟨.polynomial 3,[670, 665, 20],⟨areaIndex (1,2,3),true,(446951/1000000)⟩⟩, .regular ⟨.polynomial 58,[671, 662, 20],⟨areaIndex (1,2,7),true,(206/625)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(206/625)⟩, ⟨areaIndex (1,2,3),true,(446951/1000000)⟩, ⟨areaIndex (0,5,7),true,(18841/50000)⟩,
   ⟨areaIndex (0,4,7),true,(78101/250000)⟩, ⟨areaIndex (0,2,7),true,(30871/62500)⟩, ⟨areaIndex (0,2,4),true,(761647/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(797287/1000000)⟩, ⟨areaIndex (4,5,8),true,(133673/1000000)⟩, ⟨areaIndex (3,5,8),true,(54533/250000)⟩,
   ⟨areaIndex (1,5,8),true,(193543/1000000)⟩, ⟨areaIndex (0,5,8),true,(90647/500000)⟩, ⟨areaIndex (4,5,7),true,(167319/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 61,[18, 657, 16],⟨areaIndex (2,3,4),true,(430877/1000000)⟩⟩, .regular ⟨.polynomial 62,[19, 26, 646],⟨areaIndex (2,3,8),true,(51597/100000)⟩⟩,
   .regular ⟨.polynomial 4,[28, 657, 9],⟨areaIndex (2,4,5),true,(243217/500000)⟩⟩, .regular ⟨.polynomial 63,[658, 28, 640],⟨areaIndex (2,5,7),true,(205567/500000)⟩⟩,
   .regular ⟨.polynomial 64,[20, 650, 24],⟨areaIndex (3,4,6),true,(74913/200000)⟩⟩, .regular ⟨.polynomial 65,[651, 650, 19],⟨areaIndex (3,6,8),true,(86283/250000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 643, 20],⟨areaIndex (5,6,7),true,(34541/100000)⟩⟩, .regular ⟨.polynomial 67,[13, 660, 693, 5, 565],⟨areaIndex (2,3,6),true,(262973/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[694, 33, 12, 661, 566],⟨areaIndex (2,6,7),true,(14399/100000)⟩⟩, .regular ⟨.polynomial 99,[15, 655, 690, 1, 556],⟨areaIndex (2,3,7),true,(4987/25000)⟩⟩,
   .regular ⟨.polynomial 69,[296, 656, 691, 5, 557],⟨areaIndex (3,4,7),true,(140207/1000000)⟩⟩, .regular ⟨.polynomial 10,[16, 675, 688, 50, 643],⟨areaIndex (2,4,8),true,(261803/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(261803/1000000)⟩, ⟨areaIndex (3,4,7),true,(140207/1000000)⟩, ⟨areaIndex (2,3,7),true,(4987/25000)⟩,
   ⟨areaIndex (2,6,7),true,(14399/100000)⟩, ⟨areaIndex (2,3,6),true,(262973/1000000)⟩, ⟨areaIndex (5,6,7),true,(34541/100000)⟩,
   ⟨areaIndex (3,6,8),true,(86283/250000)⟩, ⟨areaIndex (3,4,6),true,(74913/200000)⟩, ⟨areaIndex (2,5,7),true,(205567/500000)⟩,
   ⟨areaIndex (2,4,5),true,(243217/500000)⟩, ⟨areaIndex (2,3,8),true,(51597/100000)⟩, ⟨areaIndex (2,3,4),true,(430877/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 70,[59, 649, 14, 667, 29],⟨areaIndex (0,5,8),true,(22749/125000)⟩⟩, .regular ⟨.polynomial 105,[669, 21, 668, 661, 573],⟨areaIndex (5,6,8),true,(46763/500000)⟩⟩,
   .regular ⟨.polynomial 73,[11, 651, 669, 25, 31],⟨areaIndex (4,5,8),true,(134361/1000000)⟩⟩, .regular ⟨.polynomial 13,[701, 663, 58, 671, 38],⟨areaIndex (0,5,6),true,(165661/500000)⟩⟩,
   .regular ⟨.polynomial 92,[702, 10, 59, 669, 39],⟨areaIndex (0,6,8),true,(229691/1000000)⟩⟩, .regular ⟨.polynomial 92,[703, 11, 60, 670, 562],⟨areaIndex (2,3,6),true,(823/3125)⟩⟩,
   .regular ⟨.polynomial 92,[563, 41, 61, 671, 12],⟨areaIndex (0,2,6),false,(138083/1000000)⟩⟩, .regular ⟨.polynomial 109,[691, 667, 686, 675, 42],⟨areaIndex (1,5,6),true,(14329/62500)⟩⟩,
   .regular ⟨.polynomial 17,[59, 701, 677, 73, 20, 306, 651],⟨areaIndex (1,4,7),true,(2013/8000)⟩⟩, .regular ⟨.polynomial 110,[1, 702, 14, 74, 684, 65, 568],⟨areaIndex (1,5,7),true,(248007/500000)⟩⟩,
   .regular ⟨.polynomial 76,[27, 685, 679, 72, 25, 694, 41],⟨areaIndex (1,4,6),true,(195639/1000000)⟩⟩, .regular ⟨.polynomial 94,[76, 19, 689, 70, 704, 53, 583],⟨areaIndex (0,1,7),true,(328001/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(328001/1000000)⟩, ⟨areaIndex (1,4,6),true,(195639/1000000)⟩, ⟨areaIndex (1,5,7),true,(248007/500000)⟩,
   ⟨areaIndex (1,4,7),true,(2013/8000)⟩, ⟨areaIndex (1,5,6),true,(14329/62500)⟩, ⟨areaIndex (0,2,6),false,(138083/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(823/3125)⟩, ⟨areaIndex (0,6,8),true,(229691/1000000)⟩, ⟨areaIndex (0,5,6),true,(165661/500000)⟩,
   ⟨areaIndex (4,5,8),true,(134361/1000000)⟩, ⟨areaIndex (5,6,8),true,(46763/500000)⟩, ⟨areaIndex (0,5,8),true,(22749/125000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 77,[76, 679, 688, 71, 701, 54, 53],⟨areaIndex (0,1,8),true,(110881/500000)⟩⟩, .regular ⟨.polynomial 95,[68, 21, 671, 72, 706, 681, 585],⟨areaIndex (0,6,7),true,(131327/500000)⟩⟩,
   .regular ⟨.polynomial 96,[707, 681, 671, 73, 706, 22, 586],⟨areaIndex (0,7,8),true,(2077/20000)⟩⟩, .regular ⟨.polynomial 23,[79, 680, 691, 713, 704, 699, 637],⟨areaIndex (2,4,6),true,(210867/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[27, 665, 678, 53, 25, 673, 588],⟨areaIndex (4,7,8),true,(117141/1000000)⟩⟩, .regular ⟨.polynomial 111,[82, 660, 30],⟨areaIndex (0,1,2),true,(12353/125000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 711, 696],⟨areaIndex (0,1,3),true,(514001/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 708, 695],⟨areaIndex (0,1,4),true,(203881/500000)⟩⟩,
   .regular ⟨.polynomial 100,[7, 19, 59],⟨areaIndex (0,1,5),true,(1149/8000)⟩⟩, .regular ⟨.polynomial 107,[9, 571, 696],⟨areaIndex (0,1,6),true,(14087/125000)⟩⟩,
   .regular ⟨.polynomial 97,[720, 77, 16],⟨areaIndex (0,2,3),true,(49981/62500)⟩⟩, .regular ⟨.polynomial 103,[80, 712, 23],⟨areaIndex (0,2,4),true,(763689/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(763689/1000000)⟩, ⟨areaIndex (0,2,3),true,(49981/62500)⟩, ⟨areaIndex (0,1,6),true,(14087/125000)⟩,
   ⟨areaIndex (0,1,5),true,(1149/8000)⟩, ⟨areaIndex (0,1,4),true,(203881/500000)⟩, ⟨areaIndex (0,1,3),true,(514001/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(12353/125000)⟩, ⟨areaIndex (4,7,8),true,(117141/1000000)⟩, ⟨areaIndex (2,4,6),true,(210867/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(2077/20000)⟩, ⟨areaIndex (0,6,7),true,(131327/500000)⟩, ⟨areaIndex (0,1,8),true,(110881/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 32,[722, 20, 692],⟨areaIndex (0,2,5),true,(258661/500000)⟩⟩, .regular ⟨.polynomial 33,[723, 11, 28],⟨areaIndex (0,2,7),true,(124911/250000)⟩⟩,
   .regular ⟨.polynomial 34,[724, 21, 691],⟨areaIndex (0,2,8),true,(415691/1000000)⟩⟩, .regular ⟨.polynomial 79,[586, 23, 687],⟨areaIndex (0,3,5),true,(531017/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[721, 14, 686],⟨areaIndex (0,3,6),true,(224327/500000)⟩⟩, .regular ⟨.polynomial 80,[718, 14, 12],⟨areaIndex (0,4,7),true,(313991/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[29, 15, 679],⟨areaIndex (0,5,7),true,(189421/500000)⟩⟩, .regular ⟨.polynomial 40,[715, 710, 25],⟨areaIndex (1,2,3),true,(5617/12500)⟩⟩,
   .regular ⟨.polynomial 41,[716, 21, 16],⟨areaIndex (1,2,4),true,(249753/500000)⟩⟩, .regular ⟨.polynomial 93,[717, 708, 36],⟨areaIndex (1,2,7),true,(32999/100000)⟩⟩,
   .regular ⟨.polynomial 83,[712, 24, 61],⟨areaIndex (1,3,5),true,(204467/250000)⟩⟩, .regular ⟨.polynomial 44,[711, 56, 32],⟨areaIndex (1,4,5),true,(52613/125000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(52613/125000)⟩, ⟨areaIndex (1,3,5),true,(204467/250000)⟩, ⟨areaIndex (1,2,7),true,(32999/100000)⟩,
   ⟨areaIndex (1,2,4),true,(249753/500000)⟩, ⟨areaIndex (1,2,3),true,(5617/12500)⟩, ⟨areaIndex (0,5,7),true,(189421/500000)⟩,
   ⟨areaIndex (0,4,7),true,(313991/1000000)⟩, ⟨areaIndex (0,3,6),true,(224327/500000)⟩, ⟨areaIndex (0,3,5),true,(531017/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(415691/1000000)⟩, ⟨areaIndex (0,2,7),true,(124911/250000)⟩, ⟨areaIndex (0,2,5),true,(258661/500000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 84,[38, 705, 37],⟨areaIndex (2,3,4),true,(432687/1000000)⟩⟩, .regular ⟨.polynomial 85,[39, 45, 64],⟨areaIndex (2,3,5),true,(209867/250000)⟩⟩,
   .regular ⟨.polynomial 108,[40, 75, 695],⟨areaIndex (2,3,8),true,(258807/500000)⟩⟩, .regular ⟨.polynomial 45,[39, 706, 36],⟨areaIndex (2,4,5),true,(122291/250000)⟩⟩,
   .regular ⟨.polynomial 46,[41, 698, 72],⟨areaIndex (3,4,6),true,(374731/1000000)⟩⟩, .regular ⟨.polynomial 47,[39, 690, 67],⟨areaIndex (5,6,7),true,(172829/500000)⟩⟩,
   .regular ⟨.polynomial 87,[10],⟨areaIndex (1,2,5),true,(5617/12500)⟩⟩, .regular ⟨.polynomial 48,[5],⟨areaIndex (3,4,5),false,(40133/250000)⟩⟩,
   .regular ⟨.polynomial 49,[7],⟨areaIndex (2,4,5),false,(567313/1000000)⟩⟩, .regular ⟨.polynomial 49,[5],⟨areaIndex (2,3,4),false,(127709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[690, 722, 735, 33, 28, 688],⟨areaIndex (0,2,8),false,(92643/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[691, 723, 736, 34, 26, 678],⟨areaIndex (1,5,8),false,(16113/62500)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(16113/62500)⟩, ⟨areaIndex (0,2,8),false,(92643/200000)⟩, ⟨areaIndex (2,3,4),false,(127709/250000)⟩,
   ⟨areaIndex (2,4,5),false,(567313/1000000)⟩, ⟨areaIndex (3,4,5),false,(40133/250000)⟩, ⟨areaIndex (1,2,5),true,(5617/12500)⟩,
   ⟨areaIndex (5,6,7),true,(172829/500000)⟩, ⟨areaIndex (3,4,6),true,(374731/1000000)⟩, ⟨areaIndex (2,4,5),true,(122291/250000)⟩,
   ⟨areaIndex (2,3,8),true,(258807/500000)⟩, ⟨areaIndex (2,3,5),true,(209867/250000)⟩, ⟨areaIndex (2,3,4),true,(432687/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[692, 724, 737, 35, 24, 15],⟨areaIndex (2,4,8),true,(263417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[693, 725, 738, 36, 23, 15, 718],⟨areaIndex (2,7,8),true,(113609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[694, 726, 739, 37, 20, 41],⟨areaIndex (4,7,8),true,(117949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,2,3, true⟩,[694, 45, 22, 749, 694],⟨areaIndex (2,3,6),false,(12557/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[694, 3, 741, 25, 695, 6],⟨areaIndex (2,3,8),false,(587047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,3, false⟩,[6, 718, 48, 751, 696, 745],⟨areaIndex (0,3,6),false,(493357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,0,8, false⟩,[7, 719, 49, 752, 7],⟨areaIndex (0,6,8),false,(55443/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,3, false⟩,[8, 720, 50, 753, 32, 16],⟨areaIndex (2,3,6),true,(264477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,2,7, false⟩,[9, 721, 51, 754, 30, 6],⟨areaIndex (2,6,7),true,(36483/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[10, 722, 52, 755, 27, 726, 6],⟨areaIndex (4,6,7),true,(142377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[4, 716, 44, 751, 701, 51],⟨areaIndex (0,2,7),false,(559047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,3, false⟩,[5, 717, 45, 752, 36, 3],⟨areaIndex (2,3,7),true,(200601/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(200601/1000000)⟩, ⟨areaIndex (0,2,7),false,(559047/1000000)⟩, ⟨areaIndex (4,6,7),true,(142377/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(36483/250000)⟩, ⟨areaIndex (2,3,6),true,(264477/1000000)⟩, ⟨areaIndex (0,6,8),false,(55443/200000)⟩,
   ⟨areaIndex (0,3,6),false,(493357/1000000)⟩, ⟨areaIndex (2,3,8),false,(587047/1000000)⟩, ⟨areaIndex (2,3,6),false,(12557/40000)⟩,
   ⟨areaIndex (4,7,8),true,(117949/1000000)⟩, ⟨areaIndex (2,7,8),true,(113609/500000)⟩, ⟨areaIndex (2,4,8),true,(263417/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[6, 718, 46, 753, 35, 632, 728],⟨areaIndex (2,5,7),false,(90001/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[7, 719, 47, 754, 359, 20],⟨areaIndex (3,4,7),true,(35127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[8, 720, 48, 755, 34, 722],⟨areaIndex (3,5,7),true,(230921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[694, 60, 84, 739, 738, 5, 21],⟨areaIndex (6,7,8),true,(159959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[18, 2, 733, 4, 21, 29, 28],⟨areaIndex (1,5,7),true,(501/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[637, 2, 73, 5, 20, 21],⟨areaIndex (4,5,7),false,(257451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[13, 723, 16, 6, 26, 728, 63],⟨areaIndex (4,5,7),true,(169893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[6, 716, 17, 734, 42, 36],⟨areaIndex (0,5,8),true,(37041/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[7, 717, 18, 735, 25, 3],⟨areaIndex (1,5,8),true,(39281/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 718, 19, 736, 31, 6],⟨areaIndex (3,5,8),true,(221211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[9, 719, 20, 737, 30, 3],⟨areaIndex (4,5,8),true,(136203/1000000)⟩⟩, .regular ⟨.polynomial 98,[769, 42, 15],⟨areaIndex (0,2,3),true,(806131/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(806131/1000000)⟩, ⟨areaIndex (4,5,8),true,(136203/1000000)⟩, ⟨areaIndex (3,5,8),true,(221211/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(39281/200000)⟩, ⟨areaIndex (0,5,8),true,(37041/200000)⟩, ⟨areaIndex (4,5,7),true,(169893/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(257451/1000000)⟩, ⟨areaIndex (1,5,7),true,(501/1000)⟩, ⟨areaIndex (6,7,8),true,(159959/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(230921/1000000)⟩, ⟨areaIndex (3,4,7),true,(35127/250000)⟩, ⟨areaIndex (2,5,7),false,(90001/200000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 101,[45, 761, 23],⟨areaIndex (0,2,4),true,(193027/250000)⟩⟩, .regular ⟨.polynomial 89,[771, 59, 16],⟨areaIndex (0,2,7),true,(250793/500000)⟩⟩,
   .regular ⟨.polynomial 90,[763, 59, 23],⟨areaIndex (0,4,7),true,(314799/1000000)⟩⟩, .regular ⟨.polynomial 56,[7, 60, 724],⟨areaIndex (0,5,7),true,(76411/200000)⟩⟩,
   .regular ⟨.polynomial 3,[760, 755, 20],⟨areaIndex (1,2,3),true,(450477/1000000)⟩⟩, .regular ⟨.polynomial 61,[17, 746, 15],⟨areaIndex (2,3,4),true,(434109/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 28, 735],⟨areaIndex (2,3,8),true,(520819/1000000)⟩⟩, .regular ⟨.polynomial 4,[30, 746, 8],⟨areaIndex (2,4,5),true,(24631/50000)⟩⟩,
   .regular ⟨.polynomial 63,[747, 30, 729],⟨areaIndex (2,5,7),true,(206609/500000)⟩⟩, .regular ⟨.polynomial 64,[19, 739, 23],⟨areaIndex (3,4,6),true,(75177/200000)⟩⟩,
   .regular ⟨.polynomial 65,[740, 739, 18],⟨areaIndex (3,6,8),true,(345959/1000000)⟩⟩, .regular ⟨.polynomial 67,[11, 748, 781, 4, 36],⟨areaIndex (2,3,6),true,(66603/250000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(66603/250000)⟩, ⟨areaIndex (3,6,8),true,(345959/1000000)⟩, ⟨areaIndex (3,4,6),true,(75177/200000)⟩,
   ⟨areaIndex (2,5,7),true,(206609/500000)⟩, ⟨areaIndex (2,4,5),true,(24631/50000)⟩, ⟨areaIndex (2,3,8),true,(520819/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(434109/1000000)⟩, ⟨areaIndex (1,2,3),true,(450477/1000000)⟩, ⟨areaIndex (0,5,7),true,(76411/200000)⟩,
   ⟨areaIndex (0,4,7),true,(314799/1000000)⟩, ⟨areaIndex (0,2,7),true,(250793/500000)⟩, ⟨areaIndex (0,2,4),true,(193027/250000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 91,[782, 34, 10, 749, 37],⟨areaIndex (2,6,7),true,(73161/500000)⟩⟩, .regular ⟨.polynomial 99,[13, 743, 778, 1, 31],⟨areaIndex (2,3,7),true,(202179/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[384, 744, 779, 4, 32],⟨areaIndex (3,4,7),true,(70363/500000)⟩⟩, .regular ⟨.polynomial 10,[14, 763, 776, 54, 731],⟨areaIndex (2,4,8),true,(66293/250000)⟩⟩,
   .regular ⟨.polynomial 70,[63, 737, 12, 755, 27],⟨areaIndex (0,5,8),true,(185869/1000000)⟩⟩, .regular ⟨.polynomial 105,[757, 19, 756, 749, 661],⟨areaIndex (5,6,8),true,(93841/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[10, 739, 757, 23, 29],⟨areaIndex (4,5,8),true,(136917/1000000)⟩⟩, .regular ⟨.polynomial 13,[789, 751, 62, 759, 39],⟨areaIndex (0,5,6),true,(33851/100000)⟩⟩,
   .regular ⟨.polynomial 92,[790, 9, 63, 757, 40],⟨areaIndex (0,6,8),true,(235403/1000000)⟩⟩, .regular ⟨.polynomial 92,[791, 10, 64, 758, 38],⟨areaIndex (2,3,6),true,(16661/62500)⟩⟩,
   .regular ⟨.polynomial 112,[763, 742, 13, 746, 28],⟨areaIndex (2,7,9),true,(182863/1000000)⟩⟩, .regular ⟨.polynomial 113,[84, 788, 37, 76, 770, 393, 41],⟨areaIndex (1,4,7),true,(255083/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(255083/1000000)⟩, ⟨areaIndex (2,7,9),true,(182863/1000000)⟩, ⟨areaIndex (2,3,6),true,(16661/62500)⟩,
   ⟨areaIndex (0,6,8),true,(235403/1000000)⟩, ⟨areaIndex (0,5,6),true,(33851/100000)⟩, ⟨areaIndex (4,5,8),true,(136917/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(93841/1000000)⟩, ⟨areaIndex (0,5,8),true,(185869/1000000)⟩, ⟨areaIndex (2,4,8),true,(66293/250000)⟩,
   ⟨areaIndex (3,4,7),true,(70363/500000)⟩, ⟨areaIndex (2,3,7),true,(202179/1000000)⟩, ⟨areaIndex (2,6,7),true,(73161/500000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 76,[23, 771, 765, 74, 21, 780, 37],⟨areaIndex (1,4,6),true,(199559/1000000)⟩⟩, .regular ⟨.polynomial 94,[78, 16, 775, 72, 790, 54, 669],⟨areaIndex (0,1,7),true,(83323/250000)⟩⟩,
   .regular ⟨.polynomial 77,[78, 765, 774, 73, 787, 55, 53],⟨areaIndex (0,1,8),true,(225313/1000000)⟩⟩, .regular ⟨.polynomial 95,[70, 18, 757, 74, 792, 767, 671],⟨areaIndex (0,6,7),true,(266981/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[793, 767, 757, 75, 792, 19, 672],⟨areaIndex (0,7,8),true,(104949/1000000)⟩⟩, .regular ⟨.polynomial 23,[81, 766, 777, 799, 790, 785, 723],⟨areaIndex (2,4,6),true,(42481/200000)⟩⟩,
   .regular ⟨.polynomial 78,[24, 751, 764, 52, 22, 759, 674],⟨areaIndex (4,7,8),true,(1479/12500)⟩⟩, .regular ⟨.polynomial 111,[84, 746, 26],⟨areaIndex (0,1,2),true,(108899/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 797, 782],⟨areaIndex (0,1,3),true,(129823/250000)⟩⟩, .regular ⟨.polynomial 31,[6, 794, 781],⟨areaIndex (0,1,4),true,(411313/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[7, 17, 58],⟨areaIndex (0,1,5),true,(76687/500000)⟩⟩, .regular ⟨.polynomial 97,[805, 78, 13],⟨areaIndex (0,2,3),true,(80823/100000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(80823/100000)⟩, ⟨areaIndex (0,1,5),true,(76687/500000)⟩, ⟨areaIndex (0,1,4),true,(411313/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(129823/250000)⟩, ⟨areaIndex (0,1,2),true,(108899/1000000)⟩, ⟨areaIndex (4,7,8),true,(1479/12500)⟩,
   ⟨areaIndex (2,4,6),true,(42481/200000)⟩, ⟨areaIndex (0,7,8),true,(104949/1000000)⟩, ⟨areaIndex (0,6,7),true,(266981/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(225313/1000000)⟩, ⟨areaIndex (0,1,7),true,(83323/250000)⟩, ⟨areaIndex (1,4,6),true,(199559/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 103,[81, 797, 20],⟨areaIndex (0,2,4),true,(773863/1000000)⟩⟩, .regular ⟨.polynomial 32,[807, 17, 777],⟨areaIndex (0,2,5),true,(52451/100000)⟩⟩,
   .regular ⟨.polynomial 33,[808, 10, 25],⟨areaIndex (0,2,7),true,(506303/1000000)⟩⟩, .regular ⟨.polynomial 34,[809, 18, 776],⟨areaIndex (0,2,8),true,(421403/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[805, 12, 770],⟨areaIndex (0,3,6),true,(452981/1000000)⟩⟩, .regular ⟨.polynomial 80,[802, 12, 10],⟨areaIndex (0,4,7),true,(316269/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[25, 13, 763],⟨areaIndex (0,5,7),true,(191909/500000)⟩⟩, .regular ⟨.polynomial 40,[799, 794, 21],⟨areaIndex (1,2,3),true,(14143/31250)⟩⟩,
   .regular ⟨.polynomial 41,[800, 19, 14],⟨areaIndex (1,2,4),true,(126241/250000)⟩⟩, .regular ⟨.polynomial 93,[801, 792, 32],⟨areaIndex (1,2,7),true,(166161/500000)⟩⟩,
   .regular ⟨.polynomial 84,[32, 787, 31],⟨areaIndex (2,3,4),true,(87181/200000)⟩⟩, .regular ⟨.polynomial 108,[33, 69, 776],⟨areaIndex (2,3,8),true,(522397/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(522397/1000000)⟩, ⟨areaIndex (2,3,4),true,(87181/200000)⟩, ⟨areaIndex (1,2,7),true,(166161/500000)⟩,
   ⟨areaIndex (1,2,4),true,(126241/250000)⟩, ⟨areaIndex (1,2,3),true,(14143/31250)⟩, ⟨areaIndex (0,5,7),true,(191909/500000)⟩,
   ⟨areaIndex (0,4,7),true,(316269/1000000)⟩, ⟨areaIndex (0,3,6),true,(452981/1000000)⟩, ⟨areaIndex (0,2,8),true,(421403/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(506303/1000000)⟩, ⟨areaIndex (0,2,5),true,(52451/100000)⟩, ⟨areaIndex (0,2,4),true,(773863/1000000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 114,[789, 25, 772],⟨areaIndex (2,4,9),true,(368863/1000000)⟩⟩, .regular ⟨.polynomial 47,[31, 770, 57],⟨areaIndex (5,6,7),true,(867/2500)⟩⟩,
   .regular ⟨.polynomial 87,[6],⟨areaIndex (1,2,5),true,(14143/31250)⟩⟩, .regular ⟨.polynomial 49,[4],⟨areaIndex (2,4,5),false,(112819/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[768, 800, 813, 25, 20, 766],⟨areaIndex (0,2,8),false,(230557/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[769, 801, 814, 26, 18, 756],⟨areaIndex (1,5,8),false,(10231/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[770, 802, 815, 27, 17, 9],⟨areaIndex (2,4,8),true,(66669/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[771, 803, 816, 28, 16, 9, 796],⟨areaIndex (2,7,8),true,(229093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[772, 804, 817, 29, 14, 32],⟨areaIndex (4,7,8),true,(23829/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,0,3, false⟩,[4, 794, 36, 827, 772, 821],⟨areaIndex (0,3,6),false,(491707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,0,8, false⟩,[5, 795, 37, 828, 5],⟨areaIndex (0,6,8),false,(137557/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,2,3, false⟩,[6, 796, 38, 829, 23, 11],⟨areaIndex (2,3,6),true,(16773/62500)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(16773/62500)⟩, ⟨areaIndex (0,6,8),false,(137557/500000)⟩, ⟨areaIndex (0,3,6),false,(491707/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(23829/200000)⟩, ⟨areaIndex (2,7,8),true,(229093/1000000)⟩, ⟨areaIndex (2,4,8),true,(66669/250000)⟩,
   ⟨areaIndex (1,5,8),false,(10231/40000)⟩, ⟨areaIndex (0,2,8),false,(230557/500000)⟩, ⟨areaIndex (2,4,5),false,(112819/200000)⟩,
   ⟨areaIndex (1,2,5),true,(14143/31250)⟩, ⟨areaIndex (5,6,7),true,(867/2500)⟩, ⟨areaIndex (2,4,9),true,(368863/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 6,4,7, true⟩,[7, 797, 39, 830, 18, 801, 3],⟨areaIndex (4,6,7),true,(143303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[3, 791, 33, 826, 23, 705, 801],⟨areaIndex (2,5,7),false,(55889/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[765, 43, 65, 810, 809, 1, 12],⟨areaIndex (6,7,8),true,(160829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 784, 7, 802, 25, 20],⟨areaIndex (0,5,8),true,(188933/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[24, 825, 9],⟨areaIndex (0,2,4),true,(781079/1000000)⟩⟩, .regular ⟨.polynomial 56,[1, 36, 786],⟨areaIndex (0,5,7),true,(193441/500000)⟩⟩,
   .regular ⟨.polynomial 3,[822, 817, 6],⟨areaIndex (1,2,3),true,(14199/31250)⟩⟩, .regular ⟨.polynomial 63,[806, 11, 788],⟨areaIndex (2,5,7),true,(415093/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[798, 797, 5],⟨areaIndex (3,6,8),true,(346829/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 817, 830, 24, 785],⟨areaIndex (2,4,8),true,(268181/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[32, 791, 4, 809, 8],⟨areaIndex (0,5,8),true,(18957/100000)⟩⟩, .regular ⟨.polynomial 92,[841, 2, 30, 808, 12],⟨areaIndex (2,3,6),true,(270369/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(270369/1000000)⟩, ⟨areaIndex (0,5,8),true,(18957/100000)⟩, ⟨areaIndex (2,4,8),true,(268181/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(346829/1000000)⟩, ⟨areaIndex (2,5,7),true,(415093/1000000)⟩, ⟨areaIndex (1,2,3),true,(14199/31250)⟩,
   ⟨areaIndex (0,5,7),true,(193441/500000)⟩, ⟨areaIndex (0,2,4),true,(781079/1000000)⟩, ⟨areaIndex (0,5,8),true,(188933/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(160829/1000000)⟩, ⟨areaIndex (2,5,7),false,(55889/125000)⟩, ⟨areaIndex (4,6,7),true,(143303/1000000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 94,[39, 4, 822, 34, 837, 21, 716],⟨areaIndex (0,1,7),true,(168921/500000)⟩⟩, .regular ⟨.polynomial 77,[39, 812, 821, 35, 834, 22, 21],⟨areaIndex (0,1,8),true,(228899/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[41, 789, 7],⟨areaIndex (0,1,2),true,(118081/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 840, 825],⟨areaIndex (0,1,3),true,(261921/500000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 837, 824],⟨areaIndex (0,1,4),true,(414899/1000000)⟩⟩, .regular ⟨.polynomial 100,[3, 6, 23],⟨areaIndex (0,1,5),true,(81347/500000)⟩⟩,
   .regular ⟨.polynomial 97,[848, 37, 6],⟨areaIndex (0,2,3),true,(16327/20000)⟩⟩, .regular ⟨.polynomial 103,[39, 840, 9],⟨areaIndex (0,2,4),true,(97823/125000)⟩⟩,
   .regular ⟨.polynomial 115,[0, 788, 31],⟨areaIndex (0,2,9),true,(28157/100000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(28157/100000)⟩, ⟨areaIndex (0,2,4),true,(97823/125000)⟩, ⟨areaIndex (0,2,3),true,(16327/20000)⟩,
   ⟨areaIndex (0,1,5),true,(81347/500000)⟩, ⟨areaIndex (0,1,4),true,(414899/1000000)⟩, ⟨areaIndex (0,1,3),true,(261921/500000)⟩,
   ⟨areaIndex (0,1,2),true,(118081/1000000)⟩, ⟨areaIndex (0,1,8),true,(228899/1000000)⟩, ⟨areaIndex (0,1,7),true,(168921/500000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(118081/1000000)⟩, ⟨areaIndex (0,1,3),true,(261921/500000)⟩, ⟨areaIndex (0,1,4),true,(414899/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(81347/500000)⟩, ⟨areaIndex (0,2,3),true,(16327/20000)⟩, ⟨areaIndex (0,2,4),true,(97823/125000)⟩,
   ⟨areaIndex (0,2,9),true,(28157/100000)⟩]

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
  have hsub : exported.all (state64.contains) = true := by decide +kernel
  intro e he
  exact hb65 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmplmpStage0
