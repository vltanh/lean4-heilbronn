module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((139519/1000000),(154863/250000)), ((108079/1000000),(201211/500000)), ((207843/500000),(881577/1000000)), ((607681/1000000),(907/1000)), ((42763/125000),(416559/500000)), ((607681/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((116983/250000),(42567/50000)), ((152777/1000000),(110747/200000)), ((125967/1000000),(77957/125000)), ((95313/250000),(895287/1000000)), ((71/100),(1)), ((12023/100000),(297099/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(40687/50000)⟩, ⟨areaIndex (2,5,9),false,(207828447457/250000000000)⟩, ⟨areaIndex (2,4,9),false,(157009069309/250000000000)⟩,
   ⟨areaIndex (2,4,5),false,(852129386421/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(325526437/500000000)⟩, ⟨areaIndex (1,5,9),false,(478070662821/500000000000)⟩,
   ⟨areaIndex (1,4,5),false,(416559/500000)⟩, ⟨areaIndex (1,3,5),false,(989948653/1000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(860481/1000000)⟩, ⟨areaIndex (0,4,5),false,(358441104879/500000000000)⟩, ⟨areaIndex (0,3,5),false,(860481/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(152238566439/250000000000)⟩, ⟨areaIndex (0,2,3),false,(218236925799/250000000000)⟩, ⟨areaIndex (0,1,9),false,(308361286467/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(91895955157/125000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(42763/125000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(25322502051/250000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(607681/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(116070125439/500000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(17623323167/125000000000)⟩, ⟨areaIndex (0,2,4),true,(46263185367/125000000000)⟩,
   ⟨areaIndex (0,2,3),true,(83531847283/250000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (40687/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (207828447457/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (157009069309/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (852129386421/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (325526437/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (478070662821/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (416559/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989948653/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (860481/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (358441104879/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (860481/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (152238566439/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (218236925799/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (308361286467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (91895955157/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (42763/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (25322502051/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (607681/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (116070125439/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (17623323167/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (46263185367/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (83531847283/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 5 2 3 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 7 2 3 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 8 1 2 3 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 8 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 9 2 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 0 1 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 5 0 2 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 8 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 0 1 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,7,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,2,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((87977/100000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,9) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,4,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,3,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,8,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (3,5,9) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 0 7 1 3 5 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 9 0 2 5 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 3 0 5 7 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 3 4 5 7 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 5 0 1 7 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 3 5 2 4 8 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 4 8 0 1 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 8 1 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 9 0 2 3 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,2,3,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,5,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,4,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,4,7,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (4,5,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (0,2,3) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,3,5) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (2,5,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (4,5,7) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 4 3 5 8 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 8 0 2 3 5

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (3,5,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (2,3,8) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (2,3,5) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (2,3,5,7)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (1,4,5) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (4,5,9) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 0 8 2 4 5 7

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 4 8 0 3 5 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 7 9 0 1 4 5

def clause75 : Clause := [(relation75.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[38, 37, 17],⟨areaIndex (1,5,9),true,(28729/100000)⟩⟩, .regular ⟨.polynomial 1,[59, 42, 58, 45, 16],⟨areaIndex (1,2,5),true,(56083/500000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 41, 57, 43, 7],⟨areaIndex (0,1,3),true,(204457/1000000)⟩⟩, .regular ⟨.polynomial 3,[61, 39, 56, 47, 16],⟨areaIndex (1,2,4),true,(148011/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 35, 57, 38, 8],⟨areaIndex (0,2,7),true,(25149/250000)⟩⟩, .regular ⟨.polynomial 5,[40, 36, 39, 37, 9],⟨areaIndex (2,5,7),true,(74001/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 28, 57, 45, 13],⟨areaIndex (0,3,9),true,(68127/500000)⟩⟩, .regular ⟨.polynomial 7,[64, 42, 58, 5, 14],⟨areaIndex (0,2,5),true,(96809/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 24, 7, 31, 8],⟨areaIndex (1,5,8),true,(102283/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 25, 38, 32, 9],⟨areaIndex (2,5,8),true,(111201/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[36, 2, 41, 61, 44, 59, 14],⟨areaIndex (0,5,7),true,(2923/31250)⟩⟩, .regular ⟨.polynomial 11,[46, 56, 33, 6, 44, 0, 12],⟨areaIndex (0,3,7),true,(121863/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(121863/1000000)⟩, ⟨areaIndex (0,5,7),true,(2923/31250)⟩, ⟨areaIndex (2,5,8),true,(111201/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(102283/1000000)⟩, ⟨areaIndex (0,2,5),true,(96809/1000000)⟩, ⟨areaIndex (0,3,9),true,(68127/500000)⟩,
   ⟨areaIndex (2,5,7),true,(74001/500000)⟩, ⟨areaIndex (0,2,7),true,(25149/250000)⟩, ⟨areaIndex (1,2,4),true,(148011/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(204457/1000000)⟩, ⟨areaIndex (1,2,5),true,(56083/500000)⟩, ⟨areaIndex (1,5,9),true,(28729/100000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 58, 47, 68, 10, 62, 19],⟨areaIndex (0,2,8),true,(20389/200000)⟩⟩, .regular ⟨.polynomial 13,[49, 59, 40, 0, 48, 61, 16],⟨areaIndex (0,3,8),true,(117317/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 59, 45, 7, 48, 61, 26],⟨areaIndex (3,4,7),true,(9887/100000)⟩⟩, .regular ⟨.polynomial 15,[52, 68, 60, 11, 70, 46, 17],⟨areaIndex (0,1,7),true,(118037/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[69, 39, 64, 51, 3, 43, 27],⟨areaIndex (2,4,8),true,(5041/40000)⟩⟩, .regular ⟨.polynomial 17,[14, 37, 58, 65, 74, 42, 28],⟨areaIndex (1,4,8),true,(48913/500000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 63, 69, 55, 75, 39, 33],⟨areaIndex (5,7,9),true,(123931/1000000)⟩⟩, .regular ⟨.polynomial 19,[3, 64, 56],⟨areaIndex (0,1,9),true,(304037/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 65, 48],⟨areaIndex (0,2,9),true,(71649/250000)⟩⟩, .regular ⟨.polynomial 21,[7, 67, 44],⟨areaIndex (0,3,5),true,(303317/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 13, 42],⟨areaIndex (1,4,5),true,(293109/1000000)⟩⟩, .regular ⟨.polynomial 23,[57, 54, 8],⟨areaIndex (2,3,4),true,(28487/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(28487/100000)⟩, ⟨areaIndex (1,4,5),true,(293109/1000000)⟩, ⟨areaIndex (0,3,5),true,(303317/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(71649/250000)⟩, ⟨areaIndex (0,1,9),true,(304037/1000000)⟩, ⟨areaIndex (5,7,9),true,(123931/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(48913/500000)⟩, ⟨areaIndex (2,4,8),true,(5041/40000)⟩, ⟨areaIndex (0,1,7),true,(118037/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(9887/100000)⟩, ⟨areaIndex (0,3,8),true,(117317/1000000)⟩, ⟨areaIndex (0,2,8),true,(20389/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[18, 52, 5],⟨areaIndex (2,5,9),true,(364933/1000000)⟩⟩, .regular ⟨.polynomial 25,[44],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (4,5,9),false,(635067/1000000)⟩⟩, .regular ⟨.polynomial 26,[54],⟨areaIndex (3,5,9),false,(78677/100000)⟩⟩,
   .regular ⟨.polynomial 27,[72],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 28,[78],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 29,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 29,[66],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(71513/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[47, 70, 78, 17, 3, 4, 7],⟨areaIndex (2,5,7),false,(209703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[46, 62, 79, 29, 86, 10, 58],⟨areaIndex (3,4,7),true,(129631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[47, 63, 80, 30, 13, 70, 57],⟨areaIndex (3,5,7),true,(86523/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(86523/250000)⟩, ⟨areaIndex (3,4,7),true,(129631/1000000)⟩, ⟨areaIndex (2,5,7),false,(209703/500000)⟩,
   ⟨areaIndex (2,4,5),false,(71513/100000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(78677/100000)⟩,
   ⟨areaIndex (4,5,9),false,(635067/1000000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(364933/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[48, 64, 81, 31, 85, 68, 55],⟨areaIndex (4,5,7),true,(288637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[49, 65, 82, 32, 83, 27, 53],⟨areaIndex (5,7,8),true,(95779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[49, 61, 84, 24, 83, 59, 19],⟨areaIndex (7,8,9),true,(97217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[49, 59, 85, 87, 34, 70, 33],⟨areaIndex (2,7,8),true,(316/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[50, 60, 86, 88, 28, 5, 4],⟨areaIndex (3,7,8),true,(151959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[49, 75, 81, 84, 23, 24, 66],⟨areaIndex (4,7,8),true,(12259/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[48, 62, 33, 24, 81, 66, 64],⟨areaIndex (3,8,9),true,(135603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[47, 8, 74, 77, 13, 21, 92],⟨areaIndex (0,5,7),true,(282473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[48, 9, 75, 78, 15, 85, 21],⟨areaIndex (1,5,7),true,(163983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[49, 10, 76, 79, 14, 72],⟨areaIndex (3,5,7),false,(317297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[50, 11, 77, 80, 13, 14],⟨areaIndex (4,5,7),false,(110907/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[21, 28, 75, 41, 105, 104, 27],⟨areaIndex (0,1,7),true,(426/3125)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(426/3125)⟩, ⟨areaIndex (4,5,7),false,(110907/200000)⟩, ⟨areaIndex (3,5,7),false,(317297/500000)⟩,
   ⟨areaIndex (1,5,7),true,(163983/500000)⟩, ⟨areaIndex (0,5,7),true,(282473/1000000)⟩, ⟨areaIndex (3,8,9),true,(135603/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(12259/125000)⟩, ⟨areaIndex (3,7,8),true,(151959/1000000)⟩, ⟨areaIndex (2,7,8),true,(316/3125)⟩,
   ⟨areaIndex (7,8,9),true,(97217/1000000)⟩, ⟨areaIndex (5,7,8),true,(95779/1000000)⟩, ⟨areaIndex (4,5,7),true,(288637/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 10, 7, 71, 89, 3],⟨areaIndex (1,5,8),true,(6989/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 11, 8, 72, 84, 43],⟨areaIndex (2,5,8),true,(63217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 12, 8, 70, 99, 6],⟨areaIndex (0,5,8),true,(95561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[24, 67, 69, 71, 104, 21, 30],⟨areaIndex (0,2,8),true,(293453/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 14],⟨areaIndex (2,3,5),true,(703749/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 98, 90],⟨areaIndex (0,1,9),true,(4029/12500)⟩⟩,
   .regular ⟨.polynomial 33,[102, 3, 74],⟨areaIndex (0,4,5),true,(281561/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 92, 36],⟨areaIndex (1,5,9),true,(544897/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[90, 87, 21],⟨areaIndex (2,3,4),true,(315631/1000000)⟩⟩, .regular ⟨.polynomial 35,[40, 7, 77],⟨areaIndex (2,4,5),true,(345459/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 86, 19],⟨areaIndex (2,8,9),true,(291337/1000000)⟩⟩, .regular ⟨.polynomial 37,[82, 16, 75],⟨areaIndex (3,5,9),true,(321603/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(321603/1000000)⟩, ⟨areaIndex (2,8,9),true,(291337/1000000)⟩, ⟨areaIndex (2,4,5),true,(345459/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(315631/1000000)⟩, ⟨areaIndex (1,5,9),true,(544897/1000000)⟩, ⟨areaIndex (0,4,5),true,(281561/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(4029/12500)⟩, ⟨areaIndex (2,3,5),true,(703749/1000000)⟩, ⟨areaIndex (0,2,8),true,(293453/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(95561/1000000)⟩, ⟨areaIndex (2,5,8),true,(63217/500000)⟩, ⟨areaIndex (1,5,8),true,(6989/50000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[7, 91, 94, 2, 64],⟨areaIndex (2,5,7),true,(74937/500000)⟩⟩, .regular ⟨.polynomial 38,[114, 88, 6, 4, 28],⟨areaIndex (0,3,4),true,(172401/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[32, 89, 7, 9, 29],⟨areaIndex (0,3,5),true,(156681/500000)⟩⟩, .regular ⟨.polynomial 40,[33, 82, 8, 38, 30],⟨areaIndex (0,5,9),true,(25253/100000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 26, 20, 84, 17],⟨areaIndex (0,5,8),true,(24001/250000)⟩⟩, .regular ⟨.polynomial 42,[12, 27, 4, 88, 19],⟨areaIndex (2,5,8),true,(6409/50000)⟩⟩,
   .regular ⟨.polynomial 43,[100, 29, 97, 30, 32],⟨areaIndex (3,4,7),true,(70373/500000)⟩⟩, .regular ⟨.polynomial 44,[108, 112, 7, 19, 106, 23, 72],⟨areaIndex (0,3,7),true,(187383/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 3, 95, 16, 15, 116, 35],⟨areaIndex (0,3,8),true,(86027/500000)⟩⟩, .regular ⟨.polynomial 45,[39, 106, 8, 15, 25, 111, 74],⟨areaIndex (0,2,7),true,(21027/200000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 103, 115, 17, 6, 104, 83],⟨areaIndex (5,7,9),true,(131971/1000000)⟩⟩, .regular ⟨.polynomial 47,[34, 104, 0, 14, 90, 105, 40],⟨areaIndex (4,7,9),true,(1627/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(1627/15625)⟩, ⟨areaIndex (5,7,9),true,(131971/1000000)⟩, ⟨areaIndex (0,2,7),true,(21027/200000)⟩,
   ⟨areaIndex (0,3,8),true,(86027/500000)⟩, ⟨areaIndex (0,3,7),true,(187383/1000000)⟩, ⟨areaIndex (3,4,7),true,(70373/500000)⟩,
   ⟨areaIndex (2,5,8),true,(6409/50000)⟩, ⟨areaIndex (0,5,8),true,(24001/250000)⟩, ⟨areaIndex (0,5,9),true,(25253/100000)⟩,
   ⟨areaIndex (0,3,5),true,(156681/500000)⟩, ⟨areaIndex (0,3,4),true,(172401/1000000)⟩, ⟨areaIndex (2,5,7),true,(74937/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[109, 42, 117, 43, 18, 11, 46],⟨areaIndex (0,1,7),true,(5559/40000)⟩⟩, .regular ⟨.polynomial 16,[126, 96, 121, 20, 21, 100, 84],⟨areaIndex (2,4,8),true,(147777/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 14, 15, 101, 104, 97, 43],⟨areaIndex (4,8,9),true,(55439/500000)⟩⟩, .regular ⟨.polynomial 50,[132, 0, 19, 123, 21, 95, 84],⟨areaIndex (1,4,8),true,(105711/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 0, 20, 101, 115, 96, 83],⟨areaIndex (4,8,9),true,(55871/500000)⟩⟩, .regular ⟨.polynomial 52,[24, 122, 14, 105, 47, 98, 90],⟨areaIndex (5,7,9),true,(138081/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 123, 115],⟨areaIndex (0,1,9),true,(12999/40000)⟩⟩, .regular ⟨.polynomial 53,[9, 11, 113],⟨areaIndex (0,2,3),true,(192759/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 125, 108],⟨areaIndex (0,2,9),true,(58227/200000)⟩⟩, .regular ⟨.polynomial 21,[12, 16, 104],⟨areaIndex (0,3,5),true,(180529/500000)⟩⟩,
   .regular ⟨.polynomial 54,[130, 17, 102],⟨areaIndex (0,4,5),true,(70501/250000)⟩⟩, .regular ⟨.polynomial 22,[7, 34, 103],⟨areaIndex (1,4,5),true,(338491/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(338491/1000000)⟩, ⟨areaIndex (0,4,5),true,(70501/250000)⟩, ⟨areaIndex (0,3,5),true,(180529/500000)⟩,
   ⟨areaIndex (0,2,9),true,(58227/200000)⟩, ⟨areaIndex (0,2,3),true,(192759/500000)⟩, ⟨areaIndex (0,1,9),true,(12999/40000)⟩,
   ⟨areaIndex (5,7,9),true,(138081/1000000)⟩, ⟨areaIndex (4,8,9),true,(55871/500000)⟩, ⟨areaIndex (1,4,8),true,(105711/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(55439/500000)⟩, ⟨areaIndex (2,4,8),true,(147777/1000000)⟩, ⟨areaIndex (0,1,7),true,(5559/40000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[118, 115, 17],⟨areaIndex (2,3,4),true,(163373/500000)⟩⟩, .regular ⟨.polynomial 55,[11, 19, 105],⟨areaIndex (2,4,5),true,(368957/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[117, 114, 14],⟨areaIndex (2,4,9),true,(18133/62500)⟩⟩, .regular ⟨.polynomial 24,[26, 115, 9],⟨areaIndex (2,5,9),true,(76191/200000)⟩⟩,
   .regular ⟨.polynomial 57,[108, 11, 104],⟨areaIndex (4,5,9),true,(148871/500000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (2,5,9),false,(351129/500000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (4,5,9),false,(123809/200000)⟩⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(70501/250000)⟩⟩,
   .regular ⟨.polynomial 29,[39],⟨areaIndex (3,4,5),false,(296251/1000000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(336627/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,3,4),false,(631043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[109, 132, 140, 22, 3, 66, 5],⟨areaIndex (2,5,7),false,(50733/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(50733/125000)⟩, ⟨areaIndex (2,3,4),false,(631043/1000000)⟩, ⟨areaIndex (2,4,5),false,(336627/500000)⟩,
   ⟨areaIndex (3,4,5),false,(296251/1000000)⟩, ⟨areaIndex (0,2,5),true,(70501/250000)⟩, ⟨areaIndex (4,5,9),false,(123809/200000)⟩,
   ⟨areaIndex (2,5,9),false,(351129/500000)⟩, ⟨areaIndex (4,5,9),true,(148871/500000)⟩, ⟨areaIndex (2,5,9),true,(76191/200000)⟩,
   ⟨areaIndex (2,4,9),true,(18133/62500)⟩, ⟨areaIndex (2,4,5),true,(368957/1000000)⟩, ⟨areaIndex (2,3,4),true,(163373/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[110, 133, 141, 23, 31, 47, 112],⟨areaIndex (5,7,8),true,(100507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[110, 131, 29, 27, 145, 23, 122],⟨areaIndex (4,7,8),true,(52379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[110, 126, 143, 28, 36, 13, 122],⟨areaIndex (3,4,7),true,(17603/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[111, 127, 144, 29, 17, 46, 39],⟨areaIndex (3,5,7),true,(38599/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[110, 120, 35, 148, 20, 15, 47],⟨areaIndex (2,3,8),true,(191639/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[111, 121, 36, 149, 31, 132, 40],⟨areaIndex (2,7,8),true,(1593/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[112, 122, 37, 150, 21, 15, 14],⟨areaIndex (2,8,9),true,(302041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[113, 123, 38, 151, 35, 4, 3],⟨areaIndex (3,7,8),true,(178669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 5, 135, 138, 24, 157],⟨areaIndex (0,2,7),true,(348/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[10, 6, 136, 139, 13, 23, 22],⟨areaIndex (0,5,7),true,(146827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 7, 137, 140, 77, 147, 22],⟨areaIndex (1,5,7),true,(168103/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 8, 138, 141, 54, 21],⟨areaIndex (2,5,7),true,(15809/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(15809/100000)⟩, ⟨areaIndex (1,5,7),true,(168103/500000)⟩, ⟨areaIndex (0,5,7),true,(146827/500000)⟩,
   ⟨areaIndex (0,2,7),true,(348/3125)⟩, ⟨areaIndex (3,7,8),true,(178669/1000000)⟩, ⟨areaIndex (2,8,9),true,(302041/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(1593/15625)⟩, ⟨areaIndex (2,3,8),true,(191639/500000)⟩, ⟨areaIndex (3,5,7),true,(38599/100000)⟩,
   ⟨areaIndex (3,4,7),true,(17603/125000)⟩, ⟨areaIndex (4,7,8),true,(52379/500000)⟩, ⟨areaIndex (5,7,8),true,(100507/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 9, 139, 142, 77, 135],⟨areaIndex (3,5,7),false,(156489/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 10, 140, 143, 15, 16],⟨areaIndex (4,5,7),false,(518473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[79, 10, 2, 144, 25, 137],⟨areaIndex (3,4,7),true,(37147/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[80, 134, 45, 10, 144, 51],⟨areaIndex (3,8,9),true,(72719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[22, 34, 140, 4, 170, 169, 33],⟨areaIndex (0,1,7),true,(145221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 16, 9, 136, 154, 6],⟨areaIndex (1,5,8),true,(147523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 17, 10, 137, 61, 6],⟨areaIndex (2,5,8),true,(27297/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 18, 17, 135, 32, 9],⟨areaIndex (0,5,8),true,(5367/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[25, 132, 39, 136, 169, 24, 35],⟨areaIndex (0,2,8),true,(296611/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 20],⟨areaIndex (2,3,5),true,(709309/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 163, 155],⟨areaIndex (0,1,9),true,(331221/1000000)⟩⟩, .regular ⟨.polynomial 58,[14, 51, 153],⟨areaIndex (0,2,3),true,(391743/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(391743/1000000)⟩, ⟨areaIndex (0,1,9),true,(331221/1000000)⟩, ⟨areaIndex (2,3,5),true,(709309/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(296611/1000000)⟩, ⟨areaIndex (0,5,8),true,(5367/50000)⟩, ⟨areaIndex (2,5,8),true,(27297/200000)⟩,
   ⟨areaIndex (1,5,8),true,(147523/1000000)⟩, ⟨areaIndex (0,1,7),true,(145221/1000000)⟩, ⟨areaIndex (3,8,9),true,(72719/500000)⟩,
   ⟨areaIndex (3,4,7),true,(37147/250000)⟩, ⟨areaIndex (4,5,7),false,(518473/1000000)⟩, ⟨areaIndex (3,5,7),false,(156489/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 59,[51, 4, 143],⟨areaIndex (0,3,5),true,(186197/500000)⟩⟩, .regular ⟨.polynomial 33,[169, 5, 141],⟨areaIndex (0,4,5),true,(14667/50000)⟩⟩,
   .regular ⟨.polynomial 0,[15, 159, 44],⟨areaIndex (1,5,9),true,(567287/1000000)⟩⟩, .regular ⟨.polynomial 34,[157, 154, 12],⟨areaIndex (2,3,4),true,(83647/250000)⟩⟩,
   .regular ⟨.polynomial 35,[50, 9, 144],⟨areaIndex (2,4,5),true,(188631/500000)⟩⟩, .regular ⟨.polynomial 60,[17, 153, 47],⟨areaIndex (2,5,9),true,(389171/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[149, 14, 142],⟨areaIndex (3,5,9),true,(165719/500000)⟩⟩, .regular ⟨.polynomial 61,[147, 29, 30],⟨areaIndex (4,5,7),true,(59653/200000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 159, 181, 162, 33],⟨areaIndex (0,2,7),true,(112277/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 160, 163, 4, 34],⟨areaIndex (2,5,7),true,(160133/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 41, 8, 4, 36],⟨areaIndex (0,5,9),true,(147139/500000)⟩⟩, .regular ⟨.polynomial 41,[9, 34, 25, 151, 21],⟨areaIndex (0,5,8),true,(54769/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(54769/500000)⟩, ⟨areaIndex (0,5,9),true,(147139/500000)⟩, ⟨areaIndex (2,5,7),true,(160133/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(112277/1000000)⟩, ⟨areaIndex (4,5,7),true,(59653/200000)⟩, ⟨areaIndex (3,5,9),true,(165719/500000)⟩,
   ⟨areaIndex (2,5,9),true,(389171/1000000)⟩, ⟨areaIndex (2,4,5),true,(188631/500000)⟩, ⟨areaIndex (2,3,4),true,(83647/250000)⟩,
   ⟨areaIndex (1,5,9),true,(567287/1000000)⟩, ⟨areaIndex (0,4,5),true,(14667/50000)⟩, ⟨areaIndex (0,3,5),true,(186197/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[14, 35, 2, 155, 23],⟨areaIndex (2,5,8),true,(68841/500000)⟩⟩, .regular ⟨.polynomial 43,[167, 5, 164, 33, 37],⟨areaIndex (3,4,7),true,(15679/100000)⟩⟩,
   .regular ⟨.polynomial 44,[175, 179, 7, 21, 173, 28, 139],⟨areaIndex (0,3,7),true,(195133/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 3, 162, 18, 17, 183, 41],⟨areaIndex (0,3,8),true,(19339/100000)⟩⟩,
   .regular ⟨.polynomial 46,[30, 169, 181, 18, 5, 170, 149],⟨areaIndex (5,7,9),true,(69101/500000)⟩⟩, .regular ⟨.polynomial 47,[9, 170, 0, 13, 48, 171, 106],⟨areaIndex (4,7,9),true,(56047/500000)⟩⟩,
   .regular ⟨.polynomial 62,[161, 51, 154, 14, 11, 64, 44],⟨areaIndex (3,8,9),true,(39761/250000)⟩⟩, .regular ⟨.polynomial 48,[176, 47, 184, 110, 20, 9, 49],⟨areaIndex (0,1,7),true,(7491/50000)⟩⟩,
   .regular ⟨.polynomial 16,[193, 163, 188, 22, 23, 167, 151],⟨areaIndex (2,4,8),true,(148719/1000000)⟩⟩, .regular ⟨.polynomial 49,[0, 14, 38, 168, 54, 164, 110],⟨areaIndex (4,8,9),true,(115063/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[199, 0, 19, 190, 23, 162, 151],⟨areaIndex (1,4,8),true,(21909/200000)⟩⟩, .regular ⟨.polynomial 63,[23, 163, 25, 191, 51, 168, 154],⟨areaIndex (2,4,8),true,(149479/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(149479/1000000)⟩, ⟨areaIndex (1,4,8),true,(21909/200000)⟩, ⟨areaIndex (4,8,9),true,(115063/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(148719/1000000)⟩, ⟨areaIndex (0,1,7),true,(7491/50000)⟩, ⟨areaIndex (3,8,9),true,(39761/250000)⟩,
   ⟨areaIndex (4,7,9),true,(56047/500000)⟩, ⟨areaIndex (5,7,9),true,(69101/500000)⟩, ⟨areaIndex (0,3,8),true,(19339/100000)⟩,
   ⟨areaIndex (0,3,7),true,(195133/1000000)⟩, ⟨areaIndex (3,4,7),true,(15679/100000)⟩, ⟨areaIndex (2,5,8),true,(68841/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[17, 1, 21, 169, 183, 164, 151],⟨areaIndex (4,8,9),true,(116179/1000000)⟩⟩, .regular ⟨.polynomial 52,[27, 190, 24, 173, 53, 166, 158],⟨areaIndex (5,7,9),true,(145283/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 191, 183],⟨areaIndex (0,1,9),true,(16791/50000)⟩⟩, .regular ⟨.polynomial 53,[18, 12, 181],⟨areaIndex (0,2,3),true,(40041/100000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 193, 176],⟨areaIndex (0,2,9),true,(298277/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 17, 172],⟨areaIndex (0,3,5),true,(49491/125000)⟩⟩,
   .regular ⟨.polynomial 54,[198, 18, 170],⟨areaIndex (0,4,5),true,(147769/500000)⟩⟩, .regular ⟨.polynomial 22,[8, 37, 171],⟨areaIndex (1,4,5),true,(87517/250000)⟩⟩,
   .regular ⟨.polynomial 23,[186, 183, 18],⟨areaIndex (2,3,4),true,(34279/100000)⟩⟩, .regular ⟨.polynomial 55,[9, 20, 173],⟨areaIndex (2,4,5),true,(380161/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[185, 182, 16],⟨areaIndex (2,4,9),true,(149047/500000)⟩⟩, .regular ⟨.polynomial 24,[25, 183, 9],⟨areaIndex (2,5,9),true,(24901/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(24901/62500)⟩, ⟨areaIndex (2,4,9),true,(149047/500000)⟩, ⟨areaIndex (2,4,5),true,(380161/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(34279/100000)⟩, ⟨areaIndex (1,4,5),true,(87517/250000)⟩, ⟨areaIndex (0,4,5),true,(147769/500000)⟩,
   ⟨areaIndex (0,3,5),true,(49491/125000)⟩, ⟨areaIndex (0,2,9),true,(298277/1000000)⟩, ⟨areaIndex (0,2,3),true,(40041/100000)⟩,
   ⟨areaIndex (0,1,9),true,(16791/50000)⟩, ⟨areaIndex (5,7,9),true,(145283/1000000)⟩, ⟨areaIndex (4,8,9),true,(116179/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 64,[179, 17, 172],⟨areaIndex (3,5,9),true,(86261/250000)⟩⟩, .regular ⟨.polynomial 57,[177, 12, 173],⟨areaIndex (4,5,9),true,(302179/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (2,5,9),false,(697821/1000000)⟩⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(147769/500000)⟩⟩,
   .regular ⟨.polynomial 29,[42],⟨areaIndex (3,4,5),false,(290691/1000000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(65721/100000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,3,4),false,(619839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[177, 200, 208, 23, 31, 49, 179],⟨areaIndex (5,7,8),true,(20743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[176, 192, 209, 35, 14, 46, 7],⟨areaIndex (3,5,7),true,(81689/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[177, 193, 210, 36, 29, 64, 26],⟨areaIndex (3,7,8),true,(99267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[178, 194, 211, 37, 15, 12, 8],⟨areaIndex (4,5,7),true,(154843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[179, 195, 212, 38, 215, 23, 22],⟨areaIndex (4,7,8),true,(105899/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(105899/1000000)⟩, ⟨areaIndex (4,5,7),true,(154843/500000)⟩, ⟨areaIndex (3,7,8),true,(99267/500000)⟩,
   ⟨areaIndex (3,5,7),true,(81689/200000)⟩, ⟨areaIndex (5,7,8),true,(20743/200000)⟩, ⟨areaIndex (2,3,4),false,(619839/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(65721/100000)⟩, ⟨areaIndex (3,4,5),false,(290691/1000000)⟩, ⟨areaIndex (0,2,5),true,(147769/500000)⟩,
   ⟨areaIndex (2,5,9),false,(697821/1000000)⟩, ⟨areaIndex (4,5,9),true,(302179/1000000)⟩, ⟨areaIndex (3,5,9),true,(86261/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[178, 188, 36, 216, 20, 15, 50],⟨areaIndex (2,3,8),true,(99453/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[179, 189, 37, 217, 40, 200, 39],⟨areaIndex (2,7,8),true,(104209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[180, 190, 38, 218, 21, 15, 14],⟨areaIndex (2,8,9),true,(77783/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 37, 202, 205, 23, 224],⟨areaIndex (0,2,7),true,(115607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 38, 203, 206, 12, 22, 21],⟨areaIndex (0,5,7),true,(1553/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 39, 204, 207, 144, 214, 21],⟨areaIndex (1,5,7),true,(338977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 40, 205, 208, 56, 20],⟨areaIndex (2,5,7),true,(81731/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 41, 206, 209, 144, 202],⟨areaIndex (3,5,7),false,(155219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 42, 207, 210, 14, 15],⟨areaIndex (4,5,7),false,(503611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[14, 43, 208, 211, 18, 20, 19],⟨areaIndex (5,7,9),false,(24457/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[147, 13, 3, 212, 25, 205],⟨areaIndex (3,4,7),true,(81951/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[148, 202, 46, 10, 212, 22],⟨areaIndex (3,8,9),true,(20109/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(20109/125000)⟩, ⟨areaIndex (3,4,7),true,(81951/500000)⟩, ⟨areaIndex (5,7,9),false,(24457/62500)⟩,
   ⟨areaIndex (4,5,7),false,(503611/1000000)⟩, ⟨areaIndex (3,5,7),false,(155219/250000)⟩, ⟨areaIndex (2,5,7),true,(81731/500000)⟩,
   ⟨areaIndex (1,5,7),true,(338977/1000000)⟩, ⟨areaIndex (0,5,7),true,(1553/5000)⟩, ⟨areaIndex (0,2,7),true,(115607/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(77783/250000)⟩, ⟨areaIndex (2,7,8),true,(104209/1000000)⟩, ⟨areaIndex (2,3,8),true,(99453/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[21, 34, 208, 5, 238, 237, 33],⟨areaIndex (0,1,7),true,(149879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 17, 15, 204, 222, 7],⟨areaIndex (1,5,8),true,(30457/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 18, 16, 205, 64, 7],⟨areaIndex (2,5,8),true,(35743/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[155, 199, 3, 206, 35, 23, 34],⟨areaIndex (0,2,8),true,(154129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 20, 16, 204, 33, 11],⟨areaIndex (0,5,8),true,(118221/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 21],⟨areaIndex (2,3,5),true,(357387/500000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 231, 223],⟨areaIndex (0,1,9),true,(335879/1000000)⟩⟩, .regular ⟨.polynomial 58,[15, 52, 221],⟨areaIndex (0,2,3),true,(20187/50000)⟩⟩,
   .regular ⟨.polynomial 59,[52, 3, 211],⟨areaIndex (0,3,5),true,(404611/1000000)⟩⟩, .regular ⟨.polynomial 33,[237, 4, 209],⟨areaIndex (0,4,5),true,(304221/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 227, 44],⟨areaIndex (1,5,9),true,(28863/50000)⟩⟩, .regular ⟨.polynomial 34,[225, 222, 12],⟨areaIndex (2,3,4),true,(174951/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(174951/500000)⟩, ⟨areaIndex (1,5,9),true,(28863/50000)⟩, ⟨areaIndex (0,4,5),true,(304221/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(404611/1000000)⟩, ⟨areaIndex (0,2,3),true,(20187/50000)⟩, ⟨areaIndex (0,1,9),true,(335879/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(357387/500000)⟩, ⟨areaIndex (0,5,8),true,(118221/1000000)⟩, ⟨areaIndex (0,2,8),true,(154129/500000)⟩,
   ⟨areaIndex (2,5,8),true,(35743/250000)⟩, ⟨areaIndex (1,5,8),true,(30457/200000)⟩, ⟨areaIndex (0,1,7),true,(149879/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[48, 9, 212],⟨areaIndex (2,4,5),true,(385451/1000000)⟩⟩, .regular ⟨.polynomial 37,[216, 13, 209],⟨areaIndex (3,5,9),true,(43359/125000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 225, 228, 1, 31],⟨areaIndex (2,5,7),true,(41269/250000)⟩⟩, .regular ⟨.polynomial 65,[3, 30, 229, 222, 164],⟨areaIndex (3,4,7),true,(33421/200000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 32, 23, 216, 19],⟨areaIndex (0,5,8),true,(120009/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 33, 2, 220, 21],⟨areaIndex (2,5,8),true,(72063/500000)⟩⟩,
   .regular ⟨.polynomial 66,[25, 235, 243, 24, 20],⟨areaIndex (0,1,7),true,(154379/1000000)⟩⟩, .regular ⟨.polynomial 44,[240, 244, 5, 0, 238, 26, 204],⟨areaIndex (0,3,7),true,(41149/200000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 3, 227, 16, 14, 248, 38],⟨areaIndex (0,3,8),true,(208659/1000000)⟩⟩, .regular ⟨.polynomial 45,[41, 238, 6, 14, 28, 243, 206],⟨areaIndex (0,2,7),true,(23389/200000)⟩⟩,
   .regular ⟨.polynomial 47,[35, 235, 56, 10, 44, 236, 171],⟨areaIndex (4,7,9),true,(23757/200000)⟩⟩, .regular ⟨.polynomial 62,[226, 48, 219, 11, 9, 59, 41],⟨areaIndex (3,8,9),true,(17059/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(17059/100000)⟩, ⟨areaIndex (4,7,9),true,(23757/200000)⟩, ⟨areaIndex (0,2,7),true,(23389/200000)⟩,
   ⟨areaIndex (0,3,8),true,(208659/1000000)⟩, ⟨areaIndex (0,3,7),true,(41149/200000)⟩, ⟨areaIndex (0,1,7),true,(154379/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(72063/500000)⟩, ⟨areaIndex (0,5,8),true,(120009/1000000)⟩, ⟨areaIndex (3,4,7),true,(33421/200000)⟩,
   ⟨areaIndex (2,5,7),true,(41269/250000)⟩, ⟨areaIndex (3,5,9),true,(43359/125000)⟩, ⟨areaIndex (2,4,5),true,(385451/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 48,[241, 44, 249, 175, 17, 9, 45],⟨areaIndex (0,1,7),true,(6241/40000)⟩⟩, .regular ⟨.polynomial 16,[258, 228, 253, 19, 21, 232, 216],⟨areaIndex (2,4,8),true,(150569/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 12, 35, 233, 51, 229, 175],⟨areaIndex (4,8,9),true,(2401/20000)⟩⟩, .regular ⟨.polynomial 50,[264, 0, 16, 255, 20, 227, 216],⟨areaIndex (1,4,8),true,(55833/500000)⟩⟩,
   .regular ⟨.polynomial 63,[20, 228, 22, 256, 48, 233, 219],⟨areaIndex (2,4,8),true,(152829/1000000)⟩⟩, .regular ⟨.polynomial 52,[23, 254, 20, 237, 49, 230, 222],⟨areaIndex (5,7,9),true,(150739/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 255, 247],⟨areaIndex (0,1,9),true,(13681/40000)⟩⟩, .regular ⟨.polynomial 53,[9, 11, 245],⟨areaIndex (0,2,3),true,(41569/100000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 257, 240],⟨areaIndex (0,2,9),true,(60589/200000)⟩⟩, .regular ⟨.polynomial 21,[12, 16, 236],⟨areaIndex (0,3,5),true,(105417/250000)⟩⟩,
   .regular ⟨.polynomial 54,[262, 17, 234],⟨areaIndex (0,4,5),true,(306009/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 33, 235],⟨areaIndex (1,4,5),true,(356951/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(356951/1000000)⟩, ⟨areaIndex (0,4,5),true,(306009/1000000)⟩, ⟨areaIndex (0,3,5),true,(105417/250000)⟩,
   ⟨areaIndex (0,2,9),true,(60589/200000)⟩, ⟨areaIndex (0,2,3),true,(41569/100000)⟩, ⟨areaIndex (0,1,9),true,(13681/40000)⟩,
   ⟨areaIndex (5,7,9),true,(150739/1000000)⟩, ⟨areaIndex (2,4,8),true,(152829/1000000)⟩, ⟨areaIndex (1,4,8),true,(55833/500000)⟩,
   ⟨areaIndex (4,8,9),true,(2401/20000)⟩, ⟨areaIndex (2,4,8),true,(150569/1000000)⟩, ⟨areaIndex (0,1,7),true,(6241/40000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 23,[250, 247, 20],⟨areaIndex (2,3,4),true,(70621/200000)⟩⟩, .regular ⟨.polynomial 55,[8, 19, 237],⟨areaIndex (2,4,5),true,(77991/200000)⟩⟩,
   .regular ⟨.polynomial 56,[249, 246, 15],⟨areaIndex (2,4,9),true,(60957/200000)⟩⟩, .regular ⟨.polynomial 24,[24, 247, 9],⟨areaIndex (2,5,9),true,(81763/200000)⟩⟩,
   .regular ⟨.polynomial 64,[243, 16, 236],⟨areaIndex (3,5,9),true,(35659/100000)⟩⟩, .regular ⟨.polynomial 57,[241, 14, 237],⟨areaIndex (4,5,9),true,(6121/20000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (2,5,9),false,(13879/20000)⟩⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(306009/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[38],⟨areaIndex (3,4,5),false,(142613/500000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(129379/200000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,3,4),false,(122009/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[241, 264, 272, 22, 30, 45, 243],⟨areaIndex (5,7,8),true,(26503/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(26503/250000)⟩, ⟨areaIndex (2,3,4),false,(122009/200000)⟩, ⟨areaIndex (2,4,5),false,(129379/200000)⟩,
   ⟨areaIndex (3,4,5),false,(142613/500000)⟩, ⟨areaIndex (0,2,5),true,(306009/1000000)⟩, ⟨areaIndex (2,5,9),false,(13879/20000)⟩,
   ⟨areaIndex (4,5,9),true,(6121/20000)⟩, ⟨areaIndex (3,5,9),true,(35659/100000)⟩, ⟨areaIndex (2,5,9),true,(81763/200000)⟩,
   ⟨areaIndex (2,4,9),true,(60957/200000)⟩, ⟨areaIndex (2,4,5),true,(77991/200000)⟩, ⟨areaIndex (2,3,4),true,(70621/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[240, 256, 273, 26, 14, 42, 7],⟨areaIndex (3,5,7),true,(42123/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[241, 257, 274, 27, 28, 60, 25],⟨areaIndex (3,7,8),true,(42221/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[242, 258, 275, 28, 15, 12, 8],⟨areaIndex (4,5,7),true,(318837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[243, 259, 276, 29, 279, 22, 24],⟨areaIndex (4,7,8),true,(107331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[242, 252, 35, 280, 30, 263, 37],⟨areaIndex (2,7,8),true,(6591/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[243, 253, 36, 281, 20, 14, 13],⟨areaIndex (2,8,9),true,(316987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 38, 265, 268, 22, 287],⟨areaIndex (0,2,7),true,(7487/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 39, 266, 269, 11, 21, 20],⟨areaIndex (0,5,7),true,(8091/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 40, 267, 270, 207, 277, 20],⟨areaIndex (1,5,7),true,(34099/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 41, 268, 271, 51, 19],⟨areaIndex (2,5,7),true,(168413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 42, 269, 272, 207, 265],⟨areaIndex (3,5,7),false,(616283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 43, 270, 273, 13, 14],⟨areaIndex (4,5,7),false,(246571/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(246571/500000)⟩, ⟨areaIndex (3,5,7),false,(616283/1000000)⟩, ⟨areaIndex (2,5,7),true,(168413/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(34099/100000)⟩, ⟨areaIndex (0,5,7),true,(8091/25000)⟩, ⟨areaIndex (0,2,7),true,(7487/62500)⟩,
   ⟨areaIndex (2,8,9),true,(316987/1000000)⟩, ⟨areaIndex (2,7,8),true,(6591/62500)⟩, ⟨areaIndex (4,7,8),true,(107331/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(318837/1000000)⟩, ⟨areaIndex (3,7,8),true,(42221/200000)⟩, ⟨areaIndex (3,5,7),true,(42123/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[13, 44, 271, 274, 17, 19, 18],⟨areaIndex (5,7,9),false,(7627/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[210, 12, 3, 275, 24, 268],⟨areaIndex (3,4,7),true,(6941/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 14, 12, 265, 283, 5],⟨areaIndex (1,5,8),true,(155989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 15, 13, 266, 57, 5],⟨areaIndex (2,5,8),true,(9273/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[216, 260, 40, 267, 32, 20, 31],⟨areaIndex (0,2,8),true,(39617/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 17, 13, 265, 30, 9],⟨areaIndex (0,5,8),true,(126817/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 18],⟨areaIndex (2,3,5),true,(359159/500000)⟩⟩, .regular ⟨.polynomial 58,[12, 47, 281],⟨areaIndex (0,2,3),true,(418537/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[47, 2, 271],⟨areaIndex (0,3,5),true,(107119/250000)⟩⟩, .regular ⟨.polynomial 33,[297, 3, 269],⟨areaIndex (0,4,5),true,(312817/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 287, 40],⟨areaIndex (1,5,9),true,(584729/1000000)⟩⟩, .regular ⟨.polynomial 34,[285, 282, 9],⟨areaIndex (2,3,4),true,(14381/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(14381/40000)⟩, ⟨areaIndex (1,5,9),true,(584729/1000000)⟩, ⟨areaIndex (0,4,5),true,(312817/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(107119/250000)⟩, ⟨areaIndex (0,2,3),true,(418537/1000000)⟩, ⟨areaIndex (2,3,5),true,(359159/500000)⟩,
   ⟨areaIndex (0,5,8),true,(126817/1000000)⟩, ⟨areaIndex (0,2,8),true,(39617/125000)⟩, ⟨areaIndex (2,5,8),true,(9273/62500)⟩,
   ⟨areaIndex (1,5,8),true,(155989/1000000)⟩, ⟨areaIndex (3,4,7),true,(6941/40000)⟩, ⟨areaIndex (5,7,9),false,(7627/20000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 67,[286, 19, 22],⟨areaIndex (2,3,8),true,(409561/1000000)⟩⟩, .regular ⟨.polynomial 35,[44, 9, 273],⟨areaIndex (2,4,5),true,(394197/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 285, 288, 0, 27],⟨areaIndex (2,5,7),true,(106/625)⟩⟩, .regular ⟨.polynomial 65,[3, 26, 289, 282, 224],⟨areaIndex (3,4,7),true,(88253/500000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 28, 20, 276, 16],⟨areaIndex (0,5,8),true,(128281/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 29, 2, 280, 18],⟨areaIndex (2,5,8),true,(149157/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[22, 295, 303, 21, 17],⟨areaIndex (0,1,7),true,(162083/1000000)⟩⟩, .regular ⟨.polynomial 44,[300, 304, 38, 0, 298, 23, 264],⟨areaIndex (0,3,7),true,(26749/125000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 3, 287, 15, 13, 308, 34],⟨areaIndex (0,3,8),true,(110063/500000)⟩⟩, .regular ⟨.polynomial 45,[37, 298, 6, 50, 25, 303, 266],⟨areaIndex (0,2,7),true,(121911/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[31, 295, 52, 10, 40, 296, 231],⟨areaIndex (4,7,9),true,(7739/62500)⟩⟩, .regular ⟨.polynomial 62,[286, 44, 279, 11, 42, 54, 37],⟨areaIndex (3,8,9),true,(44937/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(44937/250000)⟩, ⟨areaIndex (4,7,9),true,(7739/62500)⟩, ⟨areaIndex (0,2,7),true,(121911/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(110063/500000)⟩, ⟨areaIndex (0,3,7),true,(26749/125000)⟩, ⟨areaIndex (0,1,7),true,(162083/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(149157/1000000)⟩, ⟨areaIndex (0,5,8),true,(128281/1000000)⟩, ⟨areaIndex (3,4,7),true,(88253/500000)⟩,
   ⟨areaIndex (2,5,7),true,(106/625)⟩, ⟨areaIndex (2,4,5),true,(394197/1000000)⟩, ⟨areaIndex (2,3,8),true,(409561/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 49,[55, 43, 30, 291, 45, 287, 233],⟨areaIndex (4,8,9),true,(123839/1000000)⟩⟩, .regular ⟨.polynomial 50,[322, 0, 14, 313, 54, 285, 274],⟨areaIndex (1,4,8),true,(113547/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[18, 286, 19, 314, 42, 291, 277],⟨areaIndex (2,4,8),true,(155943/1000000)⟩⟩, .regular ⟨.polynomial 52,[20, 312, 18, 295, 43, 288, 280],⟨areaIndex (5,7,9),true,(6191/40000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 313, 305],⟨areaIndex (0,1,9),true,(348083/1000000)⟩⟩, .regular ⟨.polynomial 53,[7, 9, 303],⟨areaIndex (0,2,3),true,(428903/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 315, 298],⟨areaIndex (0,2,9),true,(307911/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 14, 294],⟨areaIndex (0,3,5),true,(441407/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[320, 15, 292],⟨areaIndex (0,4,5),true,(314281/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 30, 293],⟨areaIndex (1,4,5),true,(45317/125000)⟩⟩,
   .regular ⟨.polynomial 23,[308, 305, 18],⟨areaIndex (2,3,4),true,(181253/500000)⟩⟩, .regular ⟨.polynomial 55,[8, 17, 295],⟨areaIndex (2,4,5),true,(3981/10000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(3981/10000)⟩, ⟨areaIndex (2,3,4),true,(181253/500000)⟩, ⟨areaIndex (1,4,5),true,(45317/125000)⟩,
   ⟨areaIndex (0,4,5),true,(314281/1000000)⟩, ⟨areaIndex (0,3,5),true,(441407/1000000)⟩, ⟨areaIndex (0,2,9),true,(307911/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(428903/1000000)⟩, ⟨areaIndex (0,1,9),true,(348083/1000000)⟩, ⟨areaIndex (5,7,9),true,(6191/40000)⟩,
   ⟨areaIndex (2,4,8),true,(155943/1000000)⟩, ⟨areaIndex (1,4,8),true,(113547/1000000)⟩, ⟨areaIndex (4,8,9),true,(123839/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 56,[307, 304, 13],⟨areaIndex (2,4,9),true,(4841/15625)⟩⟩, .regular ⟨.polynomial 24,[22, 305, 9],⟨areaIndex (2,5,9),true,(3339/8000)⟩⟩,
   .regular ⟨.polynomial 64,[301, 14, 294],⟨areaIndex (3,5,9),true,(91437/250000)⟩⟩, .regular ⟨.polynomial 57,[299, 14, 295],⟨areaIndex (4,5,9),true,(309839/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (2,5,9),false,(690161/1000000)⟩⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(314281/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[35],⟨areaIndex (3,4,5),false,(140841/500000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(318747/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,3,4),false,(6019/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[299, 322, 330, 26, 28, 42, 301],⟨areaIndex (5,7,8),true,(53909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[298, 314, 331, 24, 14, 39, 7],⟨areaIndex (3,5,7),true,(431147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[299, 315, 332, 25, 26, 34, 23],⟨areaIndex (3,7,8),true,(221011/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(221011/1000000)⟩, ⟨areaIndex (3,5,7),true,(431147/1000000)⟩, ⟨areaIndex (5,7,8),true,(53909/500000)⟩,
   ⟨areaIndex (2,3,4),false,(6019/10000)⟩, ⟨areaIndex (2,4,5),false,(318747/500000)⟩, ⟨areaIndex (3,4,5),false,(140841/500000)⟩,
   ⟨areaIndex (0,2,5),true,(314281/1000000)⟩, ⟨areaIndex (2,5,9),false,(690161/1000000)⟩, ⟨areaIndex (4,5,9),true,(309839/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(91437/250000)⟩, ⟨areaIndex (2,5,9),true,(3339/8000)⟩, ⟨areaIndex (2,4,9),true,(4841/15625)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[300, 316, 333, 26, 15, 12, 8],⟨areaIndex (4,5,7),true,(80999/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[301, 317, 334, 27, 337, 22, 24],⟨areaIndex (4,7,8),true,(54393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[300, 310, 33, 338, 28, 321, 35],⟨areaIndex (2,7,8),true,(106687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[301, 311, 34, 339, 20, 14, 13],⟨areaIndex (2,8,9),true,(322453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 36, 323, 326, 22, 345],⟨areaIndex (0,2,7),true,(24691/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 37, 324, 327, 11, 21, 20],⟨areaIndex (0,5,7),true,(333923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 38, 325, 328, 265, 335, 20],⟨areaIndex (1,5,7),true,(342691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 39, 326, 329, 48, 19],⟨areaIndex (2,5,7),true,(86249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 40, 327, 330, 265, 323],⟨areaIndex (3,5,7),false,(612349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 41, 328, 331, 13, 14],⟨areaIndex (4,5,7),false,(242009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[13, 42, 329, 332, 17, 19, 18],⟨areaIndex (5,7,9),false,(186251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[268, 12, 3, 333, 24, 326],⟨areaIndex (3,4,7),true,(90927/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(90927/500000)⟩, ⟨areaIndex (5,7,9),false,(186251/500000)⟩, ⟨areaIndex (4,5,7),false,(242009/500000)⟩,
   ⟨areaIndex (3,5,7),false,(612349/1000000)⟩, ⟨areaIndex (2,5,7),true,(86249/500000)⟩, ⟨areaIndex (1,5,7),true,(342691/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(333923/1000000)⟩, ⟨areaIndex (0,2,7),true,(24691/200000)⟩, ⟨areaIndex (2,8,9),true,(322453/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(106687/1000000)⟩, ⟨areaIndex (4,7,8),true,(54393/500000)⟩, ⟨areaIndex (4,5,7),true,(80999/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 14, 12, 323, 341, 5],⟨areaIndex (1,5,8),true,(79521/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 15, 13, 324, 54, 5],⟨areaIndex (2,5,8),true,(76337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[274, 318, 38, 325, 32, 20, 31],⟨areaIndex (0,2,8),true,(80917/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 17, 13, 323, 30, 9],⟨areaIndex (0,5,8),true,(16771/125000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 18],⟨areaIndex (2,3,5),true,(144271/200000)⟩⟩, .regular ⟨.polynomial 58,[12, 45, 339],⟨areaIndex (0,2,3),true,(430447/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[45, 2, 329],⟨areaIndex (0,3,5),true,(223647/500000)⟩⟩, .regular ⟨.polynomial 33,[355, 3, 327],⟨areaIndex (0,4,5),true,(40021/125000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 345, 40],⟨areaIndex (1,5,9),true,(295233/500000)⟩⟩, .regular ⟨.polynomial 34,[343, 340, 9],⟨areaIndex (2,3,4),true,(183927/500000)⟩⟩,
   .regular ⟨.polynomial 67,[344, 19, 22],⟨areaIndex (2,3,8),true,(210349/500000)⟩⟩, .regular ⟨.polynomial 35,[44, 9, 331],⟨areaIndex (2,4,5),true,(401617/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(401617/1000000)⟩, ⟨areaIndex (2,3,8),true,(210349/500000)⟩, ⟨areaIndex (2,3,4),true,(183927/500000)⟩,
   ⟨areaIndex (1,5,9),true,(295233/500000)⟩, ⟨areaIndex (0,4,5),true,(40021/125000)⟩, ⟨areaIndex (0,3,5),true,(223647/500000)⟩,
   ⟨areaIndex (0,2,3),true,(430447/1000000)⟩, ⟨areaIndex (2,3,5),true,(144271/200000)⟩, ⟨areaIndex (0,5,8),true,(16771/125000)⟩,
   ⟨areaIndex (0,2,8),true,(80917/250000)⟩, ⟨areaIndex (2,5,8),true,(76337/500000)⟩, ⟨areaIndex (1,5,8),true,(79521/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 5,[7, 343, 346, 0, 27],⟨areaIndex (2,5,7),true,(173511/1000000)⟩⟩, .regular ⟨.polynomial 65,[3, 26, 347, 340, 282],⟨areaIndex (3,4,7),true,(184397/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 28, 20, 334, 16],⟨areaIndex (0,5,8),true,(135479/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 29, 2, 338, 18],⟨areaIndex (2,5,8),true,(76681/500000)⟩⟩,
   .regular ⟨.polynomial 66,[22, 353, 361, 21, 17],⟨areaIndex (0,1,7),true,(6757/40000)⟩⟩, .regular ⟨.polynomial 68,[23, 345, 362, 4, 18],⟨areaIndex (0,2,7),true,(126687/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[359, 363, 39, 1, 357, 24, 323],⟨areaIndex (0,3,7),true,(110581/500000)⟩⟩, .regular ⟨.polynomial 13,[9, 4, 346, 16, 14, 367, 35],⟨areaIndex (0,3,8),true,(230627/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[31, 353, 52, 10, 40, 354, 289],⟨areaIndex (4,7,9),true,(127763/1000000)⟩⟩, .regular ⟨.polynomial 62,[344, 44, 337, 11, 42, 54, 37],⟨areaIndex (3,8,9),true,(188331/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[55, 43, 30, 349, 45, 345, 291],⟨areaIndex (4,8,9),true,(25543/200000)⟩⟩, .regular ⟨.polynomial 50,[380, 0, 14, 371, 54, 343, 332],⟨areaIndex (1,4,8),true,(2881/25000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(2881/25000)⟩, ⟨areaIndex (4,8,9),true,(25543/200000)⟩, ⟨areaIndex (3,8,9),true,(188331/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(127763/1000000)⟩, ⟨areaIndex (0,3,8),true,(230627/1000000)⟩, ⟨areaIndex (0,3,7),true,(110581/500000)⟩,
   ⟨areaIndex (0,2,7),true,(126687/1000000)⟩, ⟨areaIndex (0,1,7),true,(6757/40000)⟩, ⟨areaIndex (2,5,8),true,(76681/500000)⟩,
   ⟨areaIndex (0,5,8),true,(135479/1000000)⟩, ⟨areaIndex (3,4,7),true,(184397/1000000)⟩, ⟨areaIndex (2,5,7),true,(173511/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 63,[18, 344, 19, 372, 42, 349, 335],⟨areaIndex (2,4,8),true,(39613/250000)⟩⟩, .regular ⟨.polynomial 52,[20, 370, 18, 353, 43, 346, 338],⟨areaIndex (5,7,9),true,(4937/31250)⟩⟩,
   .regular ⟨.polynomial 19,[9, 371, 363],⟨areaIndex (0,1,9),true,(14197/40000)⟩⟩, .regular ⟨.polynomial 53,[9, 8, 361],⟨areaIndex (0,2,3),true,(440849/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 373, 356],⟨areaIndex (0,2,9),true,(312687/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 14, 352],⟨areaIndex (0,3,5),true,(229553/500000)⟩⟩,
   .regular ⟨.polynomial 54,[378, 15, 350],⟨areaIndex (0,4,5),true,(321479/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 30, 351],⟨areaIndex (1,4,5),true,(183641/500000)⟩⟩,
   .regular ⟨.polynomial 23,[366, 363, 18],⟨areaIndex (2,3,4),true,(370397/1000000)⟩⟩, .regular ⟨.polynomial 55,[8, 17, 353],⟨areaIndex (2,4,5),true,(202407/500000)⟩⟩,
   .regular ⟨.polynomial 56,[365, 362, 13],⟨areaIndex (2,4,9),true,(313763/1000000)⟩⟩, .regular ⟨.polynomial 24,[22, 363, 9],⟨areaIndex (2,5,9),true,(84899/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(84899/200000)⟩, ⟨areaIndex (2,4,9),true,(313763/1000000)⟩, ⟨areaIndex (2,4,5),true,(202407/500000)⟩,
   ⟨areaIndex (2,3,4),true,(370397/1000000)⟩, ⟨areaIndex (1,4,5),true,(183641/500000)⟩, ⟨areaIndex (0,4,5),true,(321479/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(229553/500000)⟩, ⟨areaIndex (0,2,9),true,(312687/1000000)⟩, ⟨areaIndex (0,2,3),true,(440849/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(14197/40000)⟩, ⟨areaIndex (5,7,9),true,(4937/31250)⟩, ⟨areaIndex (2,4,8),true,(39613/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 64,[359, 14, 352],⟨areaIndex (3,5,9),true,(374331/1000000)⟩⟩, .regular ⟨.polynomial 57,[357, 14, 353],⟨areaIndex (4,5,9),true,(62743/200000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (2,5,9),false,(137257/200000)⟩⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(321479/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[35],⟨areaIndex (3,4,5),false,(55729/200000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(629603/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,3,4),false,(297593/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[357, 380, 388, 26, 28, 42, 359],⟨areaIndex (5,7,8),true,(27341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[356, 372, 389, 26, 14, 39, 7],⟨areaIndex (3,5,7),true,(17611/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[357, 373, 390, 27, 25, 34, 23],⟨areaIndex (3,7,8),true,(230277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[358, 374, 391, 28, 15, 12, 8],⟨areaIndex (4,5,7),true,(328813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[359, 375, 392, 29, 395, 22, 24],⟨areaIndex (4,7,8),true,(55109/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(55109/500000)⟩, ⟨areaIndex (4,5,7),true,(328813/1000000)⟩, ⟨areaIndex (3,7,8),true,(230277/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(17611/40000)⟩, ⟨areaIndex (5,7,8),true,(27341/250000)⟩, ⟨areaIndex (2,3,4),false,(297593/500000)⟩,
   ⟨areaIndex (2,4,5),false,(629603/1000000)⟩, ⟨areaIndex (3,4,5),false,(55729/200000)⟩, ⟨areaIndex (0,2,5),true,(321479/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(137257/200000)⟩, ⟨areaIndex (4,5,9),true,(62743/200000)⟩, ⟨areaIndex (3,5,9),true,(374331/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[358, 368, 33, 396, 30, 379, 35],⟨areaIndex (2,7,8),true,(53907/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[359, 369, 34, 397, 20, 14, 13],⟨areaIndex (2,8,9),true,(65479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 36, 381, 384, 22, 403],⟨areaIndex (0,2,7),true,(63357/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 37, 382, 385, 11, 21, 20],⟨areaIndex (0,5,7),true,(342983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 38, 383, 386, 323, 393, 20],⟨areaIndex (1,5,7),true,(43019/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 39, 384, 387, 48, 19],⟨areaIndex (2,5,7),true,(5499/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 40, 385, 388, 323, 381],⟨areaIndex (3,5,7),false,(24361/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 41, 386, 389, 13, 14],⟨areaIndex (4,5,7),false,(476387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[13, 42, 387, 390, 17, 19, 18],⟨areaIndex (5,7,9),false,(364307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[326, 12, 3, 391, 24, 384],⟨areaIndex (3,4,7),true,(189333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 14, 12, 381, 399, 5],⟨areaIndex (1,5,8),true,(6467/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 15, 13, 382, 54, 5],⟨areaIndex (2,5,8),true,(78203/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(78203/500000)⟩, ⟨areaIndex (1,5,8),true,(6467/40000)⟩, ⟨areaIndex (3,4,7),true,(189333/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(364307/1000000)⟩, ⟨areaIndex (4,5,7),false,(476387/1000000)⟩, ⟨areaIndex (3,5,7),false,(24361/40000)⟩,
   ⟨areaIndex (2,5,7),true,(5499/31250)⟩, ⟨areaIndex (1,5,7),true,(43019/125000)⟩, ⟨areaIndex (0,5,7),true,(342983/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(63357/500000)⟩, ⟨areaIndex (2,8,9),true,(65479/200000)⟩, ⟨areaIndex (2,7,8),true,(53907/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[332, 376, 38, 383, 32, 20, 31],⟨areaIndex (0,2,8),true,(16497/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 17, 13, 381, 30, 9],⟨areaIndex (0,5,8),true,(70379/500000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 18],⟨areaIndex (2,3,5),true,(181007/250000)⟩⟩, .regular ⟨.polynomial 58,[12, 44, 397],⟨areaIndex (0,2,3),true,(110219/250000)⟩⟩,
   .regular ⟨.polynomial 59,[44, 2, 387],⟨areaIndex (0,3,5),true,(92877/200000)⟩⟩, .regular ⟨.polynomial 33,[413, 3, 385],⟨areaIndex (0,4,5),true,(163379/500000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 403, 40],⟨areaIndex (1,5,9),true,(9299/15625)⟩⟩, .regular ⟨.polynomial 34,[401, 398, 9],⟨areaIndex (2,3,4),true,(375333/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[402, 19, 22],⟨areaIndex (2,3,8),true,(431091/1000000)⟩⟩, .regular ⟨.polynomial 35,[44, 9, 389],⟨areaIndex (2,4,5),true,(203929/500000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 401, 404, 0, 27],⟨areaIndex (2,5,7),true,(176861/1000000)⟩⟩, .regular ⟨.polynomial 65,[3, 26, 405, 398, 340],⟨areaIndex (3,4,7),true,(191729/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(191729/1000000)⟩, ⟨areaIndex (2,5,7),true,(176861/1000000)⟩, ⟨areaIndex (2,4,5),true,(203929/500000)⟩,
   ⟨areaIndex (2,3,8),true,(431091/1000000)⟩, ⟨areaIndex (2,3,4),true,(375333/1000000)⟩, ⟨areaIndex (1,5,9),true,(9299/15625)⟩,
   ⟨areaIndex (0,4,5),true,(163379/500000)⟩, ⟨areaIndex (0,3,5),true,(92877/200000)⟩, ⟨areaIndex (0,2,3),true,(110219/250000)⟩,
   ⟨areaIndex (2,3,5),true,(181007/250000)⟩, ⟨areaIndex (0,5,8),true,(70379/500000)⟩, ⟨areaIndex (0,2,8),true,(16497/50000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[383, 30, 32, 399, 9],⟨areaIndex (0,4,5),false,(706967/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 29, 21, 393, 17],⟨areaIndex (0,5,8),true,(14197/100000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 30, 3, 397, 19],⟨areaIndex (2,5,8),true,(78511/500000)⟩⟩, .regular ⟨.polynomial 66,[23, 412, 420, 22, 18],⟨areaIndex (0,1,7),true,(175411/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[24, 404, 421, 5, 19],⟨areaIndex (0,2,7),true,(26541/200000)⟩⟩, .regular ⟨.polynomial 44,[418, 422, 40, 1, 416, 25, 382],⟨areaIndex (0,3,7),true,(113931/500000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 4, 405, 17, 15, 426, 36],⟨areaIndex (0,3,8),true,(120159/500000)⟩⟩, .regular ⟨.polynomial 47,[32, 412, 53, 11, 41, 413, 348],⟨areaIndex (4,7,9),true,(65629/500000)⟩⟩,
   .regular ⟨.polynomial 62,[403, 45, 396, 12, 43, 55, 38],⟨areaIndex (3,8,9),true,(39199/200000)⟩⟩, .regular ⟨.polynomial 49,[56, 44, 31, 408, 46, 404, 350],⟨areaIndex (4,8,9),true,(2049/15625)⟩⟩,
   .regular ⟨.polynomial 50,[439, 0, 15, 430, 55, 402, 391],⟨areaIndex (1,4,8),true,(58427/500000)⟩⟩, .regular ⟨.polynomial 63,[19, 403, 20, 431, 43, 408, 394],⟨areaIndex (2,4,8),true,(80323/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(80323/500000)⟩, ⟨areaIndex (1,4,8),true,(58427/500000)⟩, ⟨areaIndex (4,8,9),true,(2049/15625)⟩,
   ⟨areaIndex (3,8,9),true,(39199/200000)⟩, ⟨areaIndex (4,7,9),true,(65629/500000)⟩, ⟨areaIndex (0,3,8),true,(120159/500000)⟩,
   ⟨areaIndex (0,3,7),true,(113931/500000)⟩, ⟨areaIndex (0,2,7),true,(26541/200000)⟩, ⟨areaIndex (0,1,7),true,(175411/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(78511/500000)⟩, ⟨areaIndex (0,5,8),true,(14197/100000)⟩, ⟨areaIndex (0,4,5),false,(706967/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 52,[21, 429, 19, 412, 44, 405, 397],⟨areaIndex (5,7,9),true,(160857/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 430, 422],⟨areaIndex (0,1,9),true,(361411/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 8, 420],⟨areaIndex (0,2,3),true,(453567/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 432, 415],⟨areaIndex (0,2,9),true,(63741/200000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 14, 411],⟨areaIndex (0,3,5),true,(59411/125000)⟩⟩, .regular ⟨.polynomial 54,[437, 15, 409],⟨areaIndex (0,4,5),true,(32797/100000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 31, 410],⟨areaIndex (1,4,5),true,(371529/1000000)⟩⟩, .regular ⟨.polynomial 23,[425, 422, 19],⟨areaIndex (2,3,4),true,(377729/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 17, 412],⟨areaIndex (2,4,5),true,(102667/250000)⟩⟩, .regular ⟨.polynomial 56,[424, 421, 13],⟨areaIndex (2,4,9),true,(158629/500000)⟩⟩,
   .regular ⟨.polynomial 24,[23, 422, 9],⟨areaIndex (2,5,9),true,(215359/500000)⟩⟩, .regular ⟨.polynomial 64,[418, 14, 411],⟨areaIndex (3,5,9),true,(76399/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(76399/200000)⟩, ⟨areaIndex (2,5,9),true,(215359/500000)⟩, ⟨areaIndex (2,4,9),true,(158629/500000)⟩,
   ⟨areaIndex (2,4,5),true,(102667/250000)⟩, ⟨areaIndex (2,3,4),true,(377729/1000000)⟩, ⟨areaIndex (1,4,5),true,(371529/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(32797/100000)⟩, ⟨areaIndex (0,3,5),true,(59411/125000)⟩, ⟨areaIndex (0,2,9),true,(63741/200000)⟩,
   ⟨areaIndex (0,2,3),true,(453567/1000000)⟩, ⟨areaIndex (0,1,9),true,(361411/1000000)⟩, ⟨areaIndex (5,7,9),true,(160857/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 57,[416, 14, 412],⟨areaIndex (4,5,9),true,(19821/62500)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (2,5,9),false,(42679/62500)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(32797/100000)⟩⟩, .regular ⟨.polynomial 29,[36],⟨areaIndex (3,4,5),false,(68993/250000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(622271/1000000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,3,4),false,(147333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[416, 439, 447, 26, 28, 43, 418],⟨areaIndex (5,7,8),true,(5537/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[415, 431, 448, 26, 14, 40, 7],⟨areaIndex (3,5,7),true,(224239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[416, 432, 449, 27, 25, 35, 23],⟨areaIndex (3,7,8),true,(59667/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[417, 433, 450, 28, 15, 12, 8],⟨areaIndex (4,5,7),true,(166537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[418, 434, 451, 29, 454, 22, 24],⟨areaIndex (4,7,8),true,(111641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[34, 427, 33, 455, 30, 438, 36],⟨areaIndex (2,7,8),true,(54627/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(54627/500000)⟩, ⟨areaIndex (4,7,8),true,(111641/1000000)⟩, ⟨areaIndex (4,5,7),true,(166537/500000)⟩,
   ⟨areaIndex (3,7,8),true,(59667/250000)⟩, ⟨areaIndex (3,5,7),true,(224239/500000)⟩, ⟨areaIndex (5,7,8),true,(5537/50000)⟩,
   ⟨areaIndex (2,3,4),false,(147333/250000)⟩, ⟨areaIndex (2,4,5),false,(622271/1000000)⟩, ⟨areaIndex (3,4,5),false,(68993/250000)⟩,
   ⟨areaIndex (0,2,5),true,(32797/100000)⟩, ⟨areaIndex (2,5,9),false,(42679/62500)⟩, ⟨areaIndex (4,5,9),true,(19821/62500)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[35, 428, 34, 456, 20, 14, 13],⟨areaIndex (2,8,9),true,(332373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 37, 440, 443, 10, 20, 19],⟨areaIndex (0,5,7),true,(351217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 38, 441, 444, 381, 451, 19],⟨areaIndex (1,5,7),true,(345469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 39, 442, 445, 48, 18],⟨areaIndex (2,5,7),true,(179061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[10, 40, 443, 446, 10],⟨areaIndex (3,4,7),false,(100833/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 41, 444, 447, 382, 440],⟨areaIndex (3,5,7),false,(121213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 42, 445, 448, 13, 14],⟨areaIndex (4,5,7),false,(234713/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[13, 43, 446, 449, 17, 19, 18],⟨areaIndex (5,7,9),false,(178509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[385, 12, 4, 450, 385],⟨areaIndex (2,5,7),false,(182761/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[386, 13, 5, 451, 25, 444],⟨areaIndex (3,4,7),true,(49077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 15, 13, 441, 459, 7],⟨areaIndex (1,5,8),true,(164047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 16, 14, 442, 56, 7],⟨areaIndex (2,5,8),true,(15977/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(15977/100000)⟩, ⟨areaIndex (1,5,8),true,(164047/1000000)⟩, ⟨areaIndex (3,4,7),true,(49077/250000)⟩,
   ⟨areaIndex (2,5,7),false,(182761/500000)⟩, ⟨areaIndex (5,7,9),false,(178509/500000)⟩, ⟨areaIndex (4,5,7),false,(234713/500000)⟩,
   ⟨areaIndex (3,5,7),false,(121213/200000)⟩, ⟨areaIndex (3,4,7),false,(100833/250000)⟩, ⟨areaIndex (2,5,7),true,(179061/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(345469/1000000)⟩, ⟨areaIndex (0,5,7),true,(351217/1000000)⟩, ⟨areaIndex (2,8,9),true,(332373/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[392, 436, 39, 443, 33, 21, 32],⟨areaIndex (0,2,8),true,(168477/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 18, 14, 441, 31, 11],⟨areaIndex (0,5,8),true,(2939/20000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 19],⟨areaIndex (2,3,5),true,(181711/250000)⟩⟩, .regular ⟨.polynomial 59,[44, 1, 446],⟨areaIndex (0,3,5),true,(120067/250000)⟩⟩,
   .regular ⟨.polynomial 33,[472, 2, 444],⟨areaIndex (0,4,5),true,(6659/20000)⟩⟩, .regular ⟨.polynomial 0,[14, 462, 40],⟨areaIndex (1,5,9),true,(299663/500000)⟩⟩,
   .regular ⟨.polynomial 34,[460, 457, 8],⟨areaIndex (2,3,4),true,(95577/250000)⟩⟩, .regular ⟨.polynomial 67,[461, 19, 22],⟨areaIndex (2,3,8),true,(220461/500000)⟩⟩,
   .regular ⟨.polynomial 35,[44, 8, 448],⟨areaIndex (2,4,5),true,(51677/125000)⟩⟩, .regular ⟨.polynomial 5,[6, 460, 463, 0, 27],⟨areaIndex (2,5,7),true,(179939/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[441, 29, 31, 457, 7],⟨areaIndex (0,4,5),false,(347359/500000)⟩⟩, .regular ⟨.polynomial 41,[6, 28, 21, 451, 16],⟨areaIndex (0,5,8),true,(237/1600)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(237/1600)⟩, ⟨areaIndex (0,4,5),false,(347359/500000)⟩, ⟨areaIndex (2,5,7),true,(179939/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(51677/125000)⟩, ⟨areaIndex (2,3,8),true,(220461/500000)⟩, ⟨areaIndex (2,3,4),true,(95577/250000)⟩,
   ⟨areaIndex (1,5,9),true,(299663/500000)⟩, ⟨areaIndex (0,4,5),true,(6659/20000)⟩, ⟨areaIndex (0,3,5),true,(120067/250000)⟩,
   ⟨areaIndex (2,3,5),true,(181711/250000)⟩, ⟨areaIndex (0,5,8),true,(2939/20000)⟩, ⟨areaIndex (0,2,8),true,(168477/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 42,[9, 29, 2, 455, 18],⟨areaIndex (2,5,8),true,(8021/50000)⟩⟩, .regular ⟨.polynomial 66,[23, 470, 478, 22, 17],⟨areaIndex (0,1,7),true,(4537/25000)⟩⟩,
   .regular ⟨.polynomial 68,[24, 462, 479, 4, 18],⟨areaIndex (0,2,7),true,(138361/1000000)⟩⟩, .regular ⟨.polynomial 43,[469, 29, 466, 31, 22],⟨areaIndex (2,5,7),true,(180209/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[470, 30, 467, 32, 19],⟨areaIndex (3,4,7),true,(3977/20000)⟩⟩, .regular ⟨.polynomial 44,[478, 482, 41, 3, 476, 27, 442],⟨areaIndex (0,3,7),true,(46819/200000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 6, 465, 17, 15, 486, 37],⟨areaIndex (0,3,8),true,(249991/1000000)⟩⟩, .regular ⟨.polynomial 47,[33, 472, 54, 12, 42, 473, 408],⟨areaIndex (4,7,9),true,(16809/125000)⟩⟩,
   .regular ⟨.polynomial 62,[463, 46, 456, 13, 44, 56, 39],⟨areaIndex (3,8,9),true,(6349/31250)⟩⟩, .regular ⟨.polynomial 49,[57, 45, 32, 468, 47, 464, 410],⟨areaIndex (4,8,9),true,(33567/250000)⟩⟩,
   .regular ⟨.polynomial 50,[499, 0, 16, 490, 56, 462, 451],⟨areaIndex (1,4,8),true,(118347/1000000)⟩⟩, .regular ⟨.polynomial 63,[56, 463, 20, 491, 44, 468, 454],⟨areaIndex (2,4,8),true,(10189/62500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(10189/62500)⟩, ⟨areaIndex (1,4,8),true,(118347/1000000)⟩, ⟨areaIndex (4,8,9),true,(33567/250000)⟩,
   ⟨areaIndex (3,8,9),true,(6349/31250)⟩, ⟨areaIndex (4,7,9),true,(16809/125000)⟩, ⟨areaIndex (0,3,8),true,(249991/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(46819/200000)⟩, ⟨areaIndex (3,4,7),true,(3977/20000)⟩, ⟨areaIndex (2,5,7),true,(180209/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(138361/1000000)⟩, ⟨areaIndex (0,1,7),true,(4537/25000)⟩, ⟨areaIndex (2,5,8),true,(8021/50000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 52,[21, 489, 20, 472, 45, 465, 457],⟨areaIndex (5,7,9),true,(8177/50000)⟩⟩, .regular ⟨.polynomial 19,[11, 490, 482],⟨areaIndex (0,1,9),true,(9187/25000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 8, 480],⟨areaIndex (0,2,3),true,(29091/62500)⟩⟩, .regular ⟨.polynomial 20,[12, 492, 475],⟨areaIndex (0,2,9),true,(324361/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 16, 471],⟨areaIndex (0,3,5),true,(122779/250000)⟩⟩, .regular ⟨.polynomial 54,[497, 17, 469],⟨areaIndex (0,4,5),true,(2673/8000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 31, 470],⟨areaIndex (1,4,5),true,(187697/500000)⟩⟩, .regular ⟨.polynomial 23,[485, 482, 14],⟨areaIndex (2,3,4),true,(7697/20000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 19, 472],⟨areaIndex (2,4,5),true,(104111/250000)⟩⟩, .regular ⟨.polynomial 56,[484, 481, 13],⟨areaIndex (2,4,9),true,(40059/125000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 482, 9],⟨areaIndex (2,5,9),true,(436749/1000000)⟩⟩, .regular ⟨.polynomial 64,[478, 14, 471],⟨areaIndex (3,5,9),true,(24323/62500)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(24323/62500)⟩, ⟨areaIndex (2,5,9),true,(436749/1000000)⟩, ⟨areaIndex (2,4,9),true,(40059/125000)⟩,
   ⟨areaIndex (2,4,5),true,(104111/250000)⟩, ⟨areaIndex (2,3,4),true,(7697/20000)⟩, ⟨areaIndex (1,4,5),true,(187697/500000)⟩,
   ⟨areaIndex (0,4,5),true,(2673/8000)⟩, ⟨areaIndex (0,3,5),true,(122779/250000)⟩, ⟨areaIndex (0,2,9),true,(324361/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(29091/62500)⟩, ⟨areaIndex (0,1,9),true,(9187/25000)⟩, ⟨areaIndex (5,7,9),true,(8177/50000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 57,[476, 14, 472],⟨areaIndex (4,5,9),true,(80067/250000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (2,5,9),false,(169933/250000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(2673/8000)⟩⟩, .regular ⟨.polynomial 29,[36],⟨areaIndex (3,4,5),false,(68289/250000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(12303/20000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,3,4),false,(145889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[476, 499, 507, 28, 30, 43, 478],⟨areaIndex (5,7,8),true,(56013/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[475, 491, 508, 28, 14, 40, 7],⟨areaIndex (3,5,7),true,(456307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[476, 492, 509, 29, 25, 36, 23],⟨areaIndex (3,7,8),true,(61657/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[477, 493, 510, 30, 15, 12, 8],⟨areaIndex (4,5,7),true,(21067/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[478, 494, 511, 31, 514, 22, 24],⟨areaIndex (4,7,8),true,(11307/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[36, 487, 35, 515, 32, 498, 31],⟨areaIndex (2,7,8),true,(55373/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(55373/500000)⟩, ⟨areaIndex (4,7,8),true,(11307/100000)⟩, ⟨areaIndex (4,5,7),true,(21067/62500)⟩,
   ⟨areaIndex (3,7,8),true,(61657/250000)⟩, ⟨areaIndex (3,5,7),true,(456307/1000000)⟩, ⟨areaIndex (5,7,8),true,(56013/500000)⟩,
   ⟨areaIndex (2,3,4),false,(145889/250000)⟩, ⟨areaIndex (2,4,5),false,(12303/20000)⟩, ⟨areaIndex (3,4,5),false,(68289/250000)⟩,
   ⟨areaIndex (0,2,5),true,(2673/8000)⟩, ⟨areaIndex (2,5,9),false,(169933/250000)⟩, ⟨areaIndex (4,5,9),true,(80067/250000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[37, 488, 36, 516, 20, 14, 13],⟨areaIndex (2,8,9),true,(168279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 32, 500, 503, 10, 20, 19],⟨areaIndex (0,5,7),true,(44893/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 33, 501, 504, 441, 511, 19],⟨areaIndex (1,5,7),true,(346743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 34, 502, 505, 48, 18],⟨areaIndex (2,5,7),true,(182203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[10, 35, 503, 506, 10],⟨areaIndex (3,4,7),false,(99389/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 36, 504, 507, 442, 500],⟨areaIndex (3,5,7),false,(301543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 37, 505, 508, 13, 14],⟨areaIndex (4,5,7),false,(462613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[13, 38, 506, 509, 17, 19, 18],⟨areaIndex (5,7,9),false,(350017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[445, 12, 4, 510, 445],⟨areaIndex (2,5,7),false,(357693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[446, 13, 5, 511, 25, 504],⟨areaIndex (3,4,7),true,(203151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 15, 13, 501, 519, 7],⟨areaIndex (1,5,8),true,(166349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 16, 14, 502, 56, 7],⟨areaIndex (2,5,8),true,(163111/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(163111/1000000)⟩, ⟨areaIndex (1,5,8),true,(166349/1000000)⟩, ⟨areaIndex (3,4,7),true,(203151/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(357693/1000000)⟩, ⟨areaIndex (5,7,9),false,(350017/1000000)⟩, ⟨areaIndex (4,5,7),false,(462613/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(301543/500000)⟩, ⟨areaIndex (3,4,7),false,(99389/250000)⟩, ⟨areaIndex (2,5,7),true,(182203/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(346743/1000000)⟩, ⟨areaIndex (0,5,7),true,(44893/125000)⟩, ⟨areaIndex (2,8,9),true,(168279/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[452, 496, 39, 503, 33, 21, 32],⟨areaIndex (0,2,8),true,(8589/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 18, 14, 501, 31, 11],⟨areaIndex (0,5,8),true,(15311/100000)⟩⟩,
   .regular ⟨.polynomial 59,[43, 0, 505],⟨areaIndex (0,3,5),true,(496101/1000000)⟩⟩, .regular ⟨.polynomial 33,[531, 1, 503],⟨areaIndex (0,4,5),true,(33911/100000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 521, 39],⟨areaIndex (1,5,9),true,(603283/1000000)⟩⟩, .regular ⟨.polynomial 34,[519, 516, 7],⟨areaIndex (2,3,4),true,(389151/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[520, 14, 22],⟨areaIndex (2,3,5),true,(73151/100000)⟩⟩, .regular ⟨.polynomial 67,[521, 19, 22],⟨areaIndex (2,3,8),true,(225187/500000)⟩⟩,
   .regular ⟨.polynomial 35,[44, 8, 508],⟨areaIndex (2,4,5),true,(83827/200000)⟩⟩, .regular ⟨.polynomial 5,[2, 520, 523, 0, 27],⟨areaIndex (2,5,7),true,(1467/8000)⟩⟩,
   .regular ⟨.polynomial 39,[501, 29, 31, 517, 3],⟨areaIndex (0,4,5),false,(85141/125000)⟩⟩, .regular ⟨.polynomial 41,[7, 28, 21, 511, 16],⟨areaIndex (0,5,8),true,(77159/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(77159/500000)⟩, ⟨areaIndex (0,4,5),false,(85141/125000)⟩, ⟨areaIndex (2,5,7),true,(1467/8000)⟩,
   ⟨areaIndex (2,4,5),true,(83827/200000)⟩, ⟨areaIndex (2,3,8),true,(225187/500000)⟩, ⟨areaIndex (2,3,5),true,(73151/100000)⟩,
   ⟨areaIndex (2,3,4),true,(389151/1000000)⟩, ⟨areaIndex (1,5,9),true,(603283/1000000)⟩, ⟨areaIndex (0,4,5),true,(33911/100000)⟩,
   ⟨areaIndex (0,3,5),true,(496101/1000000)⟩, ⟨areaIndex (0,5,8),true,(15311/100000)⟩, ⟨areaIndex (0,2,8),true,(8589/25000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 42,[5, 29, 2, 515, 18],⟨areaIndex (2,5,8),true,(164159/1000000)⟩⟩, .regular ⟨.polynomial 66,[23, 530, 538, 22, 17],⟨areaIndex (0,1,7),true,(37511/200000)⟩⟩,
   .regular ⟨.polynomial 68,[24, 522, 539, 4, 18],⟨areaIndex (0,2,7),true,(36037/250000)⟩⟩, .regular ⟨.polynomial 43,[529, 29, 526, 31, 22],⟨areaIndex (2,5,7),true,(92797/500000)⟩⟩,
   .regular ⟨.polynomial 43,[530, 30, 527, 32, 19],⟨areaIndex (3,4,7),true,(103139/500000)⟩⟩, .regular ⟨.polynomial 44,[538, 542, 41, 3, 536, 27, 502],⟨areaIndex (0,3,7),true,(120121/500000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 6, 525, 17, 11, 546, 37],⟨areaIndex (0,3,8),true,(52031/200000)⟩⟩, .regular ⟨.polynomial 47,[33, 532, 54, 13, 42, 533, 468],⟨areaIndex (4,7,9),true,(4299/31250)⟩⟩,
   .regular ⟨.polynomial 62,[523, 46, 516, 14, 44, 56, 39],⟨areaIndex (3,8,9),true,(105209/500000)⟩⟩, .regular ⟨.polynomial 49,[57, 45, 32, 528, 47, 524, 470],⟨areaIndex (4,8,9),true,(68659/500000)⟩⟩,
   .regular ⟨.polynomial 50,[559, 0, 17, 550, 56, 522, 511],⟨areaIndex (1,4,8),true,(1497/12500)⟩⟩, .regular ⟨.polynomial 63,[56, 523, 16, 551, 44, 528, 514],⟨areaIndex (2,4,8),true,(82739/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(82739/500000)⟩, ⟨areaIndex (1,4,8),true,(1497/12500)⟩, ⟨areaIndex (4,8,9),true,(68659/500000)⟩,
   ⟨areaIndex (3,8,9),true,(105209/500000)⟩, ⟨areaIndex (4,7,9),true,(4299/31250)⟩, ⟨areaIndex (0,3,8),true,(52031/200000)⟩,
   ⟨areaIndex (0,3,7),true,(120121/500000)⟩, ⟨areaIndex (3,4,7),true,(103139/500000)⟩, ⟨areaIndex (2,5,7),true,(92797/500000)⟩,
   ⟨areaIndex (0,2,7),true,(36037/250000)⟩, ⟨areaIndex (0,1,7),true,(37511/200000)⟩, ⟨areaIndex (2,5,8),true,(164159/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 52,[17, 549, 21, 532, 45, 525, 517],⟨areaIndex (5,7,9),true,(8319/50000)⟩⟩, .regular ⟨.polynomial 53,[10, 7, 539],⟨areaIndex (0,2,3),true,(47739/100000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 551, 534],⟨areaIndex (0,2,9),true,(82537/250000)⟩⟩, .regular ⟨.polynomial 21,[8, 15, 530],⟨areaIndex (0,3,5),true,(507473/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[556, 16, 528],⟨areaIndex (0,4,5),true,(170159/500000)⟩⟩, .regular ⟨.polynomial 22,[6, 30, 529],⟨areaIndex (1,4,5),true,(379109/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[544, 541, 13],⟨areaIndex (2,3,4),true,(196139/500000)⟩⟩, .regular ⟨.polynomial 70,[545, 15, 47],⟨areaIndex (2,3,5),true,(734901/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 19, 532],⟨areaIndex (2,4,5),true,(422637/1000000)⟩⟩, .regular ⟨.polynomial 56,[544, 541, 13],⟨areaIndex (2,4,9),true,(20223/62500)⟩⟩,
   .regular ⟨.polynomial 24,[18, 542, 9],⟨areaIndex (2,5,9),true,(222487/500000)⟩⟩, .regular ⟨.polynomial 64,[538, 14, 531],⟨areaIndex (3,5,9),true,(198209/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(198209/500000)⟩, ⟨areaIndex (2,5,9),true,(222487/500000)⟩, ⟨areaIndex (2,4,9),true,(20223/62500)⟩,
   ⟨areaIndex (2,4,5),true,(422637/1000000)⟩, ⟨areaIndex (2,3,5),true,(734901/1000000)⟩, ⟨areaIndex (2,3,4),true,(196139/500000)⟩,
   ⟨areaIndex (1,4,5),true,(379109/1000000)⟩, ⟨areaIndex (0,4,5),true,(170159/500000)⟩, ⟨areaIndex (0,3,5),true,(507473/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(82537/250000)⟩, ⟨areaIndex (0,2,3),true,(47739/100000)⟩, ⟨areaIndex (5,7,9),true,(8319/50000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 57,[536, 14, 532],⟨areaIndex (4,5,9),true,(161659/500000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (2,5,9),false,(338341/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9],⟨areaIndex (0,2,5),true,(170159/500000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (3,4,5),false,(265099/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (2,4,5),false,(303861/500000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,3,4),false,(577363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[536, 559, 567, 28, 30, 43, 538],⟨areaIndex (5,7,8),true,(113307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[535, 551, 568, 28, 15, 11, 7],⟨areaIndex (3,5,7),true,(465071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[536, 552, 569, 29, 25, 36, 23],⟨areaIndex (3,7,8),true,(12733/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[537, 553, 570, 30, 16, 12, 8],⟨areaIndex (4,5,7),true,(170541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[538, 554, 571, 31, 574, 22, 24],⟨areaIndex (4,7,8),true,(114559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[36, 547, 35, 575, 32, 558, 31],⟨areaIndex (2,7,8),true,(56313/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(56313/500000)⟩, ⟨areaIndex (4,7,8),true,(114559/1000000)⟩, ⟨areaIndex (4,5,7),true,(170541/500000)⟩,
   ⟨areaIndex (3,7,8),true,(12733/50000)⟩, ⟨areaIndex (3,5,7),true,(465071/1000000)⟩, ⟨areaIndex (5,7,8),true,(113307/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(577363/1000000)⟩, ⟨areaIndex (2,4,5),false,(303861/500000)⟩, ⟨areaIndex (3,4,5),false,(265099/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(170159/500000)⟩, ⟨areaIndex (2,5,9),false,(338341/500000)⟩, ⟨areaIndex (4,5,9),true,(161659/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[37, 548, 36, 576, 21, 14, 13],⟨areaIndex (2,8,9),true,(170521/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 32, 560, 563, 10, 21, 20],⟨areaIndex (0,5,7),true,(183621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 33, 561, 564, 501, 571, 20],⟨areaIndex (1,5,7),true,(87017/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 34, 562, 565, 19, 18],⟨areaIndex (2,5,7),true,(46613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[10, 35, 563, 566, 10],⟨areaIndex (3,4,7),false,(391363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 36, 564, 567, 502, 560],⟨areaIndex (3,5,7),false,(299913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 37, 565, 568, 13, 14],⟨areaIndex (4,5,7),false,(113661/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[13, 38, 566, 569, 17, 19, 18],⟨areaIndex (5,7,9),false,(342753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[505, 12, 4, 570, 505],⟨areaIndex (2,5,7),false,(348929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[506, 13, 5, 571, 26, 564],⟨areaIndex (3,4,7),true,(210679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[17, 558, 45, 34, 24, 21],⟨areaIndex (4,8,9),true,(8597/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 16, 14, 562, 580, 8],⟨areaIndex (1,5,8),true,(42189/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(42189/250000)⟩, ⟨areaIndex (4,8,9),true,(8597/62500)⟩, ⟨areaIndex (3,4,7),true,(210679/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(348929/1000000)⟩, ⟨areaIndex (5,7,9),false,(342753/1000000)⟩, ⟨areaIndex (4,5,7),false,(113661/250000)⟩,
   ⟨areaIndex (3,5,7),false,(299913/500000)⟩, ⟨areaIndex (3,4,7),false,(391363/1000000)⟩, ⟨areaIndex (2,5,7),true,(46613/250000)⟩,
   ⟨areaIndex (1,5,7),true,(87017/250000)⟩, ⟨areaIndex (0,5,7),true,(183621/500000)⟩, ⟨areaIndex (2,8,9),true,(170521/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 17, 15, 563, 28, 8],⟨areaIndex (2,5,8),true,(167731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[513, 557, 40, 564, 35, 22, 34],⟨areaIndex (0,2,8),true,(5473/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 19, 15, 562, 33, 12],⟨areaIndex (0,5,8),true,(31987/200000)⟩⟩, .regular ⟨.polynomial 59,[44, 0, 566],⟨areaIndex (0,3,5),true,(51309/100000)⟩⟩,
   .regular ⟨.polynomial 33,[592, 1, 564],⟨areaIndex (0,4,5),true,(69187/200000)⟩⟩, .regular ⟨.polynomial 71,[42, 5, 565],⟨areaIndex (1,4,5),true,(95379/250000)⟩⟩,
   .regular ⟨.polynomial 34,[580, 577, 8],⟨areaIndex (2,3,4),true,(396679/1000000)⟩⟩, .regular ⟨.polynomial 69,[581, 15, 23],⟨areaIndex (2,3,5),true,(744523/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[582, 20, 23],⟨areaIndex (2,3,8),true,(230143/500000)⟩⟩, .regular ⟨.polynomial 35,[45, 8, 569],⟨areaIndex (2,4,5),true,(426209/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 578, 45],⟨areaIndex (2,5,9),true,(55729/125000)⟩⟩, .regular ⟨.polynomial 72,[571, 12, 567],⟨areaIndex (4,5,9),true,(10111/31250)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(10111/31250)⟩, ⟨areaIndex (2,5,9),true,(55729/125000)⟩, ⟨areaIndex (2,4,5),true,(426209/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(230143/500000)⟩, ⟨areaIndex (2,3,5),true,(744523/1000000)⟩, ⟨areaIndex (2,3,4),true,(396679/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(95379/250000)⟩, ⟨areaIndex (0,4,5),true,(69187/200000)⟩, ⟨areaIndex (0,3,5),true,(51309/100000)⟩,
   ⟨areaIndex (0,5,8),true,(31987/200000)⟩, ⟨areaIndex (0,2,8),true,(5473/15625)⟩, ⟨areaIndex (2,5,8),true,(167731/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 5,[4, 583, 586, 2, 30],⟨areaIndex (2,5,7),true,(94289/500000)⟩⟩, .regular ⟨.polynomial 39,[564, 32, 34, 580, 5],⟨areaIndex (0,4,5),false,(82483/125000)⟩⟩,
   .regular ⟨.polynomial 40,[35, 2, 9, 3, 33],⟨areaIndex (0,5,9),true,(434967/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 32, 25, 575, 20],⟨areaIndex (0,5,8),true,(32267/200000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 33, 3, 579, 22],⟨areaIndex (2,5,8),true,(84939/500000)⟩⟩, .regular ⟨.polynomial 66,[27, 594, 602, 26, 21],⟨areaIndex (0,1,7),true,(97043/500000)⟩⟩,
   .regular ⟨.polynomial 68,[28, 586, 603, 5, 22],⟨areaIndex (0,2,7),true,(150811/1000000)⟩⟩, .regular ⟨.polynomial 43,[593, 33, 590, 35, 26],⟨areaIndex (2,5,7),true,(95783/500000)⟩⟩,
   .regular ⟨.polynomial 43,[594, 34, 591, 36, 23],⟨areaIndex (3,4,7),true,(214863/1000000)⟩⟩, .regular ⟨.polynomial 44,[602, 606, 45, 3, 600, 31, 566],⟨areaIndex (0,3,7),true,(49347/200000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 6, 589, 20, 14, 610, 41],⟨areaIndex (0,3,8),true,(54569/200000)⟩⟩, .regular ⟨.polynomial 73,[37, 21, 3, 611, 594, 7, 42],⟨areaIndex (0,7,8),true,(250593/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(250593/1000000)⟩, ⟨areaIndex (0,3,8),true,(54569/200000)⟩, ⟨areaIndex (0,3,7),true,(49347/200000)⟩,
   ⟨areaIndex (3,4,7),true,(214863/1000000)⟩, ⟨areaIndex (2,5,7),true,(95783/500000)⟩, ⟨areaIndex (0,2,7),true,(150811/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(97043/500000)⟩, ⟨areaIndex (2,5,8),true,(84939/500000)⟩, ⟨areaIndex (0,5,8),true,(32267/200000)⟩,
   ⟨areaIndex (0,5,9),true,(434967/1000000)⟩, ⟨areaIndex (0,4,5),false,(82483/125000)⟩, ⟨areaIndex (2,5,7),true,(94289/500000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 47,[38, 597, 59, 17, 12, 598, 533],⟨areaIndex (4,7,9),true,(28183/200000)⟩⟩, .regular ⟨.polynomial 62,[588, 51, 581, 18, 49, 61, 44],⟨areaIndex (3,8,9),true,(218161/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[62, 50, 37, 593, 52, 589, 535],⟨areaIndex (4,8,9),true,(14047/100000)⟩⟩, .regular ⟨.polynomial 63,[61, 587, 19, 615, 48, 592, 578],⟨areaIndex (2,4,8),true,(42211/250000)⟩⟩,
   .regular ⟨.polynomial 74,[44, 616, 38, 593, 6, 588, 579],⟨areaIndex (4,7,8),true,(58311/500000)⟩⟩, .regular ⟨.polynomial 75,[23, 614, 24, 606, 626, 4, 33],⟨areaIndex (0,1,4),true,(47123/200000)⟩⟩,
   .regular ⟨.polynomial 52,[22, 615, 26, 598, 51, 591, 583],⟨areaIndex (5,7,9),true,(42559/250000)⟩⟩, .regular ⟨.polynomial 19,[13, 616, 608],⟨areaIndex (0,1,9),true,(190043/500000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 10, 606],⟨areaIndex (0,2,3),true,(245273/500000)⟩⟩, .regular ⟨.polynomial 20,[14, 618, 601],⟨areaIndex (0,2,9),true,(336811/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 18, 597],⟨areaIndex (0,3,5),true,(26359/50000)⟩⟩, .regular ⟨.polynomial 54,[623, 19, 595],⟨areaIndex (0,4,5),true,(69467/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(69467/200000)⟩, ⟨areaIndex (0,3,5),true,(26359/50000)⟩, ⟨areaIndex (0,2,9),true,(336811/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(245273/500000)⟩, ⟨areaIndex (0,1,9),true,(190043/500000)⟩, ⟨areaIndex (5,7,9),true,(42559/250000)⟩,
   ⟨areaIndex (0,1,4),true,(47123/200000)⟩, ⟨areaIndex (4,7,8),true,(58311/500000)⟩, ⟨areaIndex (2,4,8),true,(42211/250000)⟩,
   ⟨areaIndex (4,8,9),true,(14047/100000)⟩, ⟨areaIndex (3,8,9),true,(218161/1000000)⟩, ⟨areaIndex (4,7,9),true,(28183/200000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 23,[610, 607, 15],⟨areaIndex (2,3,4),true,(400863/1000000)⟩⟩, .regular ⟨.polynomial 70,[611, 17, 53],⟨areaIndex (2,3,5),true,(749637/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 21, 598],⟨areaIndex (2,4,5),true,(215861/500000)⟩⟩, .regular ⟨.polynomial 56,[610, 607, 14],⟨areaIndex (2,4,9),true,(65383/200000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 608, 9],⟨areaIndex (2,5,9),true,(227401/500000)⟩⟩, .regular ⟨.polynomial 64,[604, 15, 597],⟨areaIndex (3,5,9),true,(404161/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[602, 15, 598],⟨areaIndex (4,5,9),true,(32647/100000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (4,5,9),false,(272599/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(69467/200000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (3,4,5),false,(250363/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (2,4,5),false,(599137/1000000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,3,4),false,(284139/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(284139/500000)⟩, ⟨areaIndex (2,4,5),false,(599137/1000000)⟩, ⟨areaIndex (3,4,5),false,(250363/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(69467/200000)⟩, ⟨areaIndex (4,5,9),false,(272599/500000)⟩, ⟨areaIndex (4,5,9),true,(32647/100000)⟩,
   ⟨areaIndex (3,5,9),true,(404161/1000000)⟩, ⟨areaIndex (2,5,9),true,(227401/500000)⟩, ⟨areaIndex (2,4,9),true,(65383/200000)⟩,
   ⟨areaIndex (2,4,5),true,(215861/500000)⟩, ⟨areaIndex (2,3,5),true,(749637/1000000)⟩, ⟨areaIndex (2,3,4),true,(400863/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[600, 616, 633, 29, 25, 39, 22],⟨areaIndex (3,7,8),true,(263489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[601, 617, 634, 30, 13, 10, 6],⟨areaIndex (4,5,7),true,(34573/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[602, 618, 635, 31, 34, 33, 606],⟨areaIndex (5,7,8),true,(115177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[37, 611, 35, 639, 18, 14, 13],⟨areaIndex (2,3,8),true,(231329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 31, 623, 626, 7, 17, 16],⟨areaIndex (0,5,7),true,(376767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 32, 624, 627, 562, 620],⟨areaIndex (3,5,7),false,(148729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 33, 625, 628, 7, 8],⟨areaIndex (4,5,7),false,(44401/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[8, 615, 38, 27, 15, 12],⟨areaIndex (4,8,9),true,(142747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[2, 5, 7, 619, 19, 9, 627],⟨areaIndex (2,4,8),false,(297337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[569, 613, 31, 620, 24, 12, 23],⟨areaIndex (0,2,8),true,(357901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 7, 29, 618, 22, 5],⟨areaIndex (0,5,8),true,(84507/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[15, 615, 3, 619, 29, 656, 27],⟨areaIndex (0,1,8),true,(83149/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(83149/500000)⟩, ⟨areaIndex (0,5,8),true,(84507/500000)⟩, ⟨areaIndex (0,2,8),true,(357901/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(297337/1000000)⟩, ⟨areaIndex (4,8,9),true,(142747/1000000)⟩, ⟨areaIndex (4,5,7),false,(44401/100000)⟩,
   ⟨areaIndex (3,5,7),false,(148729/250000)⟩, ⟨areaIndex (0,5,7),true,(376767/1000000)⟩, ⟨areaIndex (2,3,8),true,(231329/500000)⟩,
   ⟨areaIndex (5,7,8),true,(115177/1000000)⟩, ⟨areaIndex (4,5,7),true,(34573/100000)⟩, ⟨areaIndex (3,7,8),true,(263489/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(83149/500000)⟩,
   ⟨areaIndex (0,1,9),true,(190043/500000)⟩, ⟨areaIndex (0,2,5),true,(69467/200000)⟩, ⟨areaIndex (0,2,8),true,(357901/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(336811/1000000)⟩, ⟨areaIndex (0,3,5),true,(26359/50000)⟩, ⟨areaIndex (0,3,8),true,(54569/200000)⟩,
   ⟨areaIndex (0,4,5),true,(69467/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(376767/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(84507/500000)⟩, ⟨areaIndex (0,5,9),true,(434967/1000000)⟩, ⟨areaIndex (0,7,8),true,(250593/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(400863/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(231329/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(599137/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(297337/1000000)⟩, ⟨areaIndex (2,4,9),true,(65383/200000)⟩,
   ⟨areaIndex (3,5,9),true,(404161/1000000)⟩, ⟨areaIndex (4,5,7),true,(34573/100000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppmmStage0
