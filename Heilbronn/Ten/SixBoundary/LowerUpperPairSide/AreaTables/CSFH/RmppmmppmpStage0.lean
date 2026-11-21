module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppmpStage0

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(207828447457/250000000000)⟩, ⟨areaIndex (2,4,9),false,(157009069309/250000000000)⟩, ⟨areaIndex (2,3,5),false,(480670601/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(325526437/500000000)⟩, ⟨areaIndex (1,5,9),false,(478070662821/500000000000)⟩, ⟨areaIndex (1,4,9),false,(3455136697/4000000000)⟩,
   ⟨areaIndex (1,4,5),false,(416559/500000)⟩, ⟨areaIndex (1,3,9),false,(70173668517/100000000000)⟩, ⟨areaIndex (1,3,5),false,(989948653/1000000000)⟩,
   ⟨areaIndex (1,2,9),false,(114902741151/250000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(860481/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(358441104879/500000000000)⟩, ⟨areaIndex (0,3,5),false,(860481/1000000)⟩, ⟨areaIndex (0,2,9),false,(152238566439/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(218236925799/250000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(8676655463/62500000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(42763/125000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(607681/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(17623323167/125000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(46263185367/125000000000)⟩, ⟨areaIndex (0,2,3),true,(83531847283/250000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480670601/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (3455136697/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (70173668517/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (114902741151/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (8676655463/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (17623323167/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (2,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,1,3,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 8 1 2 3 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 8 1 4 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 0 1 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 1 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 4 2 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 7 0 1 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 7 1 2 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 8 0 1 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 4 8 1 3 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 0 2 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 2 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 9 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,1,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,2,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,5,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,4,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,5,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,1,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,4,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,3,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,4,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (4,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (5,7,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨9,0,1,3,5⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 7 1 3 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 1 9 0 2 3 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 1 9 0 2 5 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 5 0 3 4 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 5 0 3 8 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 4 8 0 2 3 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,2,3,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,4,5,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,2,5,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (1,4,5,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,5,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (3,5,7,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def terms69 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms70 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms71 : SignedPoly := [((1),[(1,2,5),(1,2,7)]), ((-1156/625),[(1,2,5)]), ((-1156/625),[(1,5,7)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 7)
        (c := 4) (d := 5) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 7) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation72 : Relation := .fan (0,5,9) 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .fan (1,4,5) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (3,5,7) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 0 4 1 3 5 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 1 8 2 3 4 5

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 2 3 0 1 5 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 2 4 5 7 8 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 2 5 0 4 8 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (5,7,8,9)

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .fan (1,3,5) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (1,5,9) 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (2,4,9) 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 0 8 2 3 4 5

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 0 8 2 4 5 9

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 1 7 0 3 8 9

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 7 9 0 1 3 8

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (1,3,5,8)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (1,4,8,9)

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .affine (4,5,7,8)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .fan (1,8,9) 7

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .fan (2,3,5) 8

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .six 1 8 2 4 5 7

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 1 8 3 4 5 9

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 1 9 0 2 4 5

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .affine (0,4,8,9)

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .affine (1,2,3,7)

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .affine (1,2,3,8)

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .affine (1,4,5,7)

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .affine (2,3,5,8)

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .fan (0,2,3) 7

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .plucker ⟨9,1,3,4,8⟩

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .six 0 8 1 3 5 9

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .six 1 2 0 3 5 8

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .six 1 3 0 2 5 8

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .six 1 7 0 2 3 8

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .six 1 7 0 3 5 8

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .six 1 7 0 4 8 9

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .six 1 7 3 4 8 9

def clause132 : Clause := [(relation132.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   clause69_holds S hs,
   clause70_holds S hs,
   clause71_holds S hs,
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 30, 28],⟨areaIndex (5,7,9),false,(322657/500000)⟩⟩, .regular ⟨.polynomial 1,[43, 38, 42, 39, 8],⟨areaIndex (1,5,7),true,(172509/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[61, 38, 56, 47, 17],⟨areaIndex (1,2,4),true,(148011/1000000)⟩⟩, .regular ⟨.polynomial 3,[62, 32, 56, 46, 17],⟨areaIndex (1,2,5),true,(120191/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 35, 58, 38, 7],⟨areaIndex (0,2,7),true,(25149/250000)⟩⟩, .regular ⟨.polynomial 5,[37, 33, 36, 34, 6],⟨areaIndex (2,5,7),true,(76713/500000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 22, 44, 24, 5],⟨areaIndex (1,5,8),true,(124877/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 23, 36, 25, 6],⟨areaIndex (2,5,8),true,(122127/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 25, 45, 37, 12],⟨areaIndex (2,7,9),true,(94639/1000000)⟩⟩, .regular ⟨.polynomial 9,[49, 29, 47, 34, 14],⟨areaIndex (3,5,9),true,(2989/25000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 27, 47, 0, 14],⟨areaIndex (3,7,9),true,(1163/12500)⟩⟩, .regular ⟨.polynomial 11,[44, 31, 40, 36, 12],⟨areaIndex (3,5,9),true,(4933/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(4933/40000)⟩, ⟨areaIndex (3,7,9),true,(1163/12500)⟩, ⟨areaIndex (3,5,9),true,(2989/25000)⟩,
   ⟨areaIndex (2,7,9),true,(94639/1000000)⟩, ⟨areaIndex (2,5,8),true,(122127/1000000)⟩, ⟨areaIndex (1,5,8),true,(124877/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(76713/500000)⟩, ⟨areaIndex (0,2,7),true,(25149/250000)⟩, ⟨areaIndex (1,2,5),true,(120191/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(148011/1000000)⟩, ⟨areaIndex (1,5,7),true,(172509/1000000)⟩, ⟨areaIndex (5,7,9),false,(322657/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 60, 47, 69, 8, 63, 20],⟨areaIndex (0,2,8),true,(102699/1000000)⟩⟩, .regular ⟨.polynomial 13,[33, 70, 51, 62, 52, 61, 19],⟨areaIndex (0,8,9),true,(124111/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 68, 60, 11, 70, 45, 15],⟨areaIndex (0,1,7),true,(118037/1000000)⟩⟩, .regular ⟨.polynomial 15,[32, 12, 52, 47, 53, 46, 16],⟨areaIndex (1,5,7),true,(219179/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 41, 33, 52, 7, 43, 16],⟨areaIndex (3,4,7),true,(121387/1000000)⟩⟩, .regular ⟨.polynomial 17,[75, 6, 64, 58, 73, 41, 21],⟨areaIndex (0,3,7),true,(58799/500000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 40, 60, 49, 14, 1, 20],⟨areaIndex (1,4,7),true,(77467/500000)⟩⟩, .regular ⟨.polynomial 19,[77, 38, 57, 68, 75, 40, 30],⟨areaIndex (1,4,8),true,(28803/250000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 0, 58, 46, 60, 41, 28],⟨areaIndex (4,8,9),true,(661/6250)⟩⟩, .regular ⟨.polynomial 21,[75, 37, 70, 50, 8, 41, 32],⟨areaIndex (2,4,8),true,(16447/125000)⟩⟩,
   .regular ⟨.polynomial 22,[58, 39, 53, 10, 56, 42, 22],⟨areaIndex (3,4,7),true,(122963/1000000)⟩⟩, .regular ⟨.polynomial 23,[59, 40, 50, 14, 55, 12, 25],⟨areaIndex (4,7,9),true,(24647/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(24647/200000)⟩, ⟨areaIndex (3,4,7),true,(122963/1000000)⟩, ⟨areaIndex (2,4,8),true,(16447/125000)⟩,
   ⟨areaIndex (4,8,9),true,(661/6250)⟩, ⟨areaIndex (1,4,8),true,(28803/250000)⟩, ⟨areaIndex (1,4,7),true,(77467/500000)⟩,
   ⟨areaIndex (0,3,7),true,(58799/500000)⟩, ⟨areaIndex (3,4,7),true,(121387/1000000)⟩, ⟨areaIndex (1,5,7),true,(219179/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(118037/1000000)⟩, ⟨areaIndex (0,8,9),true,(124111/1000000)⟩, ⟨areaIndex (0,2,8),true,(102699/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[9, 70, 61],⟨areaIndex (0,1,9),true,(304037/1000000)⟩⟩, .regular ⟨.polynomial 25,[20, 71, 16],⟨areaIndex (0,2,9),true,(57647/200000)⟩⟩,
   .regular ⟨.polynomial 26,[74, 12, 42],⟨areaIndex (0,5,9),true,(310111/1000000)⟩⟩, .regular ⟨.polynomial 27,[68, 64, 16],⟨areaIndex (1,3,9),true,(872/3125)⟩⟩,
   .regular ⟨.polynomial 28,[8, 21, 49],⟨areaIndex (1,4,5),true,(333089/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 66, 5],⟨areaIndex (1,4,9),true,(371169/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[64, 61, 7],⟨areaIndex (2,3,4),true,(308963/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 23, 52],⟨areaIndex (2,4,5),true,(346703/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[63, 23, 8],⟨areaIndex (2,4,9),true,(155437/500000)⟩⟩, .regular ⟨.polynomial 33,[25, 33, 49],⟨areaIndex (2,8,9),false,(616187/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (2,4,5),false,(344563/500000)⟩⟩, .regular ⟨.polynomial 35,[64],⟨areaIndex (4,5,9),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(344563/500000)⟩, ⟨areaIndex (2,8,9),false,(616187/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(155437/500000)⟩, ⟨areaIndex (2,4,5),true,(346703/1000000)⟩, ⟨areaIndex (2,3,4),true,(308963/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(371169/1000000)⟩, ⟨areaIndex (1,4,5),true,(333089/1000000)⟩, ⟨areaIndex (1,3,9),true,(872/3125)⟩,
   ⟨areaIndex (0,5,9),true,(310111/1000000)⟩, ⟨areaIndex (0,2,9),true,(57647/200000)⟩, ⟨areaIndex (0,1,9),true,(304037/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[81],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 37,[87],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 38,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[53, 30, 85, 34, 91, 8, 64],⟨areaIndex (3,4,7),true,(133439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[52, 61, 88, 89, 15, 10, 78],⟨areaIndex (1,8,9),true,(72667/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[53, 62, 89, 90, 96, 10, 76],⟨areaIndex (2,3,8),true,(362177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[54, 63, 90, 91, 37, 73, 36],⟨areaIndex (2,7,8),true,(1591/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[55, 64, 91, 92, 17, 10, 72],⟨areaIndex (2,8,9),true,(343811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[56, 65, 92, 93, 26, 4, 68],⟨areaIndex (3,7,8),true,(140591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[57, 66, 93, 94, 91, 21, 62],⟨areaIndex (7,8,9),true,(121051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[57, 62, 32, 94, 98, 73, 71],⟨areaIndex (3,4,8),true,(49093/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[57, 81, 88, 91, 27, 25, 0],⟨areaIndex (4,7,8),true,(52471/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(52471/500000)⟩, ⟨areaIndex (3,4,8),true,(49093/500000)⟩, ⟨areaIndex (7,8,9),true,(121051/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(140591/1000000)⟩, ⟨areaIndex (2,8,9),true,(343811/1000000)⟩, ⟨areaIndex (2,7,8),true,(1591/15625)⟩,
   ⟨areaIndex (2,3,8),true,(362177/1000000)⟩, ⟨areaIndex (1,8,9),true,(72667/200000)⟩, ⟨areaIndex (3,4,7),true,(133439/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[54, 69, 41, 28, 20, 73, 36],⟨areaIndex (3,8,9),true,(117961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[53, 66, 86, 33, 21, 37],⟨areaIndex (3,7,9),true,(46709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[53, 10, 81, 84, 50, 38, 70],⟨areaIndex (5,7,9),false,(34773/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[12, 74, 43, 9, 96, 14],⟨areaIndex (1,2,8),true,(5959/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[53, 28, 43, 83, 14, 102, 25],⟨areaIndex (0,5,7),true,(141803/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[54, 29, 44, 84, 16, 24, 91],⟨areaIndex (1,5,7),true,(87151/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[55, 30, 45, 85, 2, 34, 13],⟨areaIndex (1,7,8),true,(158579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[56, 31, 46, 86, 23, 84],⟨areaIndex (2,5,7),true,(38753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[56, 73, 47, 0, 25, 83, 81],⟨areaIndex (3,4,7),true,(4137/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[57, 73, 13, 49, 116, 115, 32],⟨areaIndex (0,1,8),true,(124003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[58, 74, 14, 50, 27, 85, 83],⟨areaIndex (3,4,8),true,(2929/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[25, 13, 50, 16, 118, 1, 34],⟨areaIndex (0,1,7),true,(26527/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(26527/200000)⟩, ⟨areaIndex (3,4,8),true,(2929/25000)⟩, ⟨areaIndex (0,1,8),true,(124003/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(4137/25000)⟩, ⟨areaIndex (2,5,7),true,(38753/250000)⟩, ⟨areaIndex (1,7,8),true,(158579/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(87151/250000)⟩, ⟨areaIndex (0,5,7),true,(141803/500000)⟩, ⟨areaIndex (1,2,8),true,(5959/40000)⟩,
   ⟨areaIndex (5,7,9),false,(34773/62500)⟩, ⟨areaIndex (3,7,9),true,(46709/500000)⟩, ⟨areaIndex (3,8,9),true,(117961/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[9, 14, 76, 78, 7, 33],⟨areaIndex (0,5,8),true,(99243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[10, 15, 77, 79, 5, 90],⟨areaIndex (2,5,8),true,(141917/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 80],⟨areaIndex (1,5,9),true,(758429/1000000)⟩⟩, .regular ⟨.polynomial 40,[20, 81],⟨areaIndex (2,3,5),true,(350837/500000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 82],⟨areaIndex (2,5,9),true,(350837/500000)⟩⟩, .regular ⟨.polynomial 42,[5, 111, 102],⟨areaIndex (0,1,9),true,(63727/200000)⟩⟩,
   .regular ⟨.polynomial 43,[115, 5, 87],⟨areaIndex (0,4,5),true,(285243/1000000)⟩⟩, .regular ⟨.polynomial 44,[108, 104, 17],⟨areaIndex (1,3,9),true,(139709/500000)⟩⟩,
   .regular ⟨.polynomial 45,[72, 14, 105],⟨areaIndex (5,7,9),false,(257269/500000)⟩⟩, .regular ⟨.polynomial 46,[103, 100, 12],⟨areaIndex (2,3,4),true,(8787/25000)⟩⟩,
   .regular ⟨.polynomial 47,[48, 8, 91],⟨areaIndex (2,4,5),true,(366493/1000000)⟩⟩, .regular ⟨.polynomial 48,[92, 23, 89],⟨areaIndex (4,5,7),true,(145471/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(145471/500000)⟩, ⟨areaIndex (2,4,5),true,(366493/1000000)⟩, ⟨areaIndex (2,3,4),true,(8787/25000)⟩,
   ⟨areaIndex (5,7,9),false,(257269/500000)⟩, ⟨areaIndex (1,3,9),true,(139709/500000)⟩, ⟨areaIndex (0,4,5),true,(285243/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(63727/200000)⟩, ⟨areaIndex (2,5,9),true,(350837/500000)⟩, ⟨areaIndex (2,3,5),true,(350837/500000)⟩,
   ⟨areaIndex (1,5,9),true,(758429/1000000)⟩, ⟨areaIndex (2,5,8),true,(141917/1000000)⟩, ⟨areaIndex (0,5,8),true,(99243/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[90, 88, 26],⟨areaIndex (5,7,9),true,(307051/1000000)⟩⟩, .regular ⟨.polynomial 50,[118, 2, 36, 3, 34],⟨areaIndex (1,2,4),true,(220853/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 65, 105, 9, 75],⟨areaIndex (2,5,7),true,(159131/1000000)⟩⟩, .regular ⟨.polynomial 51,[129, 102, 8, 5, 40],⟨areaIndex (0,3,4),true,(195431/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[38, 103, 9, 12, 41],⟨areaIndex (0,3,5),true,(41011/125000)⟩⟩, .regular ⟨.polynomial 53,[39, 97, 10, 12, 42],⟨areaIndex (0,5,9),true,(173321/500000)⟩⟩,
   .regular ⟨.polynomial 54,[25, 94, 0, 96, 9],⟨areaIndex (0,5,8),true,(113913/1000000)⟩⟩, .regular ⟨.polynomial 6,[25, 95, 16, 97, 10],⟨areaIndex (1,5,8),true,(20009/100000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 96, 18, 68, 80],⟨areaIndex (3,5,8),true,(1991/20000)⟩⟩, .regular ⟨.polynomial 7,[6, 97, 16, 99, 12],⟨areaIndex (2,5,8),true,(31117/200000)⟩⟩,
   .regular ⟨.polynomial 56,[16, 70, 4, 14, 86],⟨areaIndex (0,3,9),true,(142399/1000000)⟩⟩, .regular ⟨.polynomial 8,[126, 10, 120, 18, 87],⟨areaIndex (2,7,9),true,(49057/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(49057/500000)⟩, ⟨areaIndex (0,3,9),true,(142399/1000000)⟩, ⟨areaIndex (2,5,8),true,(31117/200000)⟩,
   ⟨areaIndex (3,5,8),true,(1991/20000)⟩, ⟨areaIndex (1,5,8),true,(20009/100000)⟩, ⟨areaIndex (0,5,8),true,(113913/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(173321/500000)⟩, ⟨areaIndex (0,3,5),true,(41011/125000)⟩, ⟨areaIndex (0,3,4),true,(195431/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(159131/1000000)⟩, ⟨areaIndex (1,2,4),true,(220853/1000000)⟩, ⟨areaIndex (5,7,9),true,(307051/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[16, 104, 21, 109, 89],⟨areaIndex (3,5,9),true,(31641/250000)⟩⟩, .regular ⟨.polynomial 10,[17, 12, 122, 0, 89],⟨areaIndex (3,7,9),true,(102041/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[128, 132, 1, 26, 18, 33, 90],⟨areaIndex (0,3,7),true,(159543/1000000)⟩⟩, .regular ⟨.polynomial 58,[23, 21, 10, 130, 49, 19, 91],⟨areaIndex (0,2,3),true,(173639/500000)⟩⟩,
   .regular ⟨.polynomial 59,[50, 125, 13, 22, 35, 131, 92],⟨areaIndex (0,2,7),true,(13469/125000)⟩⟩, .regular ⟨.polynomial 14,[126, 143, 135, 15, 23, 120, 90],⟨areaIndex (0,1,7),true,(134693/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 8, 31, 52, 139, 26, 55],⟨areaIndex (0,3,8),true,(186249/1000000)⟩⟩, .regular ⟨.polynomial 61,[0, 26, 42, 53, 8, 9, 52],⟨areaIndex (0,8,9),true,(102399/500000)⟩⟩,
   .regular ⟨.polynomial 18,[137, 20, 134, 123, 55, 35, 53],⟨areaIndex (1,4,7),true,(202707/1000000)⟩⟩, .regular ⟨.polynomial 19,[151, 72, 30, 142, 27, 114, 104],⟨areaIndex (1,4,8),true,(63919/500000)⟩⟩,
   .regular ⟨.polynomial 62,[6, 115, 30, 143, 56, 35, 107],⟨areaIndex (2,4,8),true,(151357/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 1, 32, 36, 27, 116, 103],⟨areaIndex (4,8,9),true,(132353/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(132353/1000000)⟩, ⟨areaIndex (2,4,8),true,(151357/1000000)⟩, ⟨areaIndex (1,4,8),true,(63919/500000)⟩,
   ⟨areaIndex (1,4,7),true,(202707/1000000)⟩, ⟨areaIndex (0,8,9),true,(102399/500000)⟩, ⟨areaIndex (0,3,8),true,(186249/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(134693/1000000)⟩, ⟨areaIndex (0,2,7),true,(13469/125000)⟩, ⟨areaIndex (0,2,3),true,(173639/500000)⟩,
   ⟨areaIndex (0,3,7),true,(159543/1000000)⟩, ⟨areaIndex (3,7,9),true,(102041/1000000)⟩, ⟨areaIndex (3,5,9),true,(31641/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[26, 23, 123, 12, 25, 10, 57],⟨areaIndex (4,7,9),true,(4257/25000)⟩⟩, .regular ⟨.polynomial 24,[7, 143, 134],⟨areaIndex (0,1,9),true,(320693/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[9, 11, 132],⟨areaIndex (0,2,3),true,(72059/200000)⟩⟩, .regular ⟨.polynomial 25,[10, 145, 15],⟨areaIndex (0,2,9),true,(149433/500000)⟩⟩,
   .regular ⟨.polynomial 64,[149, 21, 121],⟨areaIndex (0,4,5),true,(299913/1000000)⟩⟩, .regular ⟨.polynomial 26,[22, 9, 117],⟨areaIndex (0,5,9),true,(411711/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[111, 106, 37],⟨areaIndex (1,2,5),false,(714079/1000000)⟩⟩, .regular ⟨.polynomial 27,[144, 140, 17],⟨areaIndex (1,3,9),true,(288041/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 24, 125],⟨areaIndex (1,4,5),true,(6577/15625)⟩⟩, .regular ⟨.polynomial 66,[0, 109, 69],⟨areaIndex (1,4,9),false,(420607/500000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 143, 9],⟨areaIndex (1,4,9),true,(465987/1000000)⟩⟩, .regular ⟨.polynomial 67,[111, 144, 34],⟨areaIndex (1,5,7),false,(556091/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(556091/1000000)⟩, ⟨areaIndex (1,4,9),true,(465987/1000000)⟩, ⟨areaIndex (1,4,9),false,(420607/500000)⟩,
   ⟨areaIndex (1,4,5),true,(6577/15625)⟩, ⟨areaIndex (1,3,9),true,(288041/1000000)⟩, ⟨areaIndex (1,2,5),false,(714079/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(411711/1000000)⟩, ⟨areaIndex (0,4,5),true,(299913/1000000)⟩, ⟨areaIndex (0,2,9),true,(149433/500000)⟩,
   ⟨areaIndex (0,2,3),true,(72059/200000)⟩, ⟨areaIndex (0,1,9),true,(320693/1000000)⟩, ⟨areaIndex (4,7,9),true,(4257/25000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[13, 26, 129],⟨areaIndex (2,4,5),true,(199971/500000)⟩⟩, .regular ⟨.polynomial 32,[140, 25, 12],⟨areaIndex (2,4,9),true,(180697/500000)⟩⟩,
   .regular ⟨.polynomial 68,[29, 65, 128],⟨areaIndex (3,5,7),true,(333141/1000000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,9),false,(300029/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2],⟨areaIndex (2,4,5),false,(319303/500000)⟩⟩, .regular ⟨.polynomial 35,[48],⟨areaIndex (4,5,9),false,(149163/500000)⟩⟩,
   .support 69 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [42, 45] ⟨areaIndex (4,5,9),true,(72303/500000)⟩, .regular ⟨.polynomial 37,[14],⟨areaIndex (0,2,5),true,(299913/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[7],⟨areaIndex (2,3,4),false,(300029/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[130, 36, 38, 26, 163, 31, 44],⟨areaIndex (7,8,9),true,(140527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[130, 139, 39, 167, 20, 11, 55],⟨areaIndex (1,8,9),true,(400567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[131, 140, 40, 168, 20, 49, 55],⟨areaIndex (2,3,8),true,(398053/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(398053/1000000)⟩, ⟨areaIndex (1,8,9),true,(400567/1000000)⟩, ⟨areaIndex (7,8,9),true,(140527/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(300029/500000)⟩, ⟨areaIndex (0,2,5),true,(299913/1000000)⟩, ⟨areaIndex (4,5,9),true,(72303/500000)⟩,
   ⟨areaIndex (4,5,9),false,(149163/500000)⟩, ⟨areaIndex (2,4,5),false,(319303/500000)⟩, ⟨areaIndex (2,4,9),false,(300029/500000)⟩,
   ⟨areaIndex (3,5,7),true,(333141/1000000)⟩, ⟨areaIndex (2,4,9),true,(180697/500000)⟩, ⟨areaIndex (2,4,5),true,(199971/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[132, 141, 41, 169, 31, 151, 45],⟨areaIndex (2,7,8),true,(25873/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[133, 142, 42, 170, 21, 11, 56],⟨areaIndex (2,8,9),true,(361057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[134, 143, 43, 171, 35, 65, 11],⟨areaIndex (3,7,8),true,(91503/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[133, 157, 164, 167, 29, 28, 64],⟨areaIndex (4,7,8),true,(123173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,2, true⟩,[128, 51, 161, 70, 21, 133],⟨areaIndex (1,2,7),false,(195993/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[129, 52, 162, 71, 21, 40],⟨areaIndex (3,7,9),true,(10481/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 69, 157, 160, 87, 153],⟨areaIndex (3,5,7),false,(152861/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[88, 46, 45, 7, 172, 90],⟨areaIndex (1,2,8),true,(170303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[16, 31, 44, 159, 12, 27, 26],⟨areaIndex (0,5,7),true,(7931/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[17, 32, 45, 160, 92, 24, 66],⟨areaIndex (1,5,7),true,(37651/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[18, 33, 46, 161, 2, 36, 11],⟨areaIndex (1,7,8),true,(182157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[19, 34, 47, 162, 22, 66],⟨areaIndex (2,5,7),true,(87071/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(87071/500000)⟩, ⟨areaIndex (1,7,8),true,(182157/1000000)⟩, ⟨areaIndex (1,5,7),true,(37651/100000)⟩,
   ⟨areaIndex (0,5,7),true,(7931/25000)⟩, ⟨areaIndex (1,2,8),true,(170303/1000000)⟩, ⟨areaIndex (3,5,7),false,(152861/250000)⟩,
   ⟨areaIndex (3,7,9),true,(10481/100000)⟩, ⟨areaIndex (1,2,7),false,(195993/500000)⟩, ⟨areaIndex (4,7,8),true,(123173/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(91503/500000)⟩, ⟨areaIndex (2,8,9),true,(361057/1000000)⟩, ⟨areaIndex (2,7,8),true,(25873/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[132, 59, 48, 0, 191, 190, 34],⟨areaIndex (0,1,7),true,(17587/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[133, 60, 49, 1, 63, 160, 158],⟨areaIndex (3,4,7),true,(188471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[134, 150, 12, 52, 64, 161, 159],⟨areaIndex (3,4,8),true,(30479/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[135, 151, 13, 53, 71, 50],⟨areaIndex (3,5,8),true,(12773/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[9, 154, 13, 0, 181, 99, 180],⟨areaIndex (1,2,8),true,(553/3125)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[68, 19, 153, 155, 8, 35],⟨areaIndex (0,5,8),true,(65877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[69, 20, 154, 156, 8, 75],⟨areaIndex (1,5,8),true,(102567/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[70, 21, 155, 157, 26, 170, 29],⟨areaIndex (2,4,8),false,(81407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[71, 22, 156, 158, 8, 75],⟨areaIndex (2,5,8),true,(158299/1000000)⟩⟩, .support 71 ⟨areaIndex (1,2,5), areaIndex (1,2,7), areaIndex (1,5,7), (1156/625)⟩ [33, 16] ⟨areaIndex (1,2,5),false,(705637/1000000)⟩,
   .regular ⟨.polynomial 39,[11, 160],⟨areaIndex (1,5,9),true,(782007/1000000)⟩⟩, .regular ⟨.polynomial 40,[22, 161],⟨areaIndex (2,3,5),true,(351671/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(351671/500000)⟩, ⟨areaIndex (1,5,9),true,(782007/1000000)⟩, ⟨areaIndex (1,2,5),false,(705637/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(158299/1000000)⟩, ⟨areaIndex (2,4,8),false,(81407/250000)⟩, ⟨areaIndex (1,5,8),true,(102567/500000)⟩,
   ⟨areaIndex (0,5,8),true,(65877/500000)⟩, ⟨areaIndex (1,2,8),true,(553/3125)⟩, ⟨areaIndex (3,5,8),true,(12773/125000)⟩,
   ⟨areaIndex (3,4,8),true,(30479/250000)⟩, ⟨areaIndex (3,4,7),true,(188471/1000000)⟩, ⟨areaIndex (0,1,7),true,(17587/125000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[23, 162],⟨areaIndex (2,5,9),true,(351671/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 191, 182],⟨areaIndex (0,1,9),true,(40837/125000)⟩⟩,
   .regular ⟨.polynomial 43,[195, 8, 167],⟨areaIndex (0,4,5),true,(158877/500000)⟩⟩, .regular ⟨.polynomial 72,[9, 55, 163],⟨areaIndex (0,5,9),true,(26847/62500)⟩⟩,
   .regular ⟨.polynomial 44,[189, 185, 22],⟨areaIndex (1,3,9),true,(29081/100000)⟩⟩, .regular ⟨.polynomial 73,[55, 10, 170],⟨areaIndex (1,4,5),true,(106493/250000)⟩⟩,
   .regular ⟨.polynomial 45,[154, 20, 187],⟨areaIndex (5,7,9),false,(60829/125000)⟩⟩, .regular ⟨.polynomial 46,[185, 182, 17],⟨areaIndex (2,3,4),true,(374471/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[57, 11, 173],⟨areaIndex (2,4,5),true,(12583/31250)⟩⟩, .regular ⟨.polynomial 74,[17, 30, 171],⟨areaIndex (3,5,7),true,(37819/100000)⟩⟩,
   .regular ⟨.polynomial 48,[175, 30, 172],⟨areaIndex (4,5,7),true,(309173/1000000)⟩⟩, .regular ⟨.polynomial 49,[173, 171, 37],⟨areaIndex (5,7,9),true,(326527/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(326527/1000000)⟩, ⟨areaIndex (4,5,7),true,(309173/1000000)⟩, ⟨areaIndex (3,5,7),true,(37819/100000)⟩,
   ⟨areaIndex (2,4,5),true,(12583/31250)⟩, ⟨areaIndex (2,3,4),true,(374471/1000000)⟩, ⟨areaIndex (5,7,9),false,(60829/125000)⟩,
   ⟨areaIndex (1,4,5),true,(106493/250000)⟩, ⟨areaIndex (1,3,9),true,(29081/100000)⟩, ⟨areaIndex (0,5,9),true,(26847/62500)⟩,
   ⟨areaIndex (0,4,5),true,(158877/500000)⟩, ⟨areaIndex (0,1,9),true,(40837/125000)⟩, ⟨areaIndex (2,5,9),true,(351671/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 75,[214, 49, 10, 6, 160],⟨areaIndex (0,1,4),true,(190871/1000000)⟩⟩, .regular ⟨.polynomial 50,[202, 4, 120, 5, 118],⟨areaIndex (1,2,4),true,(4781/20000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 74, 189, 13, 46],⟨areaIndex (2,5,7),true,(43711/250000)⟩⟩, .regular ⟨.polynomial 76,[213, 24, 208, 7, 19],⟨areaIndex (0,3,4),true,(122759/500000)⟩⟩,
   .regular ⟨.polynomial 54,[31, 176, 12, 178, 9],⟨areaIndex (0,5,8),true,(142719/1000000)⟩⟩, .regular ⟨.polynomial 6,[31, 177, 18, 179, 10],⟨areaIndex (1,5,8),true,(221403/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 178, 21, 77, 162],⟨areaIndex (3,5,8),true,(1606/15625)⟩⟩, .regular ⟨.polynomial 7,[4, 179, 18, 181, 12],⟨areaIndex (2,5,8),true,(167829/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[205, 8, 201, 10, 56],⟨areaIndex (3,7,9),true,(3683/31250)⟩⟩, .regular ⟨.polynomial 8,[208, 9, 202, 20, 169],⟨areaIndex (2,7,9),true,(100171/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[17, 51, 23, 191, 60],⟨areaIndex (3,5,9),true,(27289/200000)⟩⟩, .regular ⟨.polynomial 78,[0, 10, 24, 7, 18, 20, 175],⟨areaIndex (0,4,9),true,(156799/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(156799/500000)⟩, ⟨areaIndex (3,5,9),true,(27289/200000)⟩, ⟨areaIndex (2,7,9),true,(100171/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(3683/31250)⟩, ⟨areaIndex (2,5,8),true,(167829/1000000)⟩, ⟨areaIndex (3,5,8),true,(1606/15625)⟩,
   ⟨areaIndex (1,5,8),true,(221403/1000000)⟩, ⟨areaIndex (0,5,8),true,(142719/1000000)⟩, ⟨areaIndex (0,3,4),true,(122759/500000)⟩,
   ⟨areaIndex (2,5,7),true,(43711/250000)⟩, ⟨areaIndex (1,2,4),true,(4781/20000)⟩, ⟨areaIndex (0,1,4),true,(190871/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 79,[16, 6, 195, 31, 24, 74, 55],⟨areaIndex (1,3,8),true,(59279/200000)⟩⟩, .regular ⟨.polynomial 59,[53, 206, 10, 23, 40, 212, 173],⟨areaIndex (0,2,7),true,(14971/125000)⟩⟩,
   .regular ⟨.polynomial 80,[228, 203, 22, 215, 24, 26, 174],⟨areaIndex (0,2,3),true,(374707/1000000)⟩⟩, .regular ⟨.polynomial 14,[208, 225, 217, 13, 25, 202, 59],⟨areaIndex (0,1,7),true,(72521/500000)⟩⟩,
   .regular ⟨.polynomial 81,[190, 62, 188, 203, 16, 77, 59],⟨areaIndex (7,8,9),true,(143563/1000000)⟩⟩, .regular ⟨.polynomial 60,[13, 9, 38, 57, 222, 29, 60],⟨areaIndex (0,3,8),true,(224207/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[223, 29, 78, 58, 6, 10, 61],⟨areaIndex (0,8,9),true,(247/1000)⟩⟩, .regular ⟨.polynomial 17,[233, 10, 27, 216, 29, 21, 179],⟨areaIndex (0,3,7),true,(2851/15625)⟩⟩,
   .regular ⟨.polynomial 18,[221, 21, 218, 207, 139, 42, 137],⟨areaIndex (1,4,7),true,(53847/250000)⟩⟩, .regular ⟨.polynomial 19,[235, 81, 34, 226, 31, 198, 188],⟨areaIndex (1,4,8),true,(33533/250000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 199, 34, 227, 62, 43, 191],⟨areaIndex (2,4,8),true,(159007/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 1, 36, 44, 30, 200, 187],⟨areaIndex (4,8,9),true,(71057/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(71057/500000)⟩, ⟨areaIndex (2,4,8),true,(159007/1000000)⟩, ⟨areaIndex (1,4,8),true,(33533/250000)⟩,
   ⟨areaIndex (1,4,7),true,(53847/250000)⟩, ⟨areaIndex (0,3,7),true,(2851/15625)⟩, ⟨areaIndex (0,8,9),true,(247/1000)⟩,
   ⟨areaIndex (0,3,8),true,(224207/1000000)⟩, ⟨areaIndex (7,8,9),true,(143563/1000000)⟩, ⟨areaIndex (0,1,7),true,(72521/500000)⟩,
   ⟨areaIndex (0,2,3),true,(374707/1000000)⟩, ⟨areaIndex (0,2,7),true,(14971/125000)⟩, ⟨areaIndex (1,3,8),true,(59279/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[28, 24, 207, 14, 27, 15, 141],⟨areaIndex (4,7,9),true,(49351/250000)⟩⟩, .regular ⟨.polynomial 24,[9, 227, 218],⟨areaIndex (0,1,9),true,(165521/500000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 6, 216],⟨areaIndex (0,2,3),true,(12351/31250)⟩⟩, .regular ⟨.polynomial 25,[13, 229, 17],⟨areaIndex (0,2,9),true,(312939/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[233, 23, 205],⟨areaIndex (0,4,5),true,(328719/1000000)⟩⟩, .regular ⟨.polynomial 26,[24, 10, 201],⟨areaIndex (0,5,9),true,(482719/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[227, 223, 21],⟨areaIndex (1,3,9),true,(18991/62500)⟩⟩, .regular ⟨.polynomial 28,[9, 25, 208],⟨areaIndex (1,4,5),true,(89707/200000)⟩⟩,
   .regular ⟨.polynomial 66,[81, 192, 74],⟨areaIndex (1,4,5),false,(788481/1000000)⟩⟩, .regular ⟨.polynomial 66,[1, 193, 75],⟨areaIndex (1,4,9),false,(805933/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 227, 9],⟨areaIndex (1,4,9),true,(7903/15625)⟩⟩, .regular ⟨.polynomial 67,[61, 228, 35],⟨areaIndex (1,5,9),true,(796037/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(796037/1000000)⟩, ⟨areaIndex (1,4,9),true,(7903/15625)⟩, ⟨areaIndex (1,4,9),false,(805933/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(788481/1000000)⟩, ⟨areaIndex (1,4,5),true,(89707/200000)⟩, ⟨areaIndex (1,3,9),true,(18991/62500)⟩,
   ⟨areaIndex (0,5,9),true,(482719/1000000)⟩, ⟨areaIndex (0,4,5),true,(328719/1000000)⟩, ⟨areaIndex (0,2,9),true,(312939/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(12351/31250)⟩, ⟨areaIndex (0,1,9),true,(165521/500000)⟩, ⟨areaIndex (4,7,9),true,(49351/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[13, 28, 213],⟨areaIndex (2,4,5),true,(104959/250000)⟩⟩, .regular ⟨.polynomial 32,[224, 27, 12],⟨areaIndex (2,4,9),true,(15623/40000)⟩⟩,
   .regular ⟨.polynomial 68,[31, 71, 212],⟨areaIndex (3,5,7),true,(37879/100000)⟩⟩, .regular ⟨.polynomial 83,[213, 211, 22],⟨areaIndex (5,7,9),true,(329563/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3],⟨areaIndex (2,4,9),false,(145041/250000)⟩⟩, .regular ⟨.polynomial 34,[3],⟨areaIndex (2,4,5),false,(24377/40000)⟩⟩,
   .regular ⟨.polynomial 35,[53],⟨areaIndex (4,5,9),false,(148329/500000)⟩⟩, .support 69 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [44, 48] ⟨areaIndex (4,5,9),true,(81051/500000)⟩,
   .regular ⟨.polynomial 37,[15],⟨areaIndex (0,2,5),true,(328719/1000000)⟩⟩, .regular ⟨.polynomial 70,[8],⟨areaIndex (2,3,4),false,(145041/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[215, 39, 41, 28, 248, 37, 6],⟨areaIndex (7,8,9),true,(158761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[215, 224, 42, 252, 33, 234, 44],⟨areaIndex (2,7,8),true,(10709/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(10709/100000)⟩, ⟨areaIndex (7,8,9),true,(158761/1000000)⟩, ⟨areaIndex (2,3,4),false,(145041/250000)⟩,
   ⟨areaIndex (0,2,5),true,(328719/1000000)⟩, ⟨areaIndex (4,5,9),true,(81051/500000)⟩, ⟨areaIndex (4,5,9),false,(148329/500000)⟩,
   ⟨areaIndex (2,4,5),false,(24377/40000)⟩, ⟨areaIndex (2,4,9),false,(145041/250000)⟩, ⟨areaIndex (5,7,9),true,(329563/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(37879/100000)⟩, ⟨areaIndex (2,4,9),true,(15623/40000)⟩, ⟨areaIndex (2,4,5),true,(104959/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[216, 225, 43, 253, 20, 10, 59],⟨areaIndex (2,8,9),true,(379041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[217, 226, 44, 254, 29, 71, 10],⟨areaIndex (3,7,8),true,(26141/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[216, 240, 247, 250, 28, 27, 71],⟨areaIndex (4,7,8),true,(128523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[18, 228, 45, 29, 20, 232, 40],⟨areaIndex (3,8,9),true,(6263/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,2, true⟩,[212, 12, 245, 78, 66, 217],⟨areaIndex (1,2,7),false,(182769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[213, 13, 246, 79, 213],⟨areaIndex (1,5,7),false,(533579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[214, 14, 247, 80, 253, 65],⟨areaIndex (2,7,9),true,(50233/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[215, 15, 248, 81, 24, 44],⟨areaIndex (3,7,9),true,(29501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[10, 78, 243, 246, 29, 266],⟨areaIndex (0,2,7),true,(122683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 79, 244, 247, 174, 240],⟨areaIndex (3,5,7),false,(601309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[12, 80, 245, 248, 17, 239],⟨areaIndex (4,7,9),false,(379257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[18, 34, 4, 246, 274, 58, 33],⟨areaIndex (0,1,7),true,(74053/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(74053/500000)⟩, ⟨areaIndex (4,7,9),false,(379257/1000000)⟩, ⟨areaIndex (3,5,7),false,(601309/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(122683/1000000)⟩, ⟨areaIndex (3,7,9),true,(29501/250000)⟩, ⟨areaIndex (2,7,9),true,(50233/500000)⟩,
   ⟨areaIndex (1,5,7),false,(533579/1000000)⟩, ⟨areaIndex (1,2,7),false,(182769/500000)⟩, ⟨areaIndex (3,8,9),true,(6263/50000)⟩,
   ⟨areaIndex (4,7,8),true,(128523/1000000)⟩, ⟨areaIndex (3,7,8),true,(26141/125000)⟩, ⟨areaIndex (2,8,9),true,(379041/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[19, 35, 5, 247, 15, 31, 30],⟨areaIndex (0,5,7),true,(70681/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[20, 36, 6, 248, 180, 29, 25],⟨areaIndex (1,5,7),true,(195619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[21, 37, 7, 249, 25, 73],⟨areaIndex (2,5,7),true,(185447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[219, 23, 8, 0, 67, 246, 244],⟨areaIndex (3,4,7),true,(40917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[220, 236, 15, 56, 68, 247, 245],⟨areaIndex (3,4,8),true,(15561/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[221, 237, 16, 57, 77, 54],⟨areaIndex (3,5,8),true,(106229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[8, 240, 16, 0, 39, 21, 9],⟨areaIndex (0,2,8),true,(59123/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[9, 241, 17, 1, 268, 186, 267],⟨areaIndex (1,2,8),true,(37291/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,9, false⟩,[10, 242, 18, 2, 249, 25, 9],⟨areaIndex (4,8,9),false,(27749/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,1, false⟩,[74, 22, 241, 243, 283, 9, 43],⟨areaIndex (0,1,8),true,(149023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[75, 23, 242, 244, 9, 40],⟨areaIndex (0,5,8),true,(159791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[76, 24, 243, 245, 9, 35],⟨areaIndex (1,5,8),true,(226899/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(226899/1000000)⟩, ⟨areaIndex (0,5,8),true,(159791/1000000)⟩, ⟨areaIndex (0,1,8),true,(149023/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(27749/100000)⟩, ⟨areaIndex (1,2,8),true,(37291/200000)⟩, ⟨areaIndex (0,2,8),true,(59123/250000)⟩,
   ⟨areaIndex (3,5,8),true,(106229/1000000)⟩, ⟨areaIndex (3,4,8),true,(15561/125000)⟩, ⟨areaIndex (3,4,7),true,(40917/200000)⟩,
   ⟨areaIndex (2,5,7),true,(185447/1000000)⟩, ⟨areaIndex (1,5,7),true,(195619/500000)⟩, ⟨areaIndex (0,5,7),true,(70681/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,1,7, true⟩,[77, 25, 244, 246, 18, 265],⟨areaIndex (1,7,8),false,(155931/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[78, 26, 245, 247, 31, 260, 35],⟨areaIndex (2,4,8),false,(71019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[79, 27, 246, 248, 11, 85],⟨areaIndex (2,5,8),true,(2654/15625)⟩⟩, .support 71 ⟨areaIndex (1,2,5), areaIndex (1,2,7), areaIndex (1,5,7), (1156/625)⟩ [21, 22] ⟨areaIndex (1,2,5),false,(133001/200000)⟩,
   .regular ⟨.polynomial 40,[28, 250],⟨areaIndex (2,3,5),true,(35347/50000)⟩⟩, .regular ⟨.polynomial 41,[29, 251],⟨areaIndex (2,5,9),true,(35347/50000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 280, 271],⟨areaIndex (0,1,9),true,(167053/500000)⟩⟩, .regular ⟨.polynomial 43,[284, 8, 256],⟨areaIndex (0,4,5),true,(345791/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[9, 61, 252],⟨areaIndex (0,5,9),true,(499791/1000000)⟩⟩, .regular ⟨.polynomial 84,[68, 9, 15],⟨areaIndex (1,3,5),true,(629523/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[279, 275, 26],⟨areaIndex (1,3,9),true,(76001/250000)⟩⟩, .regular ⟨.polynomial 73,[61, 11, 260],⟨areaIndex (1,4,5),true,(454031/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(454031/1000000)⟩, ⟨areaIndex (1,3,9),true,(76001/250000)⟩, ⟨areaIndex (1,3,5),true,(629523/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(499791/1000000)⟩, ⟨areaIndex (0,4,5),true,(345791/1000000)⟩, ⟨areaIndex (0,1,9),true,(167053/500000)⟩,
   ⟨areaIndex (2,5,9),true,(35347/50000)⟩, ⟨areaIndex (2,3,5),true,(35347/50000)⟩, ⟨areaIndex (1,2,5),false,(133001/200000)⟩,
   ⟨areaIndex (2,5,8),true,(2654/15625)⟩, ⟨areaIndex (2,4,8),false,(71019/250000)⟩, ⟨areaIndex (1,7,8),false,(155931/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 45,[22, 277, 44],⟨areaIndex (1,5,9),true,(813801/1000000)⟩⟩, .regular ⟨.polynomial 45,[245, 23, 278],⟨areaIndex (5,7,9),false,(14747/31250)⟩⟩,
   .regular ⟨.polynomial 85,[246, 14, 258],⟨areaIndex (1,8,9),false,(636243/1000000)⟩⟩, .regular ⟨.polynomial 46,[277, 274, 23],⟨areaIndex (2,3,4),true,(78117/200000)⟩⟩,
   .regular ⟨.polynomial 47,[65, 13, 265],⟨areaIndex (2,4,5),true,(421863/1000000)⟩⟩, .regular ⟨.polynomial 86,[276, 34, 64],⟨areaIndex (2,4,9),true,(39087/100000)⟩⟩,
   .regular ⟨.polynomial 74,[24, 40, 264],⟨areaIndex (3,5,7),true,(408357/1000000)⟩⟩, .regular ⟨.polynomial 48,[268, 40, 265],⟨areaIndex (4,5,7),true,(314523/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[266, 264, 45],⟨areaIndex (5,7,9),true,(344761/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 267, 265],⟨areaIndex (7,8,9),false,(17869/62500)⟩⟩,
   .regular ⟨.polynomial 75,[308, 59, 15, 10, 254],⟨areaIndex (0,1,4),true,(207849/1000000)⟩⟩, .regular ⟨.polynomial 50,[296, 6, 214, 7, 212],⟨areaIndex (1,2,4),true,(49983/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(49983/200000)⟩, ⟨areaIndex (0,1,4),true,(207849/1000000)⟩, ⟨areaIndex (7,8,9),false,(17869/62500)⟩,
   ⟨areaIndex (5,7,9),true,(344761/1000000)⟩, ⟨areaIndex (4,5,7),true,(314523/1000000)⟩, ⟨areaIndex (3,5,7),true,(408357/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(39087/100000)⟩, ⟨areaIndex (2,4,5),true,(421863/1000000)⟩, ⟨areaIndex (2,3,4),true,(78117/200000)⟩,
   ⟨areaIndex (1,8,9),false,(636243/1000000)⟩, ⟨areaIndex (5,7,9),false,(14747/31250)⟩, ⟨areaIndex (1,5,9),true,(813801/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 5,[7, 41, 283, 18, 55],⟨areaIndex (2,5,7),true,(1491/8000)⟩⟩, .regular ⟨.polynomial 76,[307, 32, 302, 9, 23],⟨areaIndex (0,3,4),true,(36257/125000)⟩⟩,
   .regular ⟨.polynomial 87,[2, 281, 14, 10, 56],⟨areaIndex (1,3,4),true,(329129/1000000)⟩⟩, .regular ⟨.polynomial 53,[266, 57, 54, 55, 21],⟨areaIndex (0,4,5),false,(166603/250000)⟩⟩,
   .regular ⟨.polynomial 54,[39, 272, 19, 274, 14],⟨areaIndex (0,5,8),true,(84071/500000)⟩⟩, .regular ⟨.polynomial 6,[39, 273, 16, 275, 15],⟨areaIndex (1,5,8),true,(237481/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 274, 24, 276, 16],⟨areaIndex (2,5,8),true,(176049/1000000)⟩⟩, .regular ⟨.polynomial 88,[11, 275, 59, 277, 17],⟨areaIndex (4,5,8),true,(9393/100000)⟩⟩,
   .regular ⟨.polynomial 77,[301, 11, 297, 13, 50],⟨areaIndex (3,7,9),true,(2051/15625)⟩⟩, .regular ⟨.polynomial 89,[55, 277, 53, 279, 11],⟨areaIndex (3,5,8),true,(108771/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[305, 13, 299, 28, 266],⟨areaIndex (2,7,9),true,(51147/500000)⟩⟩, .regular ⟨.polynomial 9,[24, 63, 22, 288, 73],⟨areaIndex (3,5,9),true,(77527/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(77527/500000)⟩, ⟨areaIndex (2,7,9),true,(51147/500000)⟩, ⟨areaIndex (3,5,8),true,(108771/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(2051/15625)⟩, ⟨areaIndex (4,5,8),true,(9393/100000)⟩, ⟨areaIndex (2,5,8),true,(176049/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(237481/1000000)⟩, ⟨areaIndex (0,5,8),true,(84071/500000)⟩, ⟨areaIndex (0,4,5),false,(166603/250000)⟩,
   ⟨areaIndex (1,3,4),true,(329129/1000000)⟩, ⟨areaIndex (0,3,4),true,(36257/125000)⟩, ⟨areaIndex (2,5,7),true,(1491/8000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 78,[0, 13, 23, 10, 25, 28, 272],⟨areaIndex (0,4,9),true,(94297/250000)⟩⟩, .regular ⟨.polynomial 90,[21, 8, 292, 42, 32, 314, 67],⟨areaIndex (0,3,8),true,(251733/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[66, 43, 32, 315, 20, 9, 68],⟨areaIndex (0,8,9),true,(69657/250000)⟩⟩, .regular ⟨.polynomial 92,[1, 304, 59, 51, 0, 308, 38],⟨areaIndex (0,3,9),true,(43529/200000)⟩⟩,
   .regular ⟨.polynomial 79,[24, 10, 295, 44, 35, 90, 70],⟨areaIndex (1,3,8),true,(336251/1000000)⟩⟩, .regular ⟨.polynomial 59,[68, 306, 16, 34, 52, 312, 273],⟨areaIndex (0,2,7),true,(8217/62500)⟩⟩,
   .regular ⟨.polynomial 80,[328, 303, 33, 315, 35, 37, 274],⟨areaIndex (0,2,3),true,(40191/100000)⟩⟩, .regular ⟨.polynomial 14,[308, 325, 317, 19, 36, 302, 74],⟨areaIndex (0,1,7),true,(30589/200000)⟩⟩,
   .regular ⟨.polynomial 81,[290, 26, 288, 303, 23, 93, 74],⟨areaIndex (7,8,9),true,(10237/62500)⟩⟩, .regular ⟨.polynomial 60,[19, 14, 52, 72, 322, 40, 75],⟨areaIndex (0,3,8),true,(258819/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[323, 40, 94, 73, 9, 15, 76],⟨areaIndex (0,8,9),true,(293497/1000000)⟩⟩, .regular ⟨.polynomial 17,[333, 14, 38, 316, 40, 28, 279],⟨areaIndex (0,3,7),true,(204073/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(204073/1000000)⟩, ⟨areaIndex (0,8,9),true,(293497/1000000)⟩, ⟨areaIndex (0,3,8),true,(258819/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(10237/62500)⟩, ⟨areaIndex (0,1,7),true,(30589/200000)⟩, ⟨areaIndex (0,2,3),true,(40191/100000)⟩,
   ⟨areaIndex (0,2,7),true,(8217/62500)⟩, ⟨areaIndex (1,3,8),true,(336251/1000000)⟩, ⟨areaIndex (0,3,9),true,(43529/200000)⟩,
   ⟨areaIndex (0,8,9),true,(69657/250000)⟩, ⟨areaIndex (0,3,8),true,(251733/1000000)⟩, ⟨areaIndex (0,4,9),true,(94297/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 18,[321, 28, 38, 307, 239, 56, 237],⟨areaIndex (1,4,7),true,(22423/100000)⟩⟩, .regular ⟨.polynomial 19,[335, 97, 36, 326, 42, 17, 288],⟨areaIndex (1,4,8),true,(27957/200000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 18, 45, 327, 77, 57, 291],⟨areaIndex (2,4,8),true,(83917/500000)⟩⟩, .regular ⟨.polynomial 93,[10, 325, 5, 316, 53, 18, 29],⟨areaIndex (0,1,3),true,(130993/500000)⟩⟩,
   .regular ⟨.polynomial 23,[36, 31, 307, 17, 35, 19, 241],⟨areaIndex (4,7,9),true,(220007/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 327, 318],⟨areaIndex (0,1,9),true,(67789/200000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 6, 316],⟨areaIndex (0,2,3),true,(85709/200000)⟩⟩, .regular ⟨.polynomial 25,[13, 329, 20],⟨areaIndex (0,2,9),true,(163383/500000)⟩⟩,
   .regular ⟨.polynomial 64,[333, 27, 24],⟨areaIndex (0,4,5),true,(5548/15625)⟩⟩, .regular ⟨.polynomial 26,[28, 10, 301],⟨areaIndex (0,5,9),true,(554639/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[17, 28, 24],⟨areaIndex (1,3,5),true,(682503/1000000)⟩⟩, .regular ⟨.polynomial 27,[328, 324, 26],⟨areaIndex (1,3,9),true,(19829/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(19829/62500)⟩, ⟨areaIndex (1,3,5),true,(682503/1000000)⟩, ⟨areaIndex (0,5,9),true,(554639/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(5548/15625)⟩, ⟨areaIndex (0,2,9),true,(163383/500000)⟩, ⟨areaIndex (0,2,3),true,(85709/200000)⟩,
   ⟨areaIndex (0,1,9),true,(67789/200000)⟩, ⟨areaIndex (4,7,9),true,(220007/1000000)⟩, ⟨areaIndex (0,1,3),true,(130993/500000)⟩,
   ⟨areaIndex (2,4,8),true,(83917/500000)⟩, ⟨areaIndex (1,4,8),true,(27957/200000)⟩, ⟨areaIndex (1,4,7),true,(22423/100000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[10, 30, 28],⟨areaIndex (1,4,5),true,(117799/250000)⟩⟩, .regular ⟨.polynomial 66,[98, 293, 90],⟨areaIndex (1,4,5),false,(11672/15625)⟩⟩,
   .regular ⟨.polynomial 29,[13, 327, 9],⟨areaIndex (1,4,9),true,(537237/1000000)⟩⟩, .regular ⟨.polynomial 95,[13, 48, 66],⟨areaIndex (1,4,9),false,(193487/250000)⟩⟩,
   .regular ⟨.polynomial 67,[74, 329, 43],⟨areaIndex (1,5,9),true,(828999/1000000)⟩⟩, .regular ⟨.polynomial 31,[14, 34, 33],⟨areaIndex (2,4,5),true,(437813/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[325, 31, 13],⟨areaIndex (2,4,9),true,(415301/1000000)⟩⟩, .regular ⟨.polynomial 68,[33, 89, 313],⟨areaIndex (3,5,7),true,(410899/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[36, 89, 314],⟨areaIndex (4,5,7),true,(315453/1000000)⟩⟩, .regular ⟨.polynomial 83,[315, 313, 24],⟨areaIndex (5,7,9),true,(10931/31250)⟩⟩,
   .regular ⟨.polynomial 34,[4],⟨areaIndex (2,4,9),false,(562187/1000000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (2,4,5),false,(584699/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(584699/1000000)⟩, ⟨areaIndex (2,4,9),false,(562187/1000000)⟩, ⟨areaIndex (5,7,9),true,(10931/31250)⟩,
   ⟨areaIndex (4,5,7),true,(315453/1000000)⟩, ⟨areaIndex (3,5,7),true,(410899/1000000)⟩, ⟨areaIndex (2,4,9),true,(415301/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(437813/1000000)⟩, ⟨areaIndex (1,5,9),true,(828999/1000000)⟩, ⟨areaIndex (1,4,9),false,(193487/250000)⟩,
   ⟨areaIndex (1,4,9),true,(537237/1000000)⟩, ⟨areaIndex (1,4,5),false,(11672/15625)⟩, ⟨areaIndex (1,4,5),true,(117799/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 35,[66],⟨areaIndex (4,5,9),false,(14653/50000)⟩⟩, .support 69 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [4, 59] ⟨areaIndex (4,5,9),true,(10621/62500)⟩,
   .regular ⟨.polynomial 36,[70],⟨areaIndex (1,2,3),false,(133001/200000)⟩⟩, .regular ⟨.polynomial 37,[18],⟨areaIndex (0,2,5),true,(5548/15625)⟩⟩,
   .regular ⟨.polynomial 70,[10],⟨areaIndex (2,3,4),false,(562187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[318, 43, 48, 31, 23, 17, 12],⟨areaIndex (1,8,9),true,(236963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[319, 44, 49, 32, 352, 45, 8],⟨areaIndex (7,8,9),true,(35543/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[51, 47, 50, 356, 27, 52, 20],⟨areaIndex (1,3,8),true,(337611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[52, 48, 51, 357, 25, 64, 75],⟨areaIndex (2,3,8),true,(440083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[53, 49, 52, 358, 39, 340, 56],⟨areaIndex (2,7,8),true,(111453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[54, 50, 53, 359, 26, 15, 76],⟨areaIndex (2,8,9),true,(201079/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[55, 51, 54, 360, 35, 91, 15],⟨areaIndex (3,7,8),true,(46613/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(46613/200000)⟩, ⟨areaIndex (2,8,9),true,(201079/500000)⟩, ⟨areaIndex (2,7,8),true,(111453/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(440083/1000000)⟩, ⟨areaIndex (1,3,8),true,(337611/1000000)⟩, ⟨areaIndex (7,8,9),true,(35543/200000)⟩,
   ⟨areaIndex (1,8,9),true,(236963/500000)⟩, ⟨areaIndex (2,3,4),false,(562187/1000000)⟩, ⟨areaIndex (0,2,5),true,(5548/15625)⟩,
   ⟨areaIndex (1,2,3),false,(133001/200000)⟩, ⟨areaIndex (4,5,9),true,(10621/62500)⟩, ⟨areaIndex (4,5,9),false,(14653/50000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[9, 346, 353, 356, 34, 33, 91],⟨areaIndex (4,7,8),true,(132689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[23, 53, 55, 35, 25, 338, 49],⟨areaIndex (3,8,9),true,(132811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[318, 16, 351, 96, 318],⟨areaIndex (1,5,7),false,(10267/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[319, 17, 352, 97, 358, 81],⟨areaIndex (2,7,9),true,(1606/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[11, 96, 347, 350, 33, 370],⟨areaIndex (0,2,7),true,(132117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 97, 348, 351, 278, 344],⟨areaIndex (3,5,7),false,(295767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[13, 98, 349, 352, 19, 343],⟨areaIndex (4,7,9),false,(360803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[280, 57, 60, 10, 364, 282],⟨areaIndex (1,2,8),true,(94763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[21, 39, 4, 351, 379, 69, 38],⟨areaIndex (0,1,7),true,(154683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[22, 40, 5, 352, 17, 36, 35],⟨areaIndex (0,5,7),true,(77617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[23, 41, 6, 353, 285, 33, 29],⟨areaIndex (1,5,7),true,(202561/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[24, 42, 7, 354, 3, 45, 17],⟨areaIndex (1,7,8),true,(107263/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(107263/500000)⟩, ⟨areaIndex (1,5,7),true,(202561/500000)⟩, ⟨areaIndex (0,5,7),true,(77617/200000)⟩,
   ⟨areaIndex (0,1,7),true,(154683/1000000)⟩, ⟨areaIndex (1,2,8),true,(94763/500000)⟩, ⟨areaIndex (4,7,9),false,(360803/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(295767/500000)⟩, ⟨areaIndex (0,2,7),true,(132117/1000000)⟩, ⟨areaIndex (2,7,9),true,(1606/15625)⟩,
   ⟨areaIndex (1,5,7),false,(10267/20000)⟩, ⟨areaIndex (3,8,9),true,(132811/1000000)⟩, ⟨areaIndex (4,7,8),true,(132689/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[25, 43, 8, 355, 19, 357],⟨areaIndex (2,3,7),false,(58449/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[26, 44, 9, 356, 31, 91],⟨areaIndex (2,5,7),true,(19699/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[27, 45, 10, 357, 26, 25],⟨areaIndex (4,5,7),false,(85911/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[327, 29, 11, 1, 83, 354, 352],⟨areaIndex (3,4,7),true,(109107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[328, 344, 17, 69, 84, 355, 353],⟨areaIndex (3,4,8),true,(126291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[329, 345, 18, 70, 96, 65],⟨areaIndex (3,5,8),true,(55961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[12, 348, 18, 0, 47, 26, 13],⟨areaIndex (0,2,8),true,(53313/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[13, 349, 19, 1, 376, 294, 375],⟨areaIndex (1,2,8),true,(97763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[5, 350, 19, 72, 31, 13],⟨areaIndex (4,8,9),false,(261763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,1, false⟩,[91, 26, 349, 351, 391, 12, 51],⟨areaIndex (0,1,8),true,(1229/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,3, true⟩,[92, 27, 350, 352, 347, 58, 66],⟨areaIndex (0,3,8),false,(87643/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[93, 28, 351, 353, 13, 49],⟨areaIndex (0,5,8),true,(92893/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(92893/500000)⟩, ⟨areaIndex (0,3,8),false,(87643/200000)⟩, ⟨areaIndex (0,1,8),true,(1229/8000)⟩,
   ⟨areaIndex (4,8,9),false,(261763/1000000)⟩, ⟨areaIndex (1,2,8),true,(97763/500000)⟩, ⟨areaIndex (0,2,8),true,(53313/200000)⟩,
   ⟨areaIndex (3,5,8),true,(55961/500000)⟩, ⟨areaIndex (3,4,8),true,(126291/1000000)⟩, ⟨areaIndex (3,4,7),true,(109107/500000)⟩,
   ⟨areaIndex (4,5,7),false,(85911/200000)⟩, ⟨areaIndex (2,5,7),true,(19699/100000)⟩, ⟨areaIndex (2,3,7),false,(58449/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,0,9, true⟩,[94, 29, 352, 354, 347, 382],⟨areaIndex (0,8,9),false,(502997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,3, true⟩,[95, 30, 353, 355, 345, 378, 49],⟨areaIndex (1,3,8),false,(518911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[96, 31, 354, 356, 15, 45],⟨areaIndex (1,5,8),true,(243213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,7, true⟩,[97, 32, 355, 357, 24, 376],⟨areaIndex (1,7,8),false,(292687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,3, true⟩,[98, 33, 356, 358, 301, 15, 373],⟨areaIndex (2,3,8),false,(72157/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[99, 34, 357, 359, 41, 372, 46],⟨areaIndex (2,4,8),false,(254069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[100, 35, 358, 360, 16, 108],⟨areaIndex (2,5,8),true,(178141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,4,5, false⟩,[101, 36, 359, 361, 46, 41],⟨areaIndex (4,5,8),true,(95657/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[34, 362],⟨areaIndex (2,5,9),true,(711303/1000000)⟩⟩, .regular ⟨.polynomial 42,[24, 391, 382],⟨areaIndex (0,1,9),true,(340683/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[395, 10, 2],⟨areaIndex (0,4,5),true,(374443/1000000)⟩⟩, .regular ⟨.polynomial 72,[11, 72, 363],⟨areaIndex (0,5,9),true,(572283/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(572283/1000000)⟩, ⟨areaIndex (0,4,5),true,(374443/1000000)⟩, ⟨areaIndex (0,1,9),true,(340683/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(711303/1000000)⟩, ⟨areaIndex (4,5,8),true,(95657/1000000)⟩, ⟨areaIndex (2,5,8),true,(178141/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(254069/1000000)⟩, ⟨areaIndex (2,3,8),false,(72157/125000)⟩, ⟨areaIndex (1,7,8),false,(292687/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(243213/1000000)⟩, ⟨areaIndex (1,3,8),false,(518911/1000000)⟩, ⟨areaIndex (0,8,9),false,(502997/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 84,[40, 9, 18],⟨areaIndex (1,3,5),true,(346373/500000)⟩⟩, .regular ⟨.polynomial 73,[71, 10, 5],⟨areaIndex (1,4,5),true,(95731/200000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 387, 52],⟨areaIndex (1,5,9),true,(423957/500000)⟩⟩, .regular ⟨.polynomial 45,[355, 28, 388],⟨areaIndex (5,7,9),false,(22901/50000)⟩⟩,
   .regular ⟨.polynomial 85,[356, 13, 368],⟨areaIndex (1,8,9),false,(619929/1000000)⟩⟩, .regular ⟨.polynomial 97,[29, 390, 46],⟨areaIndex (1,8,9),true,(485241/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[388, 385, 26],⟨areaIndex (2,3,4),true,(202107/500000)⟩⟩, .regular ⟨.polynomial 98,[46, 12, 25],⟨areaIndex (2,3,5),true,(365073/500000)⟩⟩,
   .regular ⟨.polynomial 47,[77, 13, 12],⟨areaIndex (2,4,5),true,(13801/31250)⟩⟩, .regular ⟨.polynomial 74,[27, 45, 375],⟨areaIndex (3,5,7),true,(437987/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 45, 376],⟨areaIndex (4,5,7),true,(160673/500000)⟩⟩, .regular ⟨.polynomial 49,[377, 375, 52],⟨areaIndex (5,7,9),true,(72743/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(72743/200000)⟩, ⟨areaIndex (4,5,7),true,(160673/500000)⟩, ⟨areaIndex (3,5,7),true,(437987/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(13801/31250)⟩, ⟨areaIndex (2,3,5),true,(365073/500000)⟩, ⟨areaIndex (2,3,4),true,(202107/500000)⟩,
   ⟨areaIndex (1,8,9),true,(485241/1000000)⟩, ⟨areaIndex (1,8,9),false,(619929/1000000)⟩, ⟨areaIndex (5,7,9),false,(22901/50000)⟩,
   ⟨areaIndex (1,5,9),true,(423957/500000)⟩, ⟨areaIndex (1,4,5),true,(95731/200000)⟩, ⟨areaIndex (1,3,5),true,(346373/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 49,[8, 378, 376],⟨areaIndex (7,8,9),false,(13601/50000)⟩⟩, .regular ⟨.polynomial 75,[419, 70, 15, 11, 365],⟨areaIndex (0,1,4),true,(55701/250000)⟩⟩,
   .regular ⟨.polynomial 50,[407, 5, 325, 7, 323],⟨areaIndex (1,2,4),true,(65047/250000)⟩⟩, .regular ⟨.polynomial 5,[6, 47, 394, 18, 64],⟨areaIndex (2,5,7),true,(19841/100000)⟩⟩,
   .regular ⟨.polynomial 76,[418, 35, 413, 9, 22],⟨areaIndex (0,3,4),true,(331929/1000000)⟩⟩, .regular ⟨.polynomial 87,[2, 392, 15, 10, 65],⟨areaIndex (1,3,4),true,(5817/15625)⟩⟩,
   .regular ⟨.polynomial 53,[377, 66, 62, 64, 21],⟨areaIndex (0,4,5),false,(19453/31250)⟩⟩, .regular ⟨.polynomial 54,[45, 383, 19, 385, 15],⟨areaIndex (0,5,8),true,(39/200)⟩⟩,
   .regular ⟨.polynomial 6,[45, 384, 17, 386, 16],⟨areaIndex (1,5,8),true,(127213/500000)⟩⟩, .regular ⟨.polynomial 7,[5, 385, 24, 387, 17],⟨areaIndex (2,5,8),true,(36943/200000)⟩⟩,
   .regular ⟨.polynomial 88,[11, 386, 68, 388, 18],⟨areaIndex (4,5,8),true,(99753/1000000)⟩⟩, .regular ⟨.polynomial 99,[412, 7, 48, 405, 53],⟨areaIndex (1,2,7),true,(47443/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47443/500000)⟩, ⟨areaIndex (4,5,8),true,(99753/1000000)⟩, ⟨areaIndex (2,5,8),true,(36943/200000)⟩,
   ⟨areaIndex (1,5,8),true,(127213/500000)⟩, ⟨areaIndex (0,5,8),true,(39/200)⟩, ⟨areaIndex (0,4,5),false,(19453/31250)⟩,
   ⟨areaIndex (1,3,4),true,(5817/15625)⟩, ⟨areaIndex (0,3,4),true,(331929/1000000)⟩, ⟨areaIndex (2,5,7),true,(19841/100000)⟩,
   ⟨areaIndex (1,2,4),true,(65047/250000)⟩, ⟨areaIndex (0,1,4),true,(55701/250000)⟩, ⟨areaIndex (7,8,9),false,(13601/50000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 77,[413, 12, 409, 14, 57],⟨areaIndex (3,7,9),true,(72619/500000)⟩⟩, .regular ⟨.polynomial 100,[407, 13, 9, 0, 55],⟨areaIndex (2,7,9),true,(105897/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[43, 45, 423, 65, 39],⟨areaIndex (2,4,8),true,(85109/500000)⟩⟩, .regular ⟨.polynomial 102,[97, 61, 21, 46, 37],⟨areaIndex (4,8,9),true,(153873/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[64, 392, 62, 394, 15],⟨areaIndex (3,5,8),true,(3909/31250)⟩⟩, .regular ⟨.polynomial 9,[89, 75, 26, 402, 85],⟨areaIndex (3,5,9),true,(171549/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[0, 16, 27, 13, 90, 31, 386],⟨areaIndex (0,4,9),true,(221459/500000)⟩⟩, .regular ⟨.polynomial 79,[24, 10, 406, 47, 23, 101, 79],⟨areaIndex (1,3,8),true,(190773/500000)⟩⟩,
   .regular ⟨.polynomial 103,[80, 40, 16, 102, 411, 11, 21],⟨areaIndex (1,2,8),false,(372613/1000000)⟩⟩, .regular ⟨.polynomial 104,[408, 27, 3, 103, 406, 12, 43],⟨areaIndex (4,5,9),true,(22347/125000)⟩⟩,
   .regular ⟨.polynomial 105,[25, 36, 35, 425, 78, 91, 386],⟨areaIndex (0,2,4),true,(196643/500000)⟩⟩, .regular ⟨.polynomial 59,[79, 420, 19, 37, 61, 426, 387],⟨areaIndex (0,2,7),true,(142979/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(142979/1000000)⟩, ⟨areaIndex (0,2,4),true,(196643/500000)⟩, ⟨areaIndex (4,5,9),true,(22347/125000)⟩,
   ⟨areaIndex (1,2,8),false,(372613/1000000)⟩, ⟨areaIndex (1,3,8),true,(190773/500000)⟩, ⟨areaIndex (0,4,9),true,(221459/500000)⟩,
   ⟨areaIndex (3,5,9),true,(171549/1000000)⟩, ⟨areaIndex (3,5,8),true,(3909/31250)⟩, ⟨areaIndex (4,8,9),true,(153873/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(85109/500000)⟩, ⟨areaIndex (2,7,9),true,(105897/1000000)⟩, ⟨areaIndex (3,7,9),true,(72619/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 80,[442, 417, 36, 429, 38, 28, 388],⟨areaIndex (0,2,3),true,(87239/200000)⟩⟩, .regular ⟨.polynomial 14,[422, 2, 431, 22, 39, 416, 86],⟨areaIndex (0,1,7),true,(82229/500000)⟩⟩,
   .regular ⟨.polynomial 15,[26, 23, 423, 29, 35, 417, 71],⟨areaIndex (2,4,9),true,(104491/250000)⟩⟩, .regular ⟨.polynomial 81,[405, 0, 403, 418, 27, 12, 87],⟨areaIndex (7,8,9),true,(46789/250000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 18, 59, 84, 437, 32, 88],⟨areaIndex (0,3,8),true,(37211/125000)⟩⟩, .regular ⟨.polynomial 82,[438, 44, 13, 85, 10, 19, 89],⟨areaIndex (0,8,9),true,(43313/125000)⟩⟩,
   .regular ⟨.polynomial 17,[448, 17, 42, 431, 44, 32, 394],⟨areaIndex (0,3,7),true,(225849/1000000)⟩⟩, .regular ⟨.polynomial 18,[436, 32, 42, 422, 354, 63, 352],⟨areaIndex (1,4,7),true,(237003/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[450, 16, 41, 441, 46, 21, 403],⟨areaIndex (1,4,8),true,(73883/500000)⟩⟩, .regular ⟨.polynomial 62,[8, 22, 37, 442, 89, 64, 406],⟨areaIndex (2,4,8),true,(181593/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 1, 43, 65, 106, 23, 402],⟨areaIndex (4,8,9),true,(165747/1000000)⟩⟩, .regular ⟨.polynomial 93,[15, 441, 6, 432, 61, 22, 34],⟨areaIndex (0,1,3),true,(62849/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(62849/200000)⟩, ⟨areaIndex (4,8,9),true,(165747/1000000)⟩, ⟨areaIndex (2,4,8),true,(181593/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(73883/500000)⟩, ⟨areaIndex (1,4,7),true,(237003/1000000)⟩, ⟨areaIndex (0,3,7),true,(225849/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(43313/125000)⟩, ⟨areaIndex (0,3,8),true,(37211/125000)⟩, ⟨areaIndex (7,8,9),true,(46789/250000)⟩,
   ⟨areaIndex (2,4,9),true,(104491/250000)⟩, ⟨areaIndex (0,1,7),true,(82229/500000)⟩, ⟨areaIndex (0,2,3),true,(87239/200000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 23,[41, 36, 423, 22, 39, 23, 357],⟨areaIndex (4,7,9),true,(24367/100000)⟩⟩, .regular ⟨.polynomial 24,[11, 443, 434],⟨areaIndex (0,1,9),true,(175229/500000)⟩⟩,
   .regular ⟨.polynomial 63,[14, 7, 432],⟨areaIndex (0,2,3),true,(115457/250000)⟩⟩, .regular ⟨.polynomial 25,[15, 445, 25],⟨areaIndex (0,2,9),true,(85469/250000)⟩⟩,
   .regular ⟨.polynomial 64,[449, 32, 29],⟨areaIndex (0,4,5),true,(387753/1000000)⟩⟩, .regular ⟨.polynomial 106,[450, 64, 68],⟨areaIndex (0,4,9),false,(8397/12500)⟩⟩,
   .regular ⟨.polynomial 26,[34, 12, 418],⟨areaIndex (0,5,9),true,(79313/125000)⟩⟩, .regular ⟨.polynomial 107,[31, 444, 437],⟨areaIndex (1,2,3),true,(140443/500000)⟩⟩,
   .regular ⟨.polynomial 108,[23, 24, 63],⟨areaIndex (1,2,3),false,(568323/1000000)⟩⟩, .regular ⟨.polynomial 94,[25, 36, 28],⟨areaIndex (1,3,5),true,(38053/50000)⟩⟩,
   .regular ⟨.polynomial 27,[447, 443, 33],⟨areaIndex (1,3,9),true,(165619/500000)⟩⟩, .regular ⟨.polynomial 109,[15, 92, 80],⟨areaIndex (1,4,5),false,(352951/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(352951/500000)⟩, ⟨areaIndex (1,3,9),true,(165619/500000)⟩, ⟨areaIndex (1,3,5),true,(38053/50000)⟩,
   ⟨areaIndex (1,2,3),false,(568323/1000000)⟩, ⟨areaIndex (1,2,3),true,(140443/500000)⟩, ⟨areaIndex (0,5,9),true,(79313/125000)⟩,
   ⟨areaIndex (0,4,9),false,(8397/12500)⟩, ⟨areaIndex (0,4,5),true,(387753/1000000)⟩, ⟨areaIndex (0,2,9),true,(85469/250000)⟩,
   ⟨areaIndex (0,2,3),true,(115457/250000)⟩, ⟨areaIndex (0,1,9),true,(175229/500000)⟩, ⟨areaIndex (4,7,9),true,(24367/100000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 28,[15, 39, 37],⟨areaIndex (1,4,5),true,(100389/200000)⟩⟩, .regular ⟨.polynomial 95,[16, 56, 76],⟨areaIndex (1,4,9),false,(366963/500000)⟩⟩,
   .regular ⟨.polynomial 67,[87, 447, 50],⟨areaIndex (1,5,9),true,(861837/1000000)⟩⟩, .regular ⟨.polynomial 110,[102, 41, 34],⟨areaIndex (2,3,5),true,(374943/500000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 42, 41],⟨areaIndex (2,4,5),true,(466061/1000000)⟩⟩, .regular ⟨.polynomial 32,[444, 39, 16],⟨areaIndex (2,4,9),true,(442567/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[37, 102, 432],⟨areaIndex (3,5,7),true,(451153/1000000)⟩⟩, .regular ⟨.polynomial 96,[44, 102, 433],⟨areaIndex (4,5,7),true,(162721/500000)⟩⟩,
   .regular ⟨.polynomial 83,[434, 432, 28],⟨areaIndex (5,7,9),true,(93289/250000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (2,4,9),false,(533939/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4],⟨areaIndex (2,4,5),false,(557433/1000000)⟩⟩, .regular ⟨.polynomial 35,[37],⟨areaIndex (2,5,9),false,(102653/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(102653/125000)⟩, ⟨areaIndex (2,4,5),false,(557433/1000000)⟩, ⟨areaIndex (2,4,9),false,(533939/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(93289/250000)⟩, ⟨areaIndex (4,5,7),true,(162721/500000)⟩, ⟨areaIndex (3,5,7),true,(451153/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(442567/1000000)⟩, ⟨areaIndex (2,4,5),true,(466061/1000000)⟩, ⟨areaIndex (2,3,5),true,(374943/500000)⟩,
   ⟨areaIndex (1,5,9),true,(861837/1000000)⟩, ⟨areaIndex (1,4,9),false,(366963/500000)⟩, ⟨areaIndex (1,4,5),true,(100389/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.support 69 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [4, 68] ⟨areaIndex (4,5,9),true,(89867/500000)⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (1,2,5),true,(140443/500000)⟩⟩,
   .regular ⟨.polynomial 37,[21],⟨areaIndex (0,2,5),true,(387753/1000000)⟩⟩, .regular ⟨.polynomial 70,[10],⟨areaIndex (2,3,4),false,(533939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[437, 47, 56, 35, 26, 17, 13],⟨areaIndex (1,8,9),true,(103519/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[438, 48, 57, 36, 471, 52, 8],⟨areaIndex (7,8,9),true,(201759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[59, 55, 58, 475, 30, 60, 20],⟨areaIndex (1,3,8),true,(19959/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[60, 56, 59, 476, 28, 72, 15],⟨areaIndex (2,3,8),true,(465089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[61, 57, 60, 477, 44, 459, 64],⟨areaIndex (2,7,8),true,(116757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[62, 58, 61, 478, 29, 15, 84],⟨areaIndex (2,8,9),true,(428609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[63, 59, 62, 479, 39, 102, 15],⟨areaIndex (3,7,8),true,(127119/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[26, 465, 472, 59, 38, 37, 102],⟨areaIndex (4,7,8),true,(69427/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(69427/500000)⟩, ⟨areaIndex (3,7,8),true,(127119/500000)⟩, ⟨areaIndex (2,8,9),true,(428609/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(116757/1000000)⟩, ⟨areaIndex (2,3,8),true,(465089/1000000)⟩, ⟨areaIndex (1,3,8),true,(19959/50000)⟩,
   ⟨areaIndex (7,8,9),true,(201759/1000000)⟩, ⟨areaIndex (1,8,9),true,(103519/200000)⟩, ⟨areaIndex (2,3,4),false,(533939/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(387753/1000000)⟩, ⟨areaIndex (1,2,5),true,(140443/500000)⟩, ⟨areaIndex (4,5,9),true,(89867/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[24, 61, 63, 39, 25, 457, 54],⟨areaIndex (3,8,9),true,(35777/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[437, 16, 470, 110, 437],⟨areaIndex (1,5,7),false,(244993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[438, 17, 471, 111, 27, 56],⟨areaIndex (3,7,9),true,(145959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[11, 107, 466, 469, 36, 52],⟨areaIndex (0,2,7),true,(148941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 108, 467, 470, 397, 463],⟨areaIndex (3,5,7),false,(114969/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[13, 109, 468, 471, 19, 462],⟨areaIndex (4,7,9),false,(331741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[399, 61, 68, 10, 34, 16],⟨areaIndex (1,2,8),true,(40247/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[21, 42, 65, 470, 16, 38, 36],⟨areaIndex (0,5,7),true,(430731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[22, 43, 66, 471, 18, 31, 29],⟨areaIndex (1,5,7),true,(425917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[23, 44, 67, 472, 2, 48, 16],⟨areaIndex (1,7,8),true,(236583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[24, 45, 68, 473, 29, 97],⟨areaIndex (2,5,7),true,(216327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[23, 26, 69, 0, 88, 470, 468],⟨areaIndex (3,4,7),true,(58603/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(58603/250000)⟩, ⟨areaIndex (2,5,7),true,(216327/1000000)⟩, ⟨areaIndex (1,7,8),true,(236583/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(425917/1000000)⟩, ⟨areaIndex (0,5,7),true,(430731/1000000)⟩, ⟨areaIndex (1,2,8),true,(40247/200000)⟩,
   ⟨areaIndex (4,7,9),false,(331741/1000000)⟩, ⟨areaIndex (3,5,7),false,(114969/200000)⟩, ⟨areaIndex (0,2,7),true,(148941/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(145959/1000000)⟩, ⟨areaIndex (1,5,7),false,(244993/500000)⟩, ⟨areaIndex (3,8,9),true,(35777/250000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[24, 460, 14, 74, 89, 471, 469],⟨areaIndex (3,4,8),true,(128243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[8, 463, 14, 68, 46, 22, 9],⟨areaIndex (0,2,8),true,(15259/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[9, 464, 15, 69, 42, 24, 74],⟨areaIndex (1,2,8),true,(5181/25000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,1, false⟩,[95, 21, 463, 465, 505, 61, 49],⟨areaIndex (0,1,8),true,(31957/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,9, true⟩,[96, 22, 464, 466, 459, 494],⟨areaIndex (0,8,9),false,(1538/3125)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,3, true⟩,[97, 23, 465, 467, 457, 490, 42],⟨areaIndex (1,3,8),false,(100359/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[98, 24, 466, 468, 9, 39],⟨areaIndex (1,5,8),true,(10459/40000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,7, true⟩,[99, 25, 467, 469, 17, 488],⟨areaIndex (1,7,8),false,(136061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[100, 26, 468, 470, 33, 483, 38],⟨areaIndex (2,4,8),false,(222317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[101, 27, 469, 471, 10, 108],⟨areaIndex (2,5,8),true,(188353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,5, false⟩,[102, 28, 470, 472, 39, 76],⟨areaIndex (3,5,8),true,(63219/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,7, false⟩,[103, 29, 471, 473, 18, 20],⟨areaIndex (3,7,8),false,(311767/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(311767/1000000)⟩, ⟨areaIndex (3,5,8),true,(63219/500000)⟩, ⟨areaIndex (2,5,8),true,(188353/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(222317/1000000)⟩, ⟨areaIndex (1,7,8),false,(136061/500000)⟩, ⟨areaIndex (1,5,8),true,(10459/40000)⟩,
   ⟨areaIndex (1,3,8),false,(100359/200000)⟩, ⟨areaIndex (0,8,9),false,(1538/3125)⟩, ⟨areaIndex (0,1,8),true,(31957/200000)⟩,
   ⟨areaIndex (1,2,8),true,(5181/25000)⟩, ⟨areaIndex (0,2,8),true,(15259/50000)⟩, ⟨areaIndex (3,4,8),true,(128243/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,4,5, false⟩,[104, 30, 472, 474, 40, 35],⟨areaIndex (4,5,8),true,(51287/500000)⟩⟩, .regular ⟨.polynomial 41,[28, 475],⟨areaIndex (2,5,9),true,(716607/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[22, 67, 492],⟨areaIndex (0,2,3),true,(46779/100000)⟩⟩, .regular ⟨.polynomial 84,[32, 8, 4],⟨areaIndex (1,3,5),true,(787093/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[501, 497, 25],⟨areaIndex (1,3,9),true,(331959/1000000)⟩⟩, .regular ⟨.polynomial 45,[20, 498, 44],⟨areaIndex (1,5,9),true,(892073/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[466, 21, 499],⟨areaIndex (5,7,9),false,(17489/40000)⟩⟩, .regular ⟨.polynomial 97,[21, 500, 37],⟨areaIndex (1,8,9),true,(265671/500000)⟩⟩,
   .regular ⟨.polynomial 46,[498, 495, 20],⟨areaIndex (2,3,4),true,(105103/250000)⟩⟩, .regular ⟨.polynomial 98,[37, 11, 10],⟨areaIndex (2,3,5),true,(19497/25000)⟩⟩,
   .regular ⟨.polynomial 47,[72, 12, 9],⟨areaIndex (2,4,5),true,(11813/25000)⟩⟩, .regular ⟨.polynomial 74,[12, 36, 485],⟨areaIndex (3,5,7),true,(118419/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(118419/250000)⟩, ⟨areaIndex (2,4,5),true,(11813/25000)⟩, ⟨areaIndex (2,3,5),true,(19497/25000)⟩,
   ⟨areaIndex (2,3,4),true,(105103/250000)⟩, ⟨areaIndex (1,8,9),true,(265671/500000)⟩, ⟨areaIndex (5,7,9),false,(17489/40000)⟩,
   ⟨areaIndex (1,5,9),true,(892073/1000000)⟩, ⟨areaIndex (1,3,9),true,(331959/1000000)⟩, ⟨areaIndex (1,3,5),true,(787093/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(46779/100000)⟩, ⟨areaIndex (2,5,9),true,(716607/1000000)⟩, ⟨areaIndex (4,5,8),true,(51287/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 49,[486, 484, 42],⟨areaIndex (5,7,9),true,(387759/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 487, 485],⟨areaIndex (7,8,9),false,(10049/40000)⟩⟩,
   .regular ⟨.polynomial 112,[528, 9, 72, 10, 474],⟨areaIndex (0,1,3),true,(20049/62500)⟩⟩, .regular ⟨.polynomial 113,[12, 4, 48, 6, 432],⟨areaIndex (0,2,4),true,(84687/200000)⟩⟩,
   .regular ⟨.polynomial 50,[68, 5, 50, 7, 433],⟨areaIndex (1,2,4),true,(276529/1000000)⟩⟩, .regular ⟨.polynomial 76,[1, 28, 522, 8, 20],⟨areaIndex (0,3,4),true,(105031/250000)⟩⟩,
   .regular ⟨.polynomial 114,[34, 511, 520, 33, 11],⟨areaIndex (0,1,7),true,(182213/1000000)⟩⟩, .regular ⟨.polynomial 115,[516, 46, 33, 509, 19],⟨areaIndex (1,2,7),true,(105401/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[517, 7, 513, 8, 42],⟨areaIndex (3,7,9),true,(163501/1000000)⟩⟩, .regular ⟨.polynomial 116,[29, 82, 526, 13, 28],⟨areaIndex (1,4,8),true,(30843/200000)⟩⟩,
   .regular ⟨.polynomial 101,[32, 33, 527, 50, 25],⟨areaIndex (0,3,8),true,(370599/1000000)⟩⟩, .regular ⟨.polynomial 117,[33, 47, 528, 50, 26],⟨areaIndex (0,7,8),true,(4789/20000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(4789/20000)⟩, ⟨areaIndex (0,3,8),true,(370599/1000000)⟩, ⟨areaIndex (1,4,8),true,(30843/200000)⟩,
   ⟨areaIndex (3,7,9),true,(163501/1000000)⟩, ⟨areaIndex (1,2,7),true,(105401/1000000)⟩, ⟨areaIndex (0,1,7),true,(182213/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(105031/250000)⟩, ⟨areaIndex (1,2,4),true,(276529/1000000)⟩, ⟨areaIndex (0,2,4),true,(84687/200000)⟩,
   ⟨areaIndex (0,1,3),true,(20049/62500)⟩, ⟨areaIndex (7,8,9),false,(10049/40000)⟩, ⟨areaIndex (5,7,9),true,(387759/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 118,[34, 85, 529, 50, 27],⟨areaIndex (0,8,9),true,(406821/1000000)⟩⟩, .regular ⟨.polynomial 119,[1, 497, 0, 499, 11],⟨areaIndex (0,5,8),true,(5981/25000)⟩⟩,
   .regular ⟨.polynomial 120,[35, 37, 4, 54, 29],⟨areaIndex (1,3,8),true,(110541/250000)⟩⟩, .regular ⟨.polynomial 102,[5, 50, 19, 38, 33],⟨areaIndex (4,8,9),true,(7191/40000)⟩⟩,
   .regular ⟨.polynomial 121,[42, 500, 20, 502, 14],⟨areaIndex (1,5,8),true,(11371/40000)⟩⟩, .regular ⟨.polynomial 122,[56, 501, 55, 503, 15],⟨areaIndex (2,5,8),true,(100943/500000)⟩⟩,
   .regular ⟨.polynomial 89,[55, 502, 53, 504, 16],⟨areaIndex (3,5,8),true,(147091/1000000)⟩⟩, .regular ⟨.polynomial 123,[55, 503, 3, 505, 17],⟨areaIndex (4,5,8),true,(1843/15625)⟩⟩,
   .regular ⟨.polynomial 124,[27, 4, 24, 513, 78],⟨areaIndex (3,8,9),true,(74321/500000)⟩⟩, .regular ⟨.polynomial 125,[514, 20, 12, 68, 51],⟨areaIndex (3,5,9),true,(197287/1000000)⟩⟩,
   .regular ⟨.polynomial 126,[0, 42, 28, 11, 29, 8, 498],⟨areaIndex (0,8,9),true,(17841/40000)⟩⟩, .regular ⟨.polynomial 127,[4, 550, 9, 87, 12, 69, 504],⟨areaIndex (1,2,8),true,(107483/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(107483/500000)⟩, ⟨areaIndex (0,8,9),true,(17841/40000)⟩, ⟨areaIndex (3,5,9),true,(197287/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(74321/500000)⟩, ⟨areaIndex (4,5,8),true,(1843/15625)⟩, ⟨areaIndex (3,5,8),true,(147091/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(100943/500000)⟩, ⟨areaIndex (1,5,8),true,(11371/40000)⟩, ⟨areaIndex (4,8,9),true,(7191/40000)⟩,
   ⟨areaIndex (1,3,8),true,(110541/250000)⟩, ⟨areaIndex (0,5,8),true,(5981/25000)⟩, ⟨areaIndex (0,8,9),true,(406821/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 128,[69, 9, 6, 21, 10, 88, 500],⟨areaIndex (0,2,8),true,(76623/250000)⟩⟩, .regular ⟨.polynomial 129,[65, 18, 14, 17, 0, 534, 41],⟨areaIndex (0,2,3),true,(279857/500000)⟩⟩,
   .regular ⟨.polynomial 130,[7, 19, 12, 535, 15, 53, 507],⟨areaIndex (1,7,8),true,(240441/1000000)⟩⟩, .regular ⟨.polynomial 92,[16, 532, 6, 20, 4, 536, 43],⟨areaIndex (0,3,9),true,(189309/500000)⟩⟩,
   .regular ⟨.polynomial 131,[94, 44, 545, 533, 12, 21, 5],⟨areaIndex (1,4,7),false,(31701/100000)⟩⟩, .regular ⟨.polynomial 132,[52, 534, 13, 538, 522, 2, 0],⟨areaIndex (3,8,9),true,(160899/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[33, 13, 525, 6, 32, 20, 48],⟨areaIndex (2,4,5),true,(64711/125000)⟩⟩, .regular ⟨.polynomial 15,[30, 26, 536, 0, 37, 530, 65],⟨areaIndex (2,4,9),true,(48641/100000)⟩⟩,
   .regular ⟨.polynomial 81,[30, 81, 518, 0, 516, 531, 31],⟨areaIndex (2,4,8),false,(22219/100000)⟩⟩, .regular ⟨.polynomial 60,[27, 15, 56, 78, 550, 35, 82],⟨areaIndex (0,3,8),true,(14859/40000)⟩⟩,
   .regular ⟨.polynomial 61,[0, 44, 4, 79, 6, 16, 53],⟨areaIndex (2,3,5),true,(10287/12500)⟩⟩, .regular ⟨.polynomial 62,[516, 2, 0, 552, 80, 58, 15],⟨areaIndex (0,2,3),false,(110093/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(110093/200000)⟩, ⟨areaIndex (2,3,5),true,(10287/12500)⟩, ⟨areaIndex (0,3,8),true,(14859/40000)⟩,
   ⟨areaIndex (2,4,8),false,(22219/100000)⟩, ⟨areaIndex (2,4,9),true,(48641/100000)⟩, ⟨areaIndex (2,4,5),true,(64711/125000)⟩,
   ⟨areaIndex (3,8,9),true,(160899/1000000)⟩, ⟨areaIndex (1,4,7),false,(31701/100000)⟩, ⟨areaIndex (0,3,9),true,(189309/500000)⟩,
   ⟨areaIndex (1,7,8),true,(240441/1000000)⟩, ⟨areaIndex (0,2,3),true,(279857/500000)⟩, ⟨areaIndex (0,2,8),true,(76623/250000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 10) (u := 0)
    (index := areaIndex (0,2,3)) (low := (279857/500000))
    (high := (110093/200000)) hb42
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppmpStage0
