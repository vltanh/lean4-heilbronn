module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(42309/62500)), ((105659/1000000),(299233/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(299233/1000000)), ((60893/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((82713/250000),(813887/1000000)), ((151479/1000000),(164007/250000)), ((269073/1000000),(811241/1000000)), ((398811/1000000),(55091/62500)), ((26031/40000),(1)), ((119813/1000000),(157/250))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(32786597/40000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,8,9),false,(154548131/250000000)⟩,
   ⟨areaIndex (2,5,9),false,(53851/62500)⟩, ⟨areaIndex (2,4,9),false,(198815537/250000000)⟩, ⟨areaIndex (2,3,9),false,(123588359/250000000)⟩,
   ⟨areaIndex (2,3,8),false,(20622912489/31250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(240173713/250000000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,5),false,(48513/62500)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880189/1000000)⟩, ⟨areaIndex (0,1,3),false,(93223043381/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(175771/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (32786597/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (154548131/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (53851/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (198815537/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123588359/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (20622912489/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (240173713/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (704013608767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (93223043381/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (175771/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(2,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,8,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 4 5 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 5 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 5 3 4 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 8 1 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 8 1 3 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 1 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 5 2 4 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 9 2 3 5 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 1 2 3 4

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 2 3 4 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 8 9 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,7,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,4,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,4,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,5,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,4,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 1 3 2 4 7 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 7 8 1 2 3 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 7 9 2 3 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,5,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 7 2 3 5 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (3,4,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (1,3,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,4,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,4,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 36],⟨areaIndex (4,7,8),false,(134861/500000)⟩⟩, .regular ⟨.polynomial 1,[13, 48, 32],⟨areaIndex (1,3,8),false,(708341/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 43, 33],⟨areaIndex (2,4,8),false,(124393/250000)⟩⟩, .regular ⟨.polynomial 3,[5, 39, 21],⟨areaIndex (2,7,9),false,(432193/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 56, 67, 59, 21],⟨areaIndex (1,2,4),true,(50281/500000)⟩⟩, .regular ⟨.polynomial 5,[69, 56, 67, 60, 22],⟨areaIndex (1,2,5),true,(98139/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 38, 56, 49, 18],⟨areaIndex (2,3,7),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 7,[62, 37, 59, 47, 15],⟨areaIndex (1,3,9),true,(20957/200000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 36, 49, 41, 15],⟨areaIndex (3,4,8),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 9,[52, 30, 47, 0, 10],⟨areaIndex (2,4,8),true,(130681/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 31, 44, 1, 7],⟨areaIndex (3,8,9),true,(1636/15625)⟩⟩, .regular ⟨.polynomial 11,[50, 60, 36, 66, 1, 62, 23],⟨areaIndex (2,5,8),true,(144039/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(144039/1000000)⟩, ⟨areaIndex (3,8,9),true,(1636/15625)⟩, ⟨areaIndex (2,4,8),true,(130681/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93731/1000000)⟩, ⟨areaIndex (1,3,9),true,(20957/200000)⟩, ⟨areaIndex (2,3,7),true,(101179/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(98139/1000000)⟩, ⟨areaIndex (1,2,4),true,(50281/500000)⟩, ⟨areaIndex (2,7,9),false,(432193/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(124393/250000)⟩, ⟨areaIndex (1,3,8),false,(708341/1000000)⟩, ⟨areaIndex (4,7,8),false,(134861/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[32, 67, 48, 63, 0, 62, 10],⟨areaIndex (2,5,7),true,(61119/500000)⟩⟩, .regular ⟨.polynomial 13,[4, 50, 34, 55, 2, 52, 14],⟨areaIndex (2,5,8),true,(73311/500000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 50, 46, 68, 64, 4, 20],⟨areaIndex (1,4,7),true,(19561/125000)⟩⟩, .regular ⟨.polynomial 15,[66, 51, 44, 69, 65, 1, 21],⟨areaIndex (1,5,7),true,(7889/50000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 67, 60, 49, 62, 44, 16],⟨areaIndex (1,4,8),true,(150283/1000000)⟩⟩, .regular ⟨.polynomial 17,[38, 59, 51, 50, 55, 45, 17],⟨areaIndex (2,4,8),true,(142053/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 39, 46, 56, 59, 42, 19],⟨areaIndex (2,5,8),true,(6711/40000)⟩⟩, .regular ⟨.polynomial 19,[74, 42, 71, 55, 14, 46, 27],⟨areaIndex (1,7,8),true,(95647/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 56, 59, 47, 62, 43, 28],⟨areaIndex (5,7,8),true,(95469/1000000)⟩⟩, .regular ⟨.polynomial 21,[54, 55, 60, 10, 63, 42, 29],⟨areaIndex (5,8,9),true,(116783/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[34, 5, 13],⟨areaIndex (1,3,8),false,(650327/1000000)⟩⟩, .regular ⟨.polynomial 23,[73, 3, 50],⟨areaIndex (1,3,8),true,(281647/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(281647/1000000)⟩, ⟨areaIndex (1,3,8),false,(650327/1000000)⟩, ⟨areaIndex (5,8,9),true,(116783/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(95469/1000000)⟩, ⟨areaIndex (1,7,8),true,(95647/1000000)⟩, ⟨areaIndex (2,5,8),true,(6711/40000)⟩,
   ⟨areaIndex (2,4,8),true,(142053/1000000)⟩, ⟨areaIndex (1,4,8),true,(150283/1000000)⟩, ⟨areaIndex (1,5,7),true,(7889/50000)⟩,
   ⟨areaIndex (1,4,7),true,(19561/125000)⟩, ⟨areaIndex (2,5,8),true,(73311/500000)⟩, ⟨areaIndex (2,5,7),true,(61119/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[8, 69, 43],⟨areaIndex (1,5,9),true,(17189/50000)⟩⟩, .regular ⟨.polynomial 25,[5, 70, 43],⟨areaIndex (1,8,9),true,(281647/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[34, 8, 17],⟨areaIndex (2,3,8),false,(158447/250000)⟩⟩, .regular ⟨.polynomial 27,[20, 63, 54],⟨areaIndex (2,3,8),true,(287179/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 63, 47],⟨areaIndex (2,5,9),true,(154119/500000)⟩⟩, .regular ⟨.polynomial 29,[20, 56, 52],⟨areaIndex (3,4,7),true,(279731/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[58, 57, 9],⟨areaIndex (3,5,7),true,(281469/1000000)⟩⟩, .regular ⟨.polynomial 31,[59, 20, 9],⟨areaIndex (3,5,9),true,(314487/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[45, 3, 18, 83, 88, 76],⟨areaIndex (2,3,7),true,(20251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[46, 25, 17, 10, 96, 94, 92],⟨areaIndex (0,5,8),true,(24851/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[12, 62, 15, 85, 88, 75, 69],⟨areaIndex (2,7,9),true,(59799/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(59799/500000)⟩, ⟨areaIndex (0,5,8),true,(24851/200000)⟩, ⟨areaIndex (2,3,7),true,(20251/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(314487/1000000)⟩, ⟨areaIndex (3,5,7),true,(281469/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(279731/1000000)⟩, ⟨areaIndex (2,5,9),true,(154119/500000)⟩, ⟨areaIndex (2,3,8),true,(287179/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(158447/250000)⟩, ⟨areaIndex (1,8,9),true,(281647/1000000)⟩, ⟨areaIndex (1,5,9),true,(17189/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[45, 55, 81, 20, 19, 61, 57],⟨areaIndex (4,7,8),true,(19709/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[45, 28, 19, 9, 31, 88, 85],⟨areaIndex (1,5,8),true,(98981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[5, 66, 19, 10, 46, 77],⟨areaIndex (2,4,8),false,(471627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[6, 67, 20, 11, 82, 72],⟨areaIndex (3,4,8),true,(50303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[7, 68, 21, 12, 80, 8],⟨areaIndex (3,8,9),true,(10911/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[14, 68, 77, 7, 36, 93, 24],⟨areaIndex (1,4,7),true,(196577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[15, 69, 78, 8, 36, 93, 4],⟨areaIndex (1,5,7),true,(201521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[16, 70, 79, 9, 86, 25],⟨areaIndex (2,4,7),true,(124529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[46, 62, 8, 80, 105, 9, 101],⟨areaIndex (0,5,7),true,(31757/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[47, 63, 9, 81, 84, 70, 69],⟨areaIndex (4,5,7),true,(11863/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[47, 67, 5, 6, 106, 104, 103],⟨areaIndex (0,5,8),true,(18111/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[48, 68, 6, 7, 59, 39],⟨areaIndex (1,3,8),false,(78707/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(78707/125000)⟩, ⟨areaIndex (0,5,8),true,(18111/125000)⟩, ⟨areaIndex (4,5,7),true,(11863/125000)⟩,
   ⟨areaIndex (0,5,7),true,(31757/250000)⟩, ⟨areaIndex (2,4,7),true,(124529/1000000)⟩, ⟨areaIndex (1,5,7),true,(201521/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(196577/1000000)⟩, ⟨areaIndex (3,8,9),true,(10911/100000)⟩, ⟨areaIndex (3,4,8),true,(50303/500000)⟩,
   ⟨areaIndex (2,4,8),false,(471627/1000000)⟩, ⟨areaIndex (1,5,8),true,(98981/500000)⟩, ⟨areaIndex (4,7,8),true,(19709/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[49, 69, 7, 8, 99, 96, 23],⟨areaIndex (1,5,8),true,(219019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[50, 70, 8, 9, 91, 88, 20],⟨areaIndex (2,5,8),true,(213867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[51, 71, 9, 10, 19, 4, 69],⟨areaIndex (5,7,8),true,(23711/200000)⟩⟩, .regular ⟨.polynomial 33,[31, 14],⟨areaIndex (1,3,4),true,(350521/500000)⟩⟩,
   .regular ⟨.polynomial 34,[32, 1],⟨areaIndex (1,3,5),true,(180263/250000)⟩⟩, .regular ⟨.polynomial 0,[89, 16],⟨areaIndex (2,3,4),true,(139679/200000)⟩⟩,
   .regular ⟨.polynomial 35,[90, 3],⟨areaIndex (2,3,5),true,(143681/200000)⟩⟩, .regular ⟨.polynomial 36,[114, 8, 83],⟨areaIndex (0,3,5),true,(41361/125000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 112, 75],⟨areaIndex (0,5,9),true,(78257/250000)⟩⟩, .regular ⟨.polynomial 38,[15, 102, 79],⟨areaIndex (1,4,9),true,(382577/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 103, 77],⟨areaIndex (1,5,9),true,(387521/1000000)⟩⟩, .regular ⟨.polynomial 40,[26, 9, 87],⟨areaIndex (2,3,8),false,(600133/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(600133/1000000)⟩, ⟨areaIndex (1,5,9),true,(387521/1000000)⟩, ⟨areaIndex (1,4,9),true,(382577/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(78257/250000)⟩, ⟨areaIndex (0,3,5),true,(41361/125000)⟩, ⟨areaIndex (2,3,5),true,(143681/200000)⟩,
   ⟨areaIndex (2,3,4),true,(139679/200000)⟩, ⟨areaIndex (1,3,5),true,(180263/250000)⟩, ⟨areaIndex (1,3,4),true,(350521/500000)⟩,
   ⟨areaIndex (5,7,8),true,(23711/200000)⟩, ⟨areaIndex (2,5,8),true,(213867/1000000)⟩, ⟨areaIndex (1,5,8),true,(219019/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[26, 96, 87],⟨areaIndex (2,3,8),true,(57451/200000)⟩⟩, .regular ⟨.polynomial 42,[17, 25, 83],⟨areaIndex (2,4,9),true,(337127/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[98, 26, 80],⟨areaIndex (2,8,9),true,(152799/500000)⟩⟩, .regular ⟨.polynomial 43,[23, 90, 26],⟨areaIndex (3,4,7),true,(292151/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[92, 91, 13],⟨areaIndex (3,5,7),true,(60911/200000)⟩⟩, .regular ⟨.polynomial 4,[129, 13, 128, 120, 82],⟨areaIndex (1,2,4),true,(25149/250000)⟩⟩,
   .regular ⟨.polynomial 5,[130, 13, 128, 121, 83],⟨areaIndex (1,2,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 45,[1, 107, 120, 13, 71],⟨areaIndex (1,2,3),true,(23359/250000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 4, 118, 14, 80],⟨areaIndex (2,3,7),true,(51573/500000)⟩⟩, .regular ⟨.polynomial 8,[15, 97, 8, 102, 36],⟨areaIndex (3,4,8),true,(12633/125000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 91, 8, 0, 71],⟨areaIndex (2,4,8),true,(142683/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 92, 8, 1, 32],⟨areaIndex (3,8,9),true,(122129/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(122129/1000000)⟩, ⟨areaIndex (2,4,8),true,(142683/1000000)⟩, ⟨areaIndex (3,4,8),true,(12633/125000)⟩,
   ⟨areaIndex (2,3,7),true,(51573/500000)⟩, ⟨areaIndex (1,2,3),true,(23359/250000)⟩, ⟨areaIndex (1,2,5),true,(101513/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(25149/250000)⟩, ⟨areaIndex (3,5,7),true,(60911/200000)⟩, ⟨areaIndex (3,4,7),true,(292151/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(152799/500000)⟩, ⟨areaIndex (2,4,9),true,(337127/1000000)⟩, ⟨areaIndex (2,3,8),true,(57451/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[35, 4, 108, 20, 1, 122, 24],⟨areaIndex (2,4,7),true,(139241/1000000)⟩⟩, .regular ⟨.polynomial 12,[22, 5, 109, 20, 23, 123, 25],⟨areaIndex (2,5,7),true,(155679/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[95, 21, 48, 107, 16, 102, 74],⟨areaIndex (1,4,8),true,(78587/500000)⟩⟩, .regular ⟨.polynomial 17,[96, 20, 12, 108, 13, 103, 75],⟨areaIndex (2,4,8),true,(30887/200000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 25, 23, 112, 9, 103, 43],⟨areaIndex (1,7,8),true,(19311/200000)⟩⟩, .regular ⟨.polynomial 48,[23, 96, 110, 41, 116, 103, 44],⟨areaIndex (4,7,9),true,(94707/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[111, 15, 117, 6, 23, 99, 86],⟨areaIndex (5,8,9),true,(24871/200000)⟩⟩, .regular ⟨.polynomial 25,[2, 124, 97],⟨areaIndex (1,8,9),true,(56511/200000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 116, 107],⟨areaIndex (2,3,8),true,(144573/500000)⟩⟩, .regular ⟨.polynomial 28,[7, 45, 100],⟨areaIndex (2,5,9),true,(368277/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 109, 45],⟨areaIndex (3,4,7),true,(292609/1000000)⟩⟩, .regular ⟨.polynomial 31,[111, 11, 4],⟨areaIndex (3,5,9),true,(84871/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(84871/250000)⟩, ⟨areaIndex (3,4,7),true,(292609/1000000)⟩, ⟨areaIndex (2,5,9),true,(368277/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(144573/500000)⟩, ⟨areaIndex (1,8,9),true,(56511/200000)⟩, ⟨areaIndex (5,8,9),true,(24871/200000)⟩,
   ⟨areaIndex (4,7,9),true,(94707/1000000)⟩, ⟨areaIndex (1,7,8),true,(19311/200000)⟩, ⟨areaIndex (2,4,8),true,(30887/200000)⟩,
   ⟨areaIndex (1,4,8),true,(78587/500000)⟩, ⟨areaIndex (2,5,7),true,(155679/1000000)⟩, ⟨areaIndex (2,4,7),true,(139241/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[100, 103, 140, 39, 148, 17, 137],⟨areaIndex (1,2,7),true,(93899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[97, 2, 43, 135, 147, 29, 143],⟨areaIndex (0,5,7),true,(18161/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[98, 3, 44, 136, 18, 32],⟨areaIndex (2,3,7),true,(51597/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[39, 114, 10, 137, 140, 127, 24],⟨areaIndex (2,7,9),true,(311/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[96, 18, 12, 7, 20, 100],⟨areaIndex (1,3,8),false,(124141/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[56, 117, 39, 8, 97, 128],⟨areaIndex (2,4,8),false,(58689/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[57, 118, 40, 9, 36, 123],⟨areaIndex (3,4,8),true,(50629/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[31, 118, 127, 4, 25, 39, 16],⟨areaIndex (1,4,7),true,(203373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[32, 119, 128, 5, 25, 39, 43],⟨areaIndex (1,5,7),true,(8709/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[33, 120, 129, 6, 132, 126, 118],⟨areaIndex (4,5,7),true,(94961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[97, 113, 6, 20, 18, 119, 115],⟨areaIndex (4,7,8),true,(99631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[96, 116, 23, 4, 39, 153, 38],⟨areaIndex (0,5,8),true,(156981/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(156981/1000000)⟩, ⟨areaIndex (4,7,8),true,(99631/1000000)⟩, ⟨areaIndex (4,5,7),true,(94961/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(8709/40000)⟩, ⟨areaIndex (1,4,7),true,(203373/1000000)⟩, ⟨areaIndex (3,4,8),true,(50629/500000)⟩,
   ⟨areaIndex (2,4,8),false,(58689/125000)⟩, ⟨areaIndex (1,3,8),false,(124141/200000)⟩, ⟨areaIndex (2,7,9),true,(311/2500)⟩,
   ⟨areaIndex (2,3,7),true,(51597/500000)⟩, ⟨areaIndex (0,5,7),true,(18161/125000)⟩, ⟨areaIndex (1,2,7),true,(93899/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[97, 117, 24, 5, 43, 144, 37],⟨areaIndex (1,5,8),true,(917/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[98, 118, 25, 6, 42, 136, 15],⟨areaIndex (2,5,8),true,(226087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[99, 119, 26, 7, 33, 4, 117],⟨areaIndex (5,7,8),true,(60847/500000)⟩⟩, .regular ⟨.polynomial 33,[22, 4],⟨areaIndex (1,3,4),true,(175759/250000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 1],⟨areaIndex (1,3,5),true,(725099/1000000)⟩⟩, .regular ⟨.polynomial 0,[137, 6],⟨areaIndex (2,3,4),true,(699481/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[138, 3],⟨areaIndex (2,3,5),true,(90193/125000)⟩⟩, .regular ⟨.polynomial 36,[162, 7, 131],⟨areaIndex (0,3,5),true,(342981/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 160, 123],⟨areaIndex (0,5,9),true,(41411/125000)⟩⟩, .regular ⟨.polynomial 38,[13, 150, 27],⟨areaIndex (1,4,9),true,(9777/25000)⟩⟩,
   .regular ⟨.polynomial 40,[73, 8, 134],⟨areaIndex (2,3,8),false,(587913/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 143, 134],⟨areaIndex (2,3,8),true,(144597/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(144597/500000)⟩, ⟨areaIndex (2,3,8),false,(587913/1000000)⟩, ⟨areaIndex (1,4,9),true,(9777/25000)⟩,
   ⟨areaIndex (0,5,9),true,(41411/125000)⟩, ⟨areaIndex (0,3,5),true,(342981/1000000)⟩, ⟨areaIndex (2,3,5),true,(90193/125000)⟩,
   ⟨areaIndex (2,3,4),true,(699481/1000000)⟩, ⟨areaIndex (1,3,5),true,(725099/1000000)⟩, ⟨areaIndex (1,3,4),true,(175759/250000)⟩,
   ⟨areaIndex (5,7,8),true,(60847/500000)⟩, ⟨areaIndex (2,5,8),true,(226087/1000000)⟩, ⟨areaIndex (1,5,8),true,(917/4000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[35, 20, 30],⟨areaIndex (2,4,9),true,(89587/250000)⟩⟩, .regular ⟨.polynomial 49,[35, 21, 128],⟨areaIndex (2,5,9),true,(373079/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[146, 22, 128],⟨areaIndex (2,8,9),true,(194/625)⟩⟩, .regular ⟨.polynomial 43,[20, 138, 16],⟨areaIndex (3,4,7),true,(293889/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[140, 139, 13],⟨areaIndex (3,5,7),true,(153847/500000)⟩⟩, .regular ⟨.polynomial 4,[177, 13, 176, 45, 130],⟨areaIndex (1,2,4),true,(50453/500000)⟩⟩,
   .regular ⟨.polynomial 5,[178, 13, 176, 46, 131],⟨areaIndex (1,2,5),true,(12759/125000)⟩⟩, .regular ⟨.polynomial 45,[1, 155, 168, 13, 119],⟨areaIndex (1,2,3),true,(93599/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 4, 166, 14, 128],⟨areaIndex (2,3,7),true,(51747/500000)⟩⟩, .regular ⟨.polynomial 8,[15, 145, 9, 150, 84],⟨areaIndex (3,4,8),true,(50687/500000)⟩⟩,
   .regular ⟨.polynomial 50,[180, 15, 14, 3, 129],⟨areaIndex (0,2,5),true,(33/320)⟩⟩, .regular ⟨.polynomial 10,[11, 140, 8, 1, 29],⟨areaIndex (3,8,9),true,(62151/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(62151/500000)⟩, ⟨areaIndex (0,2,5),true,(33/320)⟩, ⟨areaIndex (3,4,8),true,(50687/500000)⟩,
   ⟨areaIndex (2,3,7),true,(51747/500000)⟩, ⟨areaIndex (1,2,3),true,(93599/1000000)⟩, ⟨areaIndex (1,2,5),true,(12759/125000)⟩,
   ⟨areaIndex (1,2,4),true,(50453/500000)⟩, ⟨areaIndex (3,5,7),true,(153847/500000)⟩, ⟨areaIndex (3,4,7),true,(293889/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(194/625)⟩, ⟨areaIndex (2,5,9),true,(373079/1000000)⟩, ⟨areaIndex (2,4,9),true,(89587/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[25, 4, 156, 20, 44, 170, 31],⟨areaIndex (2,4,7),true,(71749/500000)⟩⟩, .regular ⟨.polynomial 12,[22, 5, 157, 20, 23, 171, 32],⟨areaIndex (2,5,7),true,(80433/500000)⟩⟩,
   .regular ⟨.polynomial 51,[38, 37, 12, 172, 162, 29, 89],⟨areaIndex (1,7,9),true,(23931/250000)⟩⟩, .regular ⟨.polynomial 16,[144, 22, 43, 156, 17, 151, 123],⟨areaIndex (1,4,8),true,(158701/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[145, 21, 13, 157, 15, 152, 124],⟨areaIndex (2,4,8),true,(157743/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 26, 24, 161, 10, 152, 92],⟨areaIndex (1,7,8),true,(97373/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 145, 159, 38, 165, 152, 93],⟨areaIndex (4,7,9),true,(95311/1000000)⟩⟩, .regular ⟨.polynomial 21,[160, 16, 166, 7, 24, 148, 135],⟨areaIndex (5,8,9),true,(125469/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[35, 5, 147],⟨areaIndex (1,5,9),true,(406449/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 6, 147],⟨areaIndex (1,8,9),true,(286097/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 166, 157],⟨areaIndex (2,3,8),true,(144747/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 43, 150],⟨areaIndex (2,5,9),true,(189133/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(189133/500000)⟩, ⟨areaIndex (2,3,8),true,(144747/500000)⟩, ⟨areaIndex (1,8,9),true,(286097/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(406449/1000000)⟩, ⟨areaIndex (5,8,9),true,(125469/1000000)⟩, ⟨areaIndex (4,7,9),true,(95311/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(97373/1000000)⟩, ⟨areaIndex (2,4,8),true,(157743/1000000)⟩, ⟨areaIndex (1,4,8),true,(158701/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(23931/250000)⟩, ⟨areaIndex (2,5,7),true,(80433/500000)⟩, ⟨areaIndex (2,4,7),true,(71749/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[14, 159, 37],⟨areaIndex (3,4,7),true,(58801/200000)⟩⟩, .regular ⟨.polynomial 31,[161, 13, 5],⟨areaIndex (3,5,9),true,(342771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[150, 153, 190, 48, 198, 19, 187],⟨areaIndex (1,2,7),true,(46979/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[147, 2, 43, 185, 19, 33],⟨areaIndex (2,3,7),true,(51753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[47, 163, 10, 186, 189, 176, 25],⟨areaIndex (2,7,9),true,(31393/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[145, 19, 12, 6, 21, 149],⟨areaIndex (1,3,8),false,(154233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[105, 166, 40, 7, 146, 177],⟨areaIndex (2,4,8),false,(234569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[106, 167, 41, 8, 37, 172],⟨areaIndex (3,4,8),true,(20281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[33, 167, 176, 4, 21, 36, 44],⟨areaIndex (0,5,7),true,(37637/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[34, 168, 177, 5, 27, 41, 17],⟨areaIndex (1,4,7),true,(20633/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[35, 169, 178, 6, 27, 41, 45],⟨areaIndex (1,5,7),true,(223017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[36, 170, 179, 7, 182, 176, 168],⟨areaIndex (4,5,7),true,(47501/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(47501/500000)⟩, ⟨areaIndex (1,5,7),true,(223017/1000000)⟩, ⟨areaIndex (1,4,7),true,(20633/100000)⟩,
   ⟨areaIndex (0,5,7),true,(37637/250000)⟩, ⟨areaIndex (3,4,8),true,(20281/200000)⟩, ⟨areaIndex (2,4,8),false,(234569/500000)⟩,
   ⟨areaIndex (1,3,8),false,(154233/250000)⟩, ⟨areaIndex (2,7,9),true,(31393/250000)⟩, ⟨areaIndex (2,3,7),true,(51753/500000)⟩,
   ⟨areaIndex (1,2,7),true,(46979/500000)⟩, ⟨areaIndex (3,5,9),true,(342771/1000000)⟩, ⟨areaIndex (3,4,7),true,(58801/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[147, 163, 7, 22, 19, 169, 165],⟨areaIndex (4,7,8),true,(24997/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[146, 166, 25, 5, 41, 203, 40],⟨areaIndex (0,5,8),true,(40329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[147, 167, 26, 6, 45, 194, 17],⟨areaIndex (1,5,8),true,(232617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[148, 168, 27, 7, 44, 186, 15],⟨areaIndex (2,5,8),true,(228023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[149, 169, 28, 8, 35, 4, 167],⟨areaIndex (5,7,8),true,(7633/62500)⟩⟩, .regular ⟨.polynomial 33,[23, 4],⟨areaIndex (1,3,4),true,(704211/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 1],⟨areaIndex (1,3,5),true,(726351/1000000)⟩⟩, .regular ⟨.polynomial 0,[187, 6],⟨areaIndex (2,3,4),true,(349919/500000)⟩⟩,
   .regular ⟨.polynomial 35,[188, 3],⟨areaIndex (2,3,5),true,(360989/500000)⟩⟩, .regular ⟨.polynomial 36,[212, 7, 181],⟨areaIndex (0,3,5),true,(86829/250000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 210, 173],⟨areaIndex (0,5,9),true,(84137/250000)⟩⟩, .regular ⟨.polynomial 38,[13, 32, 28],⟨areaIndex (1,4,9),true,(79473/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(79473/200000)⟩, ⟨areaIndex (0,5,9),true,(84137/250000)⟩, ⟨areaIndex (0,3,5),true,(86829/250000)⟩,
   ⟨areaIndex (2,3,5),true,(360989/500000)⟩, ⟨areaIndex (2,3,4),true,(349919/500000)⟩, ⟨areaIndex (1,3,5),true,(726351/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(704211/1000000)⟩, ⟨areaIndex (5,7,8),true,(7633/62500)⟩, ⟨areaIndex (2,5,8),true,(228023/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(232617/1000000)⟩, ⟨areaIndex (0,5,8),true,(40329/250000)⟩, ⟨areaIndex (4,7,8),true,(24997/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[123, 8, 184],⟨areaIndex (2,3,8),false,(585977/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 193, 184],⟨areaIndex (2,3,8),true,(144753/500000)⟩⟩,
   .regular ⟨.polynomial 42,[37, 21, 31],⟨areaIndex (2,4,9),true,(364381/1000000)⟩⟩, .regular ⟨.polynomial 49,[37, 22, 178],⟨areaIndex (2,5,9),true,(189719/500000)⟩⟩,
   .regular ⟨.polynomial 3,[196, 23, 178],⟨areaIndex (2,8,9),true,(77893/250000)⟩⟩, .regular ⟨.polynomial 43,[21, 188, 16],⟨areaIndex (3,4,7),true,(294393/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[190, 189, 13],⟨areaIndex (3,5,7),true,(9629/31250)⟩⟩, .regular ⟨.polynomial 4,[227, 13, 226, 47, 180],⟨areaIndex (1,2,4),true,(25269/250000)⟩⟩,
   .regular ⟨.polynomial 5,[228, 13, 226, 48, 181],⟨areaIndex (1,2,5),true,(12781/125000)⟩⟩, .regular ⟨.polynomial 45,[1, 205, 218, 13, 169],⟨areaIndex (1,2,3),true,(4683/50000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 4, 216, 14, 178],⟨areaIndex (2,3,7),true,(25901/250000)⟩⟩, .regular ⟨.polynomial 8,[15, 195, 9, 200, 134],⟨areaIndex (3,4,8),true,(101443/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101443/1000000)⟩, ⟨areaIndex (2,3,7),true,(25901/250000)⟩, ⟨areaIndex (1,2,3),true,(4683/50000)⟩,
   ⟨areaIndex (1,2,5),true,(12781/125000)⟩, ⟨areaIndex (1,2,4),true,(25269/250000)⟩, ⟨areaIndex (3,5,7),true,(9629/31250)⟩,
   ⟨areaIndex (3,4,7),true,(294393/1000000)⟩, ⟨areaIndex (2,8,9),true,(77893/250000)⟩, ⟨areaIndex (2,5,9),true,(189719/500000)⟩,
   ⟨areaIndex (2,4,9),true,(364381/1000000)⟩, ⟨areaIndex (2,3,8),true,(144753/500000)⟩, ⟨areaIndex (2,3,8),false,(585977/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 50,[230, 15, 14, 3, 179],⟨areaIndex (0,2,5),true,(4147/40000)⟩⟩, .regular ⟨.polynomial 10,[11, 190, 8, 1, 30],⟨areaIndex (3,8,9),true,(62381/500000)⟩⟩,
   .regular ⟨.polynomial 46,[25, 4, 206, 20, 45, 220, 32],⟨areaIndex (2,4,7),true,(29023/200000)⟩⟩, .regular ⟨.polynomial 12,[22, 5, 207, 20, 23, 221, 33],⟨areaIndex (2,5,7),true,(20301/125000)⟩⟩,
   .regular ⟨.polynomial 51,[38, 37, 12, 222, 212, 29, 139],⟨areaIndex (1,7,9),true,(97281/1000000)⟩⟩, .regular ⟨.polynomial 16,[194, 22, 43, 206, 17, 201, 173],⟨areaIndex (1,4,8),true,(79979/500000)⟩⟩,
   .regular ⟨.polynomial 17,[195, 21, 13, 207, 15, 202, 174],⟨areaIndex (2,4,8),true,(15861/100000)⟩⟩, .regular ⟨.polynomial 47,[9, 26, 24, 211, 10, 202, 142],⟨areaIndex (1,7,8),true,(24393/250000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 195, 209, 39, 215, 202, 143],⟨areaIndex (4,7,9),true,(95467/1000000)⟩⟩, .regular ⟨.polynomial 21,[210, 16, 216, 7, 24, 198, 185],⟨areaIndex (5,8,9),true,(1964/15625)⟩⟩,
   .regular ⟨.polynomial 24,[35, 5, 197],⟨areaIndex (1,5,9),true,(206649/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 6, 197],⟨areaIndex (1,8,9),true,(287853/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(287853/1000000)⟩, ⟨areaIndex (1,5,9),true,(206649/500000)⟩, ⟨areaIndex (5,8,9),true,(1964/15625)⟩,
   ⟨areaIndex (4,7,9),true,(95467/1000000)⟩, ⟨areaIndex (1,7,8),true,(24393/250000)⟩, ⟨areaIndex (2,4,8),true,(15861/100000)⟩,
   ⟨areaIndex (1,4,8),true,(79979/500000)⟩, ⟨areaIndex (1,7,9),true,(97281/1000000)⟩, ⟨areaIndex (2,5,7),true,(20301/125000)⟩,
   ⟨areaIndex (2,4,7),true,(29023/200000)⟩, ⟨areaIndex (3,8,9),true,(62381/500000)⟩, ⟨areaIndex (0,2,5),true,(4147/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[13, 216, 207],⟨areaIndex (2,3,8),true,(72401/250000)⟩⟩, .regular ⟨.polynomial 28,[9, 44, 200],⟨areaIndex (2,5,9),true,(19049/50000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 209, 37],⟨areaIndex (3,4,7),true,(294431/1000000)⟩⟩, .regular ⟨.polynomial 31,[211, 13, 5],⟨areaIndex (3,5,9),true,(171729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[200, 203, 240, 43, 248, 19, 237],⟨areaIndex (1,2,7),true,(93977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[197, 2, 43, 235, 19, 33],⟨areaIndex (2,3,7),true,(12951/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[48, 213, 10, 236, 239, 226, 25],⟨areaIndex (2,7,9),true,(31487/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[195, 19, 12, 6, 21, 199],⟨areaIndex (1,3,8),false,(123191/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[155, 216, 40, 7, 196, 227],⟨areaIndex (2,4,8),false,(23451/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[156, 217, 41, 8, 37, 222],⟨areaIndex (3,4,8),true,(101453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[33, 217, 226, 4, 21, 36, 44],⟨areaIndex (0,5,7),true,(76267/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[34, 218, 227, 5, 27, 41, 17],⟨areaIndex (1,4,7),true,(20721/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(20721/100000)⟩, ⟨areaIndex (0,5,7),true,(76267/500000)⟩, ⟨areaIndex (3,4,8),true,(101453/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(23451/50000)⟩, ⟨areaIndex (1,3,8),false,(123191/200000)⟩, ⟨areaIndex (2,7,9),true,(31487/250000)⟩,
   ⟨areaIndex (2,3,7),true,(12951/125000)⟩, ⟨areaIndex (1,2,7),true,(93977/1000000)⟩, ⟨areaIndex (3,5,9),true,(171729/500000)⟩,
   ⟨areaIndex (3,4,7),true,(294431/1000000)⟩, ⟨areaIndex (2,5,9),true,(19049/50000)⟩, ⟨areaIndex (2,3,8),true,(72401/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[35, 219, 228, 6, 27, 41, 45],⟨areaIndex (1,5,7),true,(224349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[36, 220, 229, 7, 232, 226, 218],⟨areaIndex (4,5,7),true,(95009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[197, 213, 7, 22, 19, 219, 215],⟨areaIndex (4,7,8),true,(100081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[196, 216, 25, 5, 41, 253, 40],⟨areaIndex (0,5,8),true,(162683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[197, 217, 26, 6, 45, 244, 17],⟨areaIndex (1,5,8),true,(233807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[198, 218, 27, 7, 44, 236, 15],⟨areaIndex (2,5,8),true,(228497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[199, 219, 28, 8, 35, 4, 217],⟨areaIndex (5,7,8),true,(122189/1000000)⟩⟩, .regular ⟨.polynomial 33,[23, 4],⟨areaIndex (1,3,4),true,(704503/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 1],⟨areaIndex (1,3,5),true,(726611/1000000)⟩⟩, .regular ⟨.polynomial 0,[237, 6],⟨areaIndex (2,3,4),true,(699931/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[238, 3],⟨areaIndex (2,3,5),true,(722039/1000000)⟩⟩, .regular ⟨.polynomial 36,[262, 7, 231],⟨areaIndex (0,3,5),true,(348683/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(348683/1000000)⟩, ⟨areaIndex (2,3,5),true,(722039/1000000)⟩, ⟨areaIndex (2,3,4),true,(699931/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(726611/1000000)⟩, ⟨areaIndex (1,3,4),true,(704503/1000000)⟩, ⟨areaIndex (5,7,8),true,(122189/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(228497/1000000)⟩, ⟨areaIndex (1,5,8),true,(233807/1000000)⟩, ⟨areaIndex (0,5,8),true,(162683/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(100081/1000000)⟩, ⟨areaIndex (4,5,7),true,(95009/1000000)⟩, ⟨areaIndex (1,5,7),true,(224349/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 38,[12, 31, 27],⟨areaIndex (1,4,9),true,(199979/500000)⟩⟩, .regular ⟨.polynomial 40,[172, 7, 233],⟨areaIndex (2,3,8),false,(585503/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 242, 233],⟨areaIndex (2,3,8),true,(36201/125000)⟩⟩, .regular ⟨.polynomial 42,[36, 20, 30],⟨areaIndex (2,4,9),true,(36653/100000)⟩⟩,
   .regular ⟨.polynomial 49,[36, 21, 227],⟨areaIndex (2,5,9),true,(95339/250000)⟩⟩, .regular ⟨.polynomial 3,[245, 22, 227],⟨areaIndex (2,8,9),true,(77987/250000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 237, 15],⟨areaIndex (3,4,7),true,(147267/500000)⟩⟩, .regular ⟨.polynomial 44,[239, 238, 12],⟨areaIndex (3,5,7),true,(308189/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[276, 12, 275, 46, 229],⟨areaIndex (1,2,4),true,(101121/1000000)⟩⟩, .regular ⟨.polynomial 5,[277, 12, 275, 47, 230],⟨areaIndex (1,2,5),true,(6393/62500)⟩⟩,
   .regular ⟨.polynomial 45,[1, 254, 267, 12, 218],⟨areaIndex (1,2,3),true,(93677/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 4, 265, 13, 227],⟨areaIndex (2,3,7),true,(51817/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(51817/500000)⟩, ⟨areaIndex (1,2,3),true,(93677/1000000)⟩, ⟨areaIndex (1,2,5),true,(6393/62500)⟩,
   ⟨areaIndex (1,2,4),true,(101121/1000000)⟩, ⟨areaIndex (3,5,7),true,(308189/1000000)⟩, ⟨areaIndex (3,4,7),true,(147267/500000)⟩,
   ⟨areaIndex (2,8,9),true,(77987/250000)⟩, ⟨areaIndex (2,5,9),true,(95339/250000)⟩, ⟨areaIndex (2,4,9),true,(36653/100000)⟩,
   ⟨areaIndex (2,3,8),true,(36201/125000)⟩, ⟨areaIndex (2,3,8),false,(585503/1000000)⟩, ⟨areaIndex (1,4,9),true,(199979/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 8,[14, 244, 9, 249, 183],⟨areaIndex (3,4,8),true,(101463/1000000)⟩⟩, .regular ⟨.polynomial 50,[279, 14, 13, 3, 228],⟨areaIndex (0,2,5),true,(25959/250000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 239, 8, 1, 29],⟨areaIndex (3,8,9),true,(31227/250000)⟩⟩, .regular ⟨.polynomial 46,[24, 4, 255, 19, 44, 269, 31],⟨areaIndex (2,4,7),true,(145537/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[21, 5, 256, 19, 22, 270, 32],⟨areaIndex (2,5,7),true,(16279/100000)⟩⟩, .regular ⟨.polynomial 51,[37, 36, 12, 271, 261, 28, 188],⟨areaIndex (1,7,9),true,(97693/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[243, 21, 42, 255, 17, 250, 222],⟨areaIndex (1,4,8),true,(160481/1000000)⟩⟩, .regular ⟨.polynomial 17,[244, 20, 13, 256, 15, 251, 223],⟨areaIndex (2,4,8),true,(19863/125000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 25, 23, 260, 10, 251, 191],⟨areaIndex (1,7,8),true,(97611/1000000)⟩⟩, .regular ⟨.polynomial 48,[23, 244, 258, 38, 264, 251, 192],⟨areaIndex (4,7,9),true,(23879/250000)⟩⟩,
   .regular ⟨.polynomial 21,[259, 16, 265, 7, 23, 247, 234],⟨areaIndex (5,8,9),true,(125761/1000000)⟩⟩, .regular ⟨.polynomial 24,[34, 5, 246],⟨areaIndex (1,5,9),true,(207521/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(207521/500000)⟩, ⟨areaIndex (5,8,9),true,(125761/1000000)⟩, ⟨areaIndex (4,7,9),true,(23879/250000)⟩,
   ⟨areaIndex (1,7,8),true,(97611/1000000)⟩, ⟨areaIndex (2,4,8),true,(19863/125000)⟩, ⟨areaIndex (1,4,8),true,(160481/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(97693/1000000)⟩, ⟨areaIndex (2,5,7),true,(16279/100000)⟩, ⟨areaIndex (2,4,7),true,(145537/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(31227/250000)⟩, ⟨areaIndex (0,2,5),true,(25959/250000)⟩, ⟨areaIndex (3,4,8),true,(101463/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 25,[3, 6, 246],⟨areaIndex (1,8,9),true,(18019/62500)⟩⟩, .regular ⟨.polynomial 27,[13, 265, 256],⟨areaIndex (2,3,8),true,(144817/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 43, 249],⟨areaIndex (2,5,9),true,(190869/500000)⟩⟩, .regular ⟨.polynomial 29,[14, 258, 36],⟨areaIndex (3,4,7),true,(18409/62500)⟩⟩,
   .regular ⟨.polynomial 31,[260, 13, 5],⟨areaIndex (3,5,9),true,(343669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[249, 252, 289, 42, 297, 19, 286],⟨areaIndex (1,2,7),true,(93981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[246, 2, 42, 284, 19, 32],⟨areaIndex (2,3,7),true,(20727/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[47, 262, 10, 285, 288, 275, 25],⟨areaIndex (2,7,9),true,(126057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[244, 19, 12, 6, 21, 248],⟨areaIndex (1,3,8),false,(153907/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[204, 265, 39, 7, 245, 276],⟨areaIndex (2,4,8),false,(468987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[205, 266, 40, 8, 36, 271],⟨areaIndex (3,4,8),true,(20293/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[33, 266, 275, 4, 21, 35, 43],⟨areaIndex (0,5,7),true,(76571/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(76571/500000)⟩, ⟨areaIndex (3,4,8),true,(20293/200000)⟩, ⟨areaIndex (2,4,8),false,(468987/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(153907/250000)⟩, ⟨areaIndex (2,7,9),true,(126057/1000000)⟩, ⟨areaIndex (2,3,7),true,(20727/200000)⟩,
   ⟨areaIndex (1,2,7),true,(93981/1000000)⟩, ⟨areaIndex (3,5,9),true,(343669/1000000)⟩, ⟨areaIndex (3,4,7),true,(18409/62500)⟩,
   ⟨areaIndex (2,5,9),true,(190869/500000)⟩, ⟨areaIndex (2,3,8),true,(144817/500000)⟩, ⟨areaIndex (1,8,9),true,(18019/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[34, 267, 276, 5, 27, 40, 17],⟨areaIndex (1,4,7),true,(207467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[35, 268, 277, 6, 27, 40, 44],⟨areaIndex (1,5,7),true,(224733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[36, 269, 278, 7, 281, 275, 267],⟨areaIndex (4,5,7),true,(9501/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[246, 262, 7, 22, 19, 268, 264],⟨areaIndex (4,7,8),true,(100113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[245, 265, 25, 5, 43, 292, 16],⟨areaIndex (1,5,8),true,(117051/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[246, 266, 26, 6, 42, 284, 14],⟨areaIndex (2,5,8),true,(228621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[247, 267, 27, 7, 34, 3, 265],⟨areaIndex (5,7,8),true,(61099/500000)⟩⟩, .regular ⟨.polynomial 33,[22, 3],⟨areaIndex (1,3,4),true,(352287/500000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 1],⟨areaIndex (1,3,5),true,(726659/1000000)⟩⟩, .regular ⟨.polynomial 0,[285, 5],⟨areaIndex (2,3,4),true,(699963/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[286, 3],⟨areaIndex (2,3,5),true,(11282/15625)⟩⟩, .regular ⟨.polynomial 38,[10, 29, 25],⟨areaIndex (1,4,9),true,(100169/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(100169/250000)⟩, ⟨areaIndex (2,3,5),true,(11282/15625)⟩, ⟨areaIndex (2,3,4),true,(699963/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(726659/1000000)⟩, ⟨areaIndex (1,3,4),true,(352287/500000)⟩, ⟨areaIndex (5,7,8),true,(61099/500000)⟩,
   ⟨areaIndex (2,5,8),true,(228621/1000000)⟩, ⟨areaIndex (1,5,8),true,(117051/500000)⟩, ⟨areaIndex (4,7,8),true,(100113/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(9501/100000)⟩, ⟨areaIndex (1,5,7),true,(224733/1000000)⟩, ⟨areaIndex (1,4,7),true,(207467/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 40,[219, 6, 280],⟨areaIndex (2,3,8),false,(585379/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 289, 280],⟨areaIndex (2,3,8),true,(57927/200000)⟩⟩,
   .regular ⟨.polynomial 42,[34, 18, 28],⟨areaIndex (2,4,9),true,(36711/100000)⟩⟩, .regular ⟨.polynomial 49,[34, 19, 274],⟨areaIndex (2,5,9),true,(381847/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[292, 20, 274],⟨areaIndex (2,8,9),true,(312057/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 284, 13],⟨areaIndex (3,4,7),true,(147289/500000)⟩⟩,
   .regular ⟨.polynomial 44,[286, 285, 11],⟨areaIndex (3,5,7),true,(154099/500000)⟩⟩, .regular ⟨.polynomial 4,[323, 11, 322, 44, 276],⟨areaIndex (1,2,4),true,(25283/250000)⟩⟩,
   .regular ⟨.polynomial 5,[324, 11, 322, 45, 277],⟨areaIndex (1,2,5),true,(12787/125000)⟩⟩, .regular ⟨.polynomial 45,[1, 301, 314, 11, 265],⟨areaIndex (1,2,3),true,(46841/500000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 4, 312, 12, 274],⟨areaIndex (2,3,7),true,(25911/250000)⟩⟩, .regular ⟨.polynomial 8,[13, 291, 9, 296, 230],⟨areaIndex (3,4,8),true,(101469/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101469/1000000)⟩, ⟨areaIndex (2,3,7),true,(25911/250000)⟩, ⟨areaIndex (1,2,3),true,(46841/500000)⟩,
   ⟨areaIndex (1,2,5),true,(12787/125000)⟩, ⟨areaIndex (1,2,4),true,(25283/250000)⟩, ⟨areaIndex (3,5,7),true,(154099/500000)⟩,
   ⟨areaIndex (3,4,7),true,(147289/500000)⟩, ⟨areaIndex (2,8,9),true,(312057/1000000)⟩, ⟨areaIndex (2,5,9),true,(381847/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(36711/100000)⟩, ⟨areaIndex (2,3,8),true,(57927/200000)⟩, ⟨areaIndex (2,3,8),false,(585379/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 52,[303, 285, 9, 289, 26],⟨areaIndex (4,5,9),true,(93749/1000000)⟩⟩, .regular ⟨.polynomial 10,[11, 286, 8, 1, 27],⟨areaIndex (3,8,9),true,(2499/20000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 4, 302, 18, 42, 316, 29],⟨areaIndex (2,4,7),true,(36419/250000)⟩⟩, .regular ⟨.polynomial 12,[20, 5, 303, 18, 21, 317, 30],⟨areaIndex (2,5,7),true,(20363/125000)⟩⟩,
   .regular ⟨.polynomial 51,[35, 34, 12, 318, 308, 26, 235],⟨areaIndex (1,7,9),true,(48903/500000)⟩⟩, .regular ⟨.polynomial 16,[290, 20, 40, 302, 17, 297, 269],⟨areaIndex (1,4,8),true,(160619/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[291, 19, 13, 303, 15, 298, 270],⟨areaIndex (2,4,8),true,(158983/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 24, 22, 307, 10, 298, 238],⟨areaIndex (1,7,8),true,(97619/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 291, 305, 36, 311, 298, 239],⟨areaIndex (4,7,9),true,(9553/100000)⟩⟩, .regular ⟨.polynomial 21,[306, 16, 312, 7, 22, 294, 281],⟨areaIndex (5,8,9),true,(125779/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[32, 5, 293],⟨areaIndex (1,5,9),true,(415539/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 6, 293],⟨areaIndex (1,8,9),true,(11537/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(11537/40000)⟩, ⟨areaIndex (1,5,9),true,(415539/1000000)⟩, ⟨areaIndex (5,8,9),true,(125779/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(9553/100000)⟩, ⟨areaIndex (1,7,8),true,(97619/1000000)⟩, ⟨areaIndex (2,4,8),true,(158983/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(160619/1000000)⟩, ⟨areaIndex (1,7,9),true,(48903/500000)⟩, ⟨areaIndex (2,5,7),true,(20363/125000)⟩,
   ⟨areaIndex (2,4,7),true,(36419/250000)⟩, ⟨areaIndex (3,8,9),true,(2499/20000)⟩, ⟨areaIndex (4,5,9),true,(93749/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[13, 312, 303],⟨areaIndex (2,3,8),true,(72411/250000)⟩⟩, .regular ⟨.polynomial 28,[9, 41, 296],⟨areaIndex (2,5,9),true,(381961/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[306, 12, 4],⟨areaIndex (3,5,9),true,(343729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[295, 298, 335, 39, 343, 18, 332],⟨areaIndex (1,2,7),true,(46991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[43, 307, 8, 330, 333, 320, 23],⟨areaIndex (2,7,9),true,(126091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[289, 17, 10, 4, 19, 293],⟨areaIndex (1,3,8),false,(615539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[249, 310, 36, 5, 290, 321],⟨areaIndex (2,4,8),false,(468977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[250, 311, 37, 6, 33, 316],⟨areaIndex (3,4,8),true,(10147/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[31, 311, 320, 21, 24, 36, 14],⟨areaIndex (1,4,7),true,(103767/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[32, 312, 321, 22, 24, 36, 40],⟨areaIndex (1,5,7),true,(112413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[289, 305, 5, 18, 15, 311, 307],⟨areaIndex (4,7,8),true,(100121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[289, 305, 6, 323, 326, 312, 22],⟨areaIndex (4,5,7),true,(95017/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(95017/1000000)⟩, ⟨areaIndex (4,7,8),true,(100121/1000000)⟩, ⟨areaIndex (1,5,7),true,(112413/500000)⟩,
   ⟨areaIndex (1,4,7),true,(103767/500000)⟩, ⟨areaIndex (3,4,8),true,(10147/100000)⟩, ⟨areaIndex (2,4,8),false,(468977/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(615539/1000000)⟩, ⟨areaIndex (2,7,9),true,(126091/1000000)⟩, ⟨areaIndex (1,2,7),true,(46991/500000)⟩,
   ⟨areaIndex (3,5,9),true,(343729/1000000)⟩, ⟨areaIndex (2,5,9),true,(381961/1000000)⟩, ⟨areaIndex (2,3,8),true,(72411/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[289, 309, 22, 4, 39, 336, 13],⟨areaIndex (1,5,8),true,(29273/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[290, 310, 23, 5, 38, 328, 11],⟨areaIndex (2,5,8),true,(14291/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[291, 311, 24, 6, 31, 2, 309],⟨areaIndex (5,7,8),true,(611/5000)⟩⟩, .regular ⟨.polynomial 33,[19, 4],⟨areaIndex (1,3,4),true,(70459/100000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 1],⟨areaIndex (1,3,5),true,(726669/1000000)⟩⟩, .regular ⟨.polynomial 0,[329, 6],⟨areaIndex (2,3,4),true,(699971/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[330, 3],⟨areaIndex (2,3,5),true,(14441/20000)⟩⟩, .regular ⟨.polynomial 38,[10, 26, 22],⟨areaIndex (1,4,9),true,(40087/100000)⟩⟩,
   .regular ⟨.polynomial 40,[263, 6, 324],⟨areaIndex (2,3,8),false,(9146/15625)⟩⟩, .regular ⟨.polynomial 42,[30, 16, 24],⟨areaIndex (2,4,9),true,(367297/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[30, 17, 317],⟨areaIndex (2,5,9),true,(76399/200000)⟩⟩, .regular ⟨.polynomial 3,[335, 18, 317],⟨areaIndex (2,8,9),true,(312091/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(312091/1000000)⟩, ⟨areaIndex (2,5,9),true,(76399/200000)⟩, ⟨areaIndex (2,4,9),true,(367297/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(9146/15625)⟩, ⟨areaIndex (1,4,9),true,(40087/100000)⟩, ⟨areaIndex (2,3,5),true,(14441/20000)⟩,
   ⟨areaIndex (2,3,4),true,(699971/1000000)⟩, ⟨areaIndex (1,3,5),true,(726669/1000000)⟩, ⟨areaIndex (1,3,4),true,(70459/100000)⟩,
   ⟨areaIndex (5,7,8),true,(611/5000)⟩, ⟨areaIndex (2,5,8),true,(14291/62500)⟩, ⟨areaIndex (1,5,8),true,(29273/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[16, 327, 13],⟨areaIndex (3,4,7),true,(294591/1000000)⟩⟩, .regular ⟨.polynomial 44,[329, 328, 10],⟨areaIndex (3,5,7),true,(1541/5000)⟩⟩,
   .regular ⟨.polynomial 4,[366, 10, 365, 40, 319],⟨areaIndex (1,2,4),true,(20227/200000)⟩⟩, .regular ⟨.polynomial 5,[367, 10, 365, 41, 320],⟨areaIndex (1,2,5),true,(51149/500000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 344, 357, 10, 308],⟨areaIndex (1,2,3),true,(93683/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 4, 355, 11, 317],⟨areaIndex (2,3,7),true,(51823/500000)⟩⟩,
   .regular ⟨.polynomial 52,[345, 327, 8, 331, 23],⟨areaIndex (4,5,9),true,(93789/1000000)⟩⟩, .regular ⟨.polynomial 10,[30, 328, 7, 23, 24],⟨areaIndex (3,8,9),true,(62481/500000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 3, 344, 16, 37, 358, 26],⟨areaIndex (2,4,7),true,(9107/62500)⟩⟩, .regular ⟨.polynomial 12,[18, 4, 345, 16, 19, 359, 27],⟨areaIndex (2,5,7),true,(32587/200000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 30, 11, 360, 350, 24, 277],⟨areaIndex (1,7,9),true,(97837/1000000)⟩⟩, .regular ⟨.polynomial 16,[332, 18, 35, 344, 15, 339, 311],⟨areaIndex (1,4,8),true,(10041/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(10041/62500)⟩, ⟨areaIndex (1,7,9),true,(97837/1000000)⟩, ⟨areaIndex (2,5,7),true,(32587/200000)⟩,
   ⟨areaIndex (2,4,7),true,(9107/62500)⟩, ⟨areaIndex (3,8,9),true,(62481/500000)⟩, ⟨areaIndex (4,5,9),true,(93789/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(51823/500000)⟩, ⟨areaIndex (1,2,3),true,(93683/1000000)⟩, ⟨areaIndex (1,2,5),true,(51149/500000)⟩,
   ⟨areaIndex (1,2,4),true,(20227/200000)⟩, ⟨areaIndex (3,5,7),true,(1541/5000)⟩, ⟨areaIndex (3,4,7),true,(294591/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 17,[333, 17, 12, 345, 14, 340, 312],⟨areaIndex (2,4,8),true,(4969/31250)⟩⟩, .regular ⟨.polynomial 47,[8, 22, 20, 349, 9, 340, 280],⟨areaIndex (1,7,8),true,(4881/50000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 333, 347, 33, 353, 340, 281],⟨areaIndex (4,7,9),true,(47767/500000)⟩⟩, .regular ⟨.polynomial 21,[348, 15, 354, 7, 20, 336, 323],⟨areaIndex (5,8,9),true,(15723/125000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 5, 334],⟨areaIndex (1,8,9),true,(288457/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 353, 344],⟨areaIndex (2,3,8),true,(144823/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 37, 337],⟨areaIndex (2,5,9),true,(191013/500000)⟩⟩, .regular ⟨.polynomial 31,[347, 11, 3],⟨areaIndex (3,5,9),true,(171873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[38, 347, 6, 370, 373, 360, 20],⟨areaIndex (2,7,9),true,(126101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[329, 37, 8, 3, 16, 333],⟨areaIndex (1,3,8),false,(76939/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[289, 350, 32, 4, 330, 361],⟨areaIndex (2,4,8),false,(18759/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[290, 351, 33, 5, 29, 356],⟨areaIndex (3,4,8),true,(101471/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101471/1000000)⟩, ⟨areaIndex (2,4,8),false,(18759/40000)⟩, ⟨areaIndex (1,3,8),false,(76939/125000)⟩,
   ⟨areaIndex (2,7,9),true,(126101/1000000)⟩, ⟨areaIndex (3,5,9),true,(171873/500000)⟩, ⟨areaIndex (2,5,9),true,(191013/500000)⟩,
   ⟨areaIndex (2,3,8),true,(144823/500000)⟩, ⟨areaIndex (1,8,9),true,(288457/1000000)⟩, ⟨areaIndex (5,8,9),true,(15723/125000)⟩,
   ⟨areaIndex (4,7,9),true,(47767/500000)⟩, ⟨areaIndex (1,7,8),true,(4881/50000)⟩, ⟨areaIndex (2,4,8),true,(4969/31250)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[27, 351, 360, 18, 21, 32, 12],⟨areaIndex (1,4,7),true,(207551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[28, 352, 361, 19, 21, 32, 36],⟨areaIndex (1,5,7),true,(224851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[329, 345, 5, 16, 13, 351, 347],⟨areaIndex (4,7,8),true,(25031/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[329, 345, 6, 363, 366, 352, 20],⟨areaIndex (4,5,7),true,(95023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[329, 349, 20, 4, 33, 367, 9],⟨areaIndex (2,5,8),true,(228667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[330, 350, 21, 5, 27, 1, 348],⟨areaIndex (5,7,8),true,(61101/500000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 3],⟨areaIndex (1,3,4),true,(352297/500000)⟩⟩, .regular ⟨.polynomial 34,[17, 1],⟨areaIndex (1,3,5),true,(45417/62500)⟩⟩,
   .regular ⟨.polynomial 0,[368, 5],⟨areaIndex (2,3,4),true,(349987/500000)⟩⟩, .regular ⟨.polynomial 35,[369, 3],⟨areaIndex (2,3,5),true,(180513/250000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 23, 19],⟨areaIndex (1,4,9),true,(200461/500000)⟩⟩, .regular ⟨.polynomial 40,[302, 6, 363],⟨areaIndex (2,3,8),false,(585333/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(585333/1000000)⟩, ⟨areaIndex (1,4,9),true,(200461/500000)⟩, ⟨areaIndex (2,3,5),true,(180513/250000)⟩,
   ⟨areaIndex (2,3,4),true,(349987/500000)⟩, ⟨areaIndex (1,3,5),true,(45417/62500)⟩, ⟨areaIndex (1,3,4),true,(352297/500000)⟩,
   ⟨areaIndex (5,7,8),true,(61101/500000)⟩, ⟨areaIndex (2,5,8),true,(228667/1000000)⟩, ⟨areaIndex (4,5,7),true,(95023/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(25031/250000)⟩, ⟨areaIndex (1,5,7),true,(224851/1000000)⟩, ⟨areaIndex (1,4,7),true,(207551/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 42,[27, 15, 21],⟨areaIndex (2,4,9),true,(367347/1000000)⟩⟩, .regular ⟨.polynomial 49,[27, 16, 356],⟨areaIndex (2,5,9),true,(95509/250000)⟩⟩,
   .regular ⟨.polynomial 3,[374, 17, 356],⟨areaIndex (2,8,9),true,(312101/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 366, 12],⟨areaIndex (3,4,7),true,(58919/200000)⟩⟩,
   .regular ⟨.polynomial 44,[368, 367, 10],⟨areaIndex (3,5,7),true,(154101/500000)⟩⟩, .regular ⟨.polynomial 4,[405, 10, 404, 36, 358],⟨areaIndex (1,2,4),true,(6321/62500)⟩⟩,
   .regular ⟨.polynomial 5,[406, 10, 404, 37, 359],⟨areaIndex (1,2,5),true,(102299/1000000)⟩⟩, .regular ⟨.polynomial 6,[38, 3, 393, 10, 355],⟨areaIndex (2,3,7),true,(103647/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[39, 24, 12, 384, 311],⟨areaIndex (1,3,9),true,(22003/200000)⟩⟩, .regular ⟨.polynomial 10,[27, 366, 6, 21, 22],⟨areaIndex (3,8,9),true,(62483/500000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 41, 382, 15, 33, 396, 24],⟨areaIndex (2,4,7),true,(36431/250000)⟩⟩, .regular ⟨.polynomial 12,[17, 42, 383, 15, 18, 397, 25],⟨areaIndex (2,5,7),true,(32589/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(32589/200000)⟩, ⟨areaIndex (2,4,7),true,(36431/250000)⟩, ⟨areaIndex (3,8,9),true,(62483/500000)⟩,
   ⟨areaIndex (1,3,9),true,(22003/200000)⟩, ⟨areaIndex (2,3,7),true,(103647/1000000)⟩, ⟨areaIndex (1,2,5),true,(102299/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(6321/62500)⟩, ⟨areaIndex (3,5,7),true,(154101/500000)⟩, ⟨areaIndex (3,4,7),true,(58919/200000)⟩,
   ⟨areaIndex (2,8,9),true,(312101/1000000)⟩, ⟨areaIndex (2,5,9),true,(95509/250000)⟩, ⟨areaIndex (2,4,9),true,(367347/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 51,[28, 68, 10, 398, 388, 22, 315],⟨areaIndex (1,7,9),true,(48923/500000)⟩⟩, .regular ⟨.polynomial 16,[370, 17, 32, 382, 14, 377, 349],⟨areaIndex (1,4,8),true,(80333/500000)⟩⟩,
   .regular ⟨.polynomial 17,[371, 16, 11, 383, 13, 378, 350],⟨areaIndex (2,4,8),true,(31803/200000)⟩⟩, .regular ⟨.polynomial 47,[46, 21, 19, 387, 8, 378, 318],⟨areaIndex (1,7,8),true,(97621/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[19, 371, 385, 31, 391, 378, 319],⟨areaIndex (4,7,9),true,(5971/62500)⟩⟩, .regular ⟨.polynomial 21,[386, 14, 392, 7, 19, 374, 361],⟨areaIndex (5,8,9),true,(62893/500000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 5, 373],⟨areaIndex (1,5,9),true,(415697/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 6, 373],⟨areaIndex (1,8,9),true,(288467/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 392, 383],⟨areaIndex (2,3,8),true,(289647/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 36, 376],⟨areaIndex (2,5,9),true,(191023/500000)⟩⟩,
   .regular ⟨.polynomial 32,[24],⟨areaIndex (3,4,5),false,(69487/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[37, 386, 7, 409, 412, 399, 20],⟨areaIndex (2,7,9),true,(15763/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(15763/125000)⟩, ⟨areaIndex (3,4,5),false,(69487/250000)⟩, ⟨areaIndex (2,5,9),true,(191023/500000)⟩,
   ⟨areaIndex (2,3,8),true,(289647/1000000)⟩, ⟨areaIndex (1,8,9),true,(288467/1000000)⟩, ⟨areaIndex (1,5,9),true,(415697/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(62893/500000)⟩, ⟨areaIndex (4,7,9),true,(5971/62500)⟩, ⟨areaIndex (1,7,8),true,(97621/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(31803/200000)⟩, ⟨areaIndex (1,4,8),true,(80333/500000)⟩, ⟨areaIndex (1,7,9),true,(48923/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[368, 36, 9, 3, 55, 372],⟨areaIndex (1,3,8),false,(38469/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, true⟩,[328, 20, 13, 17, 376, 374],⟨areaIndex (1,2,7),false,(497681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[329, 390, 33, 5, 370, 401],⟨areaIndex (2,4,8),false,(468973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[330, 391, 34, 6, 330],⟨areaIndex (2,5,8),false,(524353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[28, 391, 400, 20, 22, 33, 14],⟨areaIndex (1,4,7),true,(51889/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[368, 384, 5, 17, 14, 390, 386],⟨areaIndex (4,7,8),true,(801/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[367, 387, 20, 42, 34, 414, 11],⟨areaIndex (1,5,8),true,(234209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[368, 388, 21, 43, 33, 406, 9],⟨areaIndex (2,5,8),true,(22867/100000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 2],⟨areaIndex (1,3,4),true,(176149/250000)⟩⟩, .regular ⟨.polynomial 33,[381, 3],⟨areaIndex (1,7,8),false,(143683/500000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 40],⟨areaIndex (1,3,5),true,(726673/1000000)⟩⟩, .regular ⟨.polynomial 0,[407, 5],⟨areaIndex (2,3,4),true,(27999/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(27999/40000)⟩, ⟨areaIndex (1,3,5),true,(726673/1000000)⟩, ⟨areaIndex (1,7,8),false,(143683/500000)⟩,
   ⟨areaIndex (1,3,4),true,(176149/250000)⟩, ⟨areaIndex (2,5,8),true,(22867/100000)⟩, ⟨areaIndex (1,5,8),true,(234209/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(801/8000)⟩, ⟨areaIndex (1,4,7),true,(51889/250000)⟩, ⟨areaIndex (2,5,8),false,(524353/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(468973/1000000)⟩, ⟨areaIndex (1,2,7),false,(497681/1000000)⟩, ⟨areaIndex (1,3,8),false,(38469/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 0,[380, 6],⟨areaIndex (2,7,8),false,(262597/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 24, 20],⟨areaIndex (1,4,9),true,(200469/500000)⟩⟩,
   .regular ⟨.polynomial 40,[341, 6, 402],⟨areaIndex (2,3,8),false,(58533/100000)⟩⟩, .regular ⟨.polynomial 42,[28, 15, 22],⟨areaIndex (2,4,9),true,(91841/250000)⟩⟩,
   .regular ⟨.polynomial 3,[412, 16, 394],⟨areaIndex (2,8,9),true,(39013/125000)⟩⟩, .regular ⟨.polynomial 43,[53, 404, 11],⟨areaIndex (3,4,7),true,(73649/250000)⟩⟩,
   .regular ⟨.polynomial 52,[417, 399, 2, 403, 15],⟨areaIndex (4,5,9),true,(93803/1000000)⟩⟩, .regular ⟨.polynomial 10,[22, 400, 2, 55, 16],⟨areaIndex (3,8,9),true,(15621/125000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 75, 416, 11, 29, 430, 19],⟨areaIndex (2,4,7),true,(145727/1000000)⟩⟩, .regular ⟨.polynomial 12,[51, 76, 417, 10, 13, 431, 20],⟨areaIndex (2,5,7),true,(40737/250000)⟩⟩,
   .regular ⟨.polynomial 16,[403, 11, 26, 415, 8, 410, 382],⟨areaIndex (1,4,8),true,(160669/1000000)⟩⟩, .regular ⟨.polynomial 17,[404, 49, 6, 416, 7, 411, 383],⟨areaIndex (2,4,8),true,(159017/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(159017/1000000)⟩, ⟨areaIndex (1,4,8),true,(160669/1000000)⟩, ⟨areaIndex (2,5,7),true,(40737/250000)⟩,
   ⟨areaIndex (2,4,7),true,(145727/1000000)⟩, ⟨areaIndex (3,8,9),true,(15621/125000)⟩, ⟨areaIndex (4,5,9),true,(93803/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(73649/250000)⟩, ⟨areaIndex (2,8,9),true,(39013/125000)⟩, ⟨areaIndex (2,4,9),true,(91841/250000)⟩,
   ⟨areaIndex (2,3,8),false,(58533/100000)⟩, ⟨areaIndex (1,4,9),true,(200469/500000)⟩, ⟨areaIndex (2,7,8),false,(262597/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 28,[2, 24, 403],⟨areaIndex (2,5,9),true,(95513/250000)⟩⟩, .regular ⟨.polynomial 54,[61, 5, 406],⟨areaIndex (3,4,9),true,(319439/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[414, 6, 32],⟨areaIndex (3,5,9),true,(171877/500000)⟩⟩, .regular ⟨.polynomial 55,[15],⟨areaIndex (2,4,5),false,(12001/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[27, 415, 36, 438, 441, 428, 11],⟨areaIndex (2,7,9),true,(25221/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[397, 11, 8, 45, 356, 422],⟨areaIndex (3,5,7),false,(19869/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[398, 12, 9, 46, 2, 31],⟨areaIndex (4,5,7),false,(52113/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[399, 67, 7, 34, 86, 403],⟨areaIndex (1,3,8),false,(307751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[17, 419, 428, 48, 50, 23, 9],⟨areaIndex (1,4,7),true,(103779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[18, 420, 429, 49, 50, 22, 26],⟨areaIndex (1,5,7),true,(11243/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[19, 421, 430, 50, 398, 8, 415],⟨areaIndex (4,7,9),false,(92173/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,3, true⟩,[397, 413, 6, 431, 20, 435],⟨areaIndex (2,3,7),false,(395227/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(395227/1000000)⟩, ⟨areaIndex (4,7,9),false,(92173/200000)⟩, ⟨areaIndex (1,5,7),true,(11243/50000)⟩,
   ⟨areaIndex (1,4,7),true,(103779/500000)⟩, ⟨areaIndex (1,3,8),false,(307751/500000)⟩, ⟨areaIndex (4,5,7),false,(52113/200000)⟩,
   ⟨areaIndex (3,5,7),false,(19869/31250)⟩, ⟨areaIndex (2,7,9),true,(25221/200000)⟩, ⟨areaIndex (2,4,5),false,(12001/40000)⟩,
   ⟨areaIndex (3,5,9),true,(171877/500000)⟩, ⟨areaIndex (3,4,9),true,(319439/1000000)⟩, ⟨areaIndex (2,5,9),true,(95513/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[398, 414, 7, 432, 435, 421, 17],⟨areaIndex (4,5,7),true,(3801/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[398, 418, 17, 73, 63, 436, 12],⟨areaIndex (2,5,8),true,(228671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[8, 68, 425, 426, 93, 55, 118],⟨areaIndex (1,2,8),true,(94987/1000000)⟩⟩, .regular ⟨.polynomial 56,[411, 449, 6],⟨areaIndex (3,4,7),false,(593783/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[367, 2, 428],⟨areaIndex (2,3,8),false,(585329/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 57, 437],⟨areaIndex (3,7,8),false,(194341/500000)⟩⟩,
   .regular ⟨.polynomial 42,[21, 13, 49],⟨areaIndex (2,4,9),true,(45921/125000)⟩⟩, .regular ⟨.polynomial 49,[21, 14, 422],⟨areaIndex (2,5,9),true,(382053/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[440, 15, 422],⟨areaIndex (2,8,9),true,(62421/200000)⟩⟩, .regular ⟨.polynomial 43,[5, 432, 39],⟨areaIndex (3,4,8),false,(200329/500000)⟩⟩,
   .regular ⟨.polynomial 46,[40, 101, 442, 37, 22, 456, 14],⟨areaIndex (2,4,7),true,(2277/15625)⟩⟩, .regular ⟨.polynomial 51,[20, 127, 3, 457, 447, 13, 374],⟨areaIndex (1,7,9),true,(97849/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(97849/1000000)⟩, ⟨areaIndex (2,4,7),true,(2277/15625)⟩, ⟨areaIndex (3,4,8),false,(200329/500000)⟩,
   ⟨areaIndex (2,8,9),true,(62421/200000)⟩, ⟨areaIndex (2,5,9),true,(382053/1000000)⟩, ⟨areaIndex (2,4,9),true,(45921/125000)⟩,
   ⟨areaIndex (3,7,8),false,(194341/500000)⟩, ⟨areaIndex (2,3,8),false,(585329/1000000)⟩, ⟨areaIndex (3,4,7),false,(593783/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(94987/1000000)⟩, ⟨areaIndex (2,5,8),true,(228671/1000000)⟩, ⟨areaIndex (4,5,7),true,(3801/40000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 17,[429, 74, 3, 441, 5, 436, 408],⟨areaIndex (2,4,8),true,(79509/500000)⟩⟩, .regular ⟨.polynomial 57,[16, 1, 56],⟨areaIndex (1,4,9),true,(400943/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 2, 429],⟨areaIndex (1,5,9),true,(415709/1000000)⟩⟩, .regular ⟨.polynomial 58,[4, 22, 58],⟨areaIndex (2,4,9),true,(367369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[420, 88, 3, 55, 107, 424],⟨areaIndex (1,3,8),false,(615501/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(615501/1000000)⟩, ⟨areaIndex (2,4,9),true,(367369/1000000)⟩, ⟨areaIndex (1,5,9),true,(415709/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(400943/1000000)⟩, ⟨areaIndex (2,4,8),true,(79509/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(93683/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(6321/62500)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,7),true,(46991/500000)⟩, ⟨areaIndex (1,2,7),false,(497681/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(94987/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(176149/250000)⟩,
   ⟨areaIndex (1,3,5),true,(726673/1000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),false,(615501/1000000)⟩, ⟨areaIndex (1,3,9),true,(22003/200000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩,
   ⟨areaIndex (1,4,9),true,(400943/1000000)⟩, ⟨areaIndex (1,5,7),true,(11243/50000)⟩, ⟨areaIndex (1,5,9),true,(415709/1000000)⟩,
   ⟨areaIndex (1,5,9),false,(240173713/250000000)⟩, ⟨areaIndex (1,7,8),true,(97621/1000000)⟩, ⟨areaIndex (1,7,8),false,(143683/500000)⟩,
   ⟨areaIndex (2,3,4),true,(27999/40000)⟩, ⟨areaIndex (2,3,5),true,(180513/250000)⟩, ⟨areaIndex (2,3,7),true,(103647/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(395227/1000000)⟩, ⟨areaIndex (2,3,8),true,(289647/1000000)⟩, ⟨areaIndex (2,3,8),false,(585329/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(123588359/250000000)⟩, ⟨areaIndex (2,4,8),true,(79509/500000)⟩, ⟨areaIndex (2,4,8),false,(468973/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(367369/1000000)⟩, ⟨areaIndex (2,4,9),false,(198815537/250000000)⟩, ⟨areaIndex (2,5,8),true,(228671/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(524353/1000000)⟩, ⟨areaIndex (2,5,9),true,(382053/1000000)⟩, ⟨areaIndex (2,5,9),false,(53851/62500)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,8),false,(262597/1000000)⟩, ⟨areaIndex (2,7,9),true,(25221/200000)⟩,
   ⟨areaIndex (2,7,9),false,(432193/1000000)⟩, ⟨areaIndex (2,8,9),true,(62421/200000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(69487/250000)⟩, ⟨areaIndex (3,4,8),true,(101471/1000000)⟩, ⟨areaIndex (3,4,8),false,(200329/500000)⟩,
   ⟨areaIndex (3,4,9),true,(319439/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(154101/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(171877/500000)⟩, ⟨areaIndex (3,5,9),false,(32786597/40000000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(194341/500000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(15621/125000)⟩, ⟨areaIndex (4,5,7),true,(3801/40000)⟩, ⟨areaIndex (4,5,7),false,(52113/200000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93803/1000000)⟩, ⟨areaIndex (4,7,8),true,(801/8000)⟩,
   ⟨areaIndex (4,7,8),false,(134861/500000)⟩, ⟨areaIndex (4,7,9),true,(5971/62500)⟩, ⟨areaIndex (4,7,9),false,(92173/200000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(61101/500000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(62893/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpppmmpStage0
