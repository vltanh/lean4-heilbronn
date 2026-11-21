module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmpmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(479259/1000000)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((343231/1000000),(411329/500000)), ((160151/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((472007/1000000),(6973/8000)), ((33807/200000),(126647/200000)), ((131903/1000000),(309301/500000)), ((22877/50000),(447367/500000)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(410748387601/500000000000)⟩, ⟨areaIndex (2,4,9),false,(154316351549/250000000000)⟩,
   ⟨areaIndex (2,3,9),false,(440185114551/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(323848611/500000000)⟩,
   ⟨areaIndex (1,8,9),false,(398511860183/500000000000)⟩, ⟨areaIndex (1,5,9),false,(95719627307/100000000000)⟩, ⟨areaIndex (1,4,9),false,(27057288201/31250000000)⟩,
   ⟨areaIndex (1,4,5),false,(411329/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(362025872073/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(325695694351/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(343231/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(11259983211/100000000000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(313351568427/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(54105987/250000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(84428222211/500000000000)⟩, ⟨areaIndex (0,2,4),true,(197013600793/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(167083947923/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(4192711799/31250000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (410748387601/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (154316351549/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (440185114551/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959007739/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (323848611/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (398511860183/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95719627307/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (27057288201/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (411329/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (362025872073/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (325695694351/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (343231/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (11259983211/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (313351568427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (54105987/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (84428222211/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (197013600793/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (167083947923/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (4192711799/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 4 3 5 8 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 8 1 2 3 5

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 5 2 3 4 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 0 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 7 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 0 2 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 7 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 0 1 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 9 2 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,7,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (1,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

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

def terms24 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,5,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (0,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,5,9) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (4,5,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 8 0 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 4 8 0 3 5 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 5 9 0 1 3 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,3,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (4,5,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,4,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 3 4 5 7 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 4 3 5 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,5,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 40, 18],⟨areaIndex (1,5,9),true,(298599/1000000)⟩⟩, .regular ⟨.polynomial 1,[67, 45, 64, 48, 16],⟨areaIndex (1,2,5),true,(32327/250000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 36, 39, 37, 7],⟨areaIndex (2,5,7),true,(148931/1000000)⟩⟩, .regular ⟨.polynomial 3,[62, 25, 56, 38, 15],⟨areaIndex (2,4,8),true,(11837/125000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 21, 3, 30, 4],⟨areaIndex (1,5,8),true,(52851/500000)⟩⟩, .regular ⟨.polynomial 5,[43, 22, 38, 31, 5],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 58, 23, 64, 31, 59, 18],⟨areaIndex (3,8,9),true,(1167/12500)⟩⟩, .regular ⟨.polynomial 7,[54, 58, 45, 68, 5, 63, 17],⟨areaIndex (0,2,8),true,(25883/250000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 6, 42, 52, 45, 50, 13],⟨areaIndex (1,5,7),true,(37153/250000)⟩⟩, .regular ⟨.polynomial 9,[27, 68, 58, 44, 59, 43, 11],⟨areaIndex (0,5,7),true,(76557/500000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 69, 58, 44, 59, 6, 12],⟨areaIndex (0,7,8),true,(28917/250000)⟩⟩, .regular ⟨.polynomial 11,[70, 37, 64, 49, 3, 42, 25],⟨areaIndex (2,4,8),true,(62953/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(62953/500000)⟩, ⟨areaIndex (0,7,8),true,(28917/250000)⟩, ⟨areaIndex (0,5,7),true,(76557/500000)⟩,
   ⟨areaIndex (1,5,7),true,(37153/250000)⟩, ⟨areaIndex (0,2,8),true,(25883/250000)⟩, ⟨areaIndex (3,8,9),true,(1167/12500)⟩,
   ⟨areaIndex (2,5,8),true,(111151/1000000)⟩, ⟨areaIndex (1,5,8),true,(52851/500000)⟩, ⟨areaIndex (2,4,8),true,(11837/125000)⟩,
   ⟨areaIndex (2,5,7),true,(148931/1000000)⟩, ⟨areaIndex (1,2,5),true,(32327/250000)⟩, ⟨areaIndex (1,5,9),true,(298599/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[59, 35, 56, 46, 10, 42, 16],⟨areaIndex (1,4,7),true,(77241/500000)⟩⟩, .regular ⟨.polynomial 13,[78, 35, 57, 66, 76, 42, 27],⟨areaIndex (1,4,8),true,(94143/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 32, 48, 39, 51, 35, 15],⟨areaIndex (3,4,7),true,(18951/200000)⟩⟩, .regular ⟨.polynomial 15,[5, 64, 33],⟨areaIndex (0,5,9),true,(169557/500000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 65, 32],⟨areaIndex (0,8,9),true,(75417/250000)⟩⟩, .regular ⟨.polynomial 17,[3, 12, 39],⟨areaIndex (1,4,5),true,(58569/200000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 52, 3],⟨areaIndex (2,3,4),true,(56151/200000)⟩⟩, .regular ⟨.polynomial 19,[16, 51, 37],⟨areaIndex (2,5,9),true,(334931/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[46, 13, 37],⟨areaIndex (3,5,9),true,(873/3125)⟩⟩, .regular ⟨.polynomial 21,[42],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(665069/1000000)⟩⟩, .regular ⟨.polynomial 22,[54],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(665069/1000000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩,
   ⟨areaIndex (3,5,9),true,(873/3125)⟩, ⟨areaIndex (2,5,9),true,(334931/1000000)⟩, ⟨areaIndex (2,3,4),true,(56151/200000)⟩,
   ⟨areaIndex (1,4,5),true,(58569/200000)⟩, ⟨areaIndex (0,8,9),true,(75417/250000)⟩, ⟨areaIndex (0,5,9),true,(169557/500000)⟩,
   ⟨areaIndex (3,4,7),true,(18951/200000)⟩, ⟨areaIndex (1,4,8),true,(94143/1000000)⟩, ⟨areaIndex (1,4,7),true,(77241/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[71],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 24,[79],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 25,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[65],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (2,4,5),false,(143849/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[42, 53, 78, 86, 95, 76, 75],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[42, 52, 81, 83, 92, 17, 21],⟨areaIndex (1,7,8),true,(2701/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[43, 53, 82, 84, 91, 12, 69],⟨areaIndex (2,3,8),true,(170347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[44, 54, 83, 85, 89, 17, 59],⟨areaIndex (3,7,8),true,(23423/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[45, 55, 84, 86, 88, 61, 12],⟨areaIndex (3,8,9),true,(140827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[45, 71, 77, 4, 20, 22, 63],⟨areaIndex (4,7,8),true,(48781/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[44, 57, 30, 21, 5, 69, 32],⟨areaIndex (2,7,8),true,(25471/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(25471/250000)⟩, ⟨areaIndex (4,7,8),true,(48781/500000)⟩, ⟨areaIndex (3,8,9),true,(140827/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(23423/200000)⟩, ⟨areaIndex (2,3,8),true,(170347/500000)⟩, ⟨areaIndex (1,7,8),true,(2701/25000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (2,4,5),false,(143849/200000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[42, 52, 76, 5, 81, 65, 64],⟨areaIndex (3,4,7),true,(107401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[42, 0, 71, 74, 103, 102, 101],⟨areaIndex (0,1,7),true,(55073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[43, 1, 72, 75, 13, 82, 20],⟨areaIndex (1,5,7),true,(330913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[44, 2, 73, 76, 12, 70],⟨areaIndex (3,5,7),false,(633183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[45, 3, 74, 77, 11, 12],⟨areaIndex (4,5,7),false,(139159/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[14, 67, 35, 9, 101, 15],⟨areaIndex (0,2,8),true,(145751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[13, 64, 36, 30, 44, 20],⟨areaIndex (2,8,9),false,(611743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[45, 63, 75, 77, 17, 97, 27],⟨areaIndex (0,5,7),true,(288057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[46, 64, 76, 78, 2, 97, 27],⟨areaIndex (0,7,8),true,(66193/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 61, 77, 9, 26, 74, 73],⟨areaIndex (3,4,7),true,(121543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 65, 13, 72, 111, 109, 8],⟨areaIndex (0,1,8),true,(107011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 66, 14, 73, 91, 8],⟨areaIndex (1,5,8),true,(140651/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(140651/1000000)⟩, ⟨areaIndex (0,1,8),true,(107011/1000000)⟩, ⟨areaIndex (3,4,7),true,(121543/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(66193/500000)⟩, ⟨areaIndex (0,5,7),true,(288057/1000000)⟩, ⟨areaIndex (2,8,9),false,(611743/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(145751/1000000)⟩, ⟨areaIndex (4,5,7),false,(139159/250000)⟩, ⟨areaIndex (3,5,7),false,(633183/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(330913/1000000)⟩, ⟨areaIndex (0,1,7),true,(55073/500000)⟩, ⟨areaIndex (3,4,7),true,(107401/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 67, 13, 70, 102, 4],⟨areaIndex (0,5,8),true,(94741/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 68],⟨areaIndex (2,3,5),true,(350867/500000)⟩⟩,
   .regular ⟨.polynomial 28,[103, 1, 72],⟨areaIndex (0,4,5),true,(280741/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 100, 69],⟨areaIndex (0,5,9),true,(474057/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 101, 68],⟨areaIndex (0,8,9),true,(159193/500000)⟩⟩, .regular ⟨.polynomial 31,[23, 96, 90],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 32,[40, 6, 76],⟨areaIndex (1,4,5),true,(163897/500000)⟩⟩, .regular ⟨.polynomial 33,[92, 89, 9],⟨areaIndex (2,3,4),true,(307543/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[82, 23, 75],⟨areaIndex (3,5,7),true,(60623/200000)⟩⟩, .regular ⟨.polynomial 35,[83, 23, 74],⟨areaIndex (3,5,9),true,(326827/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[80, 23, 77],⟨areaIndex (4,5,7),true,(141781/500000)⟩⟩, .regular ⟨.polynomial 2,[9, 93, 96, 94, 64],⟨areaIndex (2,5,7),true,(150041/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(150041/1000000)⟩, ⟨areaIndex (4,5,7),true,(141781/500000)⟩, ⟨areaIndex (3,5,9),true,(326827/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(60623/200000)⟩, ⟨areaIndex (2,3,4),true,(307543/1000000)⟩, ⟨areaIndex (1,4,5),true,(163897/500000)⟩,
   ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(159193/500000)⟩, ⟨areaIndex (0,5,9),true,(474057/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(280741/1000000)⟩, ⟨areaIndex (2,3,5),true,(350867/500000)⟩, ⟨areaIndex (0,5,8),true,(94741/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[9, 77, 8, 82, 37],⟨areaIndex (0,5,8),true,(105547/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 80, 1, 87, 21],⟨areaIndex (2,5,8),true,(62553/500000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 3, 106, 96, 37, 16, 35],⟨areaIndex (1,4,7),true,(195743/1000000)⟩⟩, .regular ⟨.polynomial 39,[123, 85, 13, 116, 37, 92, 77],⟨areaIndex (2,4,8),true,(138939/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 117, 12, 93, 119, 86, 78],⟨areaIndex (4,8,9),true,(57053/500000)⟩⟩, .regular ⟨.polynomial 41,[130, 83, 108, 13, 27, 7, 72],⟨areaIndex (0,3,7),true,(20061/200000)⟩⟩,
   .regular ⟨.polynomial 42,[0, 115, 90],⟨areaIndex (0,3,9),true,(57261/200000)⟩⟩, .regular ⟨.polynomial 43,[120, 6, 89],⟨areaIndex (0,4,5),true,(291547/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 6, 90],⟨areaIndex (2,4,5),true,(71409/200000)⟩⟩, .regular ⟨.polynomial 19,[9, 101, 87],⟨areaIndex (2,5,9),true,(336041/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[92, 5, 87],⟨areaIndex (4,5,9),true,(150053/500000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,5,9),false,(349947/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(349947/500000)⟩, ⟨areaIndex (4,5,9),true,(150053/500000)⟩, ⟨areaIndex (2,5,9),true,(336041/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(71409/200000)⟩, ⟨areaIndex (0,4,5),true,(291547/1000000)⟩, ⟨areaIndex (0,3,9),true,(57261/200000)⟩,
   ⟨areaIndex (0,3,7),true,(20061/200000)⟩, ⟨areaIndex (4,8,9),true,(57053/500000)⟩, ⟨areaIndex (2,4,8),true,(138939/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(195743/1000000)⟩, ⟨areaIndex (2,5,8),true,(62553/500000)⟩, ⟨areaIndex (0,5,8),true,(105547/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(663959/1000000)⟩⟩, .regular ⟨.polynomial 23,[19],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 24,[6],⟨areaIndex (0,2,5),true,(291547/1000000)⟩⟩, .regular ⟨.polynomial 26,[19],⟨areaIndex (2,4,5),false,(692457/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (2,3,4),false,(128591/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[90, 101, 126, 11, 143, 23, 123],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[90, 100, 17, 131, 12, 32, 21],⟨areaIndex (3,7,8),true,(2589/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[91, 101, 18, 132, 12, 107, 21],⟨areaIndex (3,8,9),true,(73931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[91, 117, 123, 2, 66, 16, 109],⟨areaIndex (4,7,8),true,(99309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[90, 103, 33, 67, 3, 115, 21],⟨areaIndex (2,7,8),true,(20461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[90, 102, 122, 19, 35, 135, 29],⟨areaIndex (0,7,8),true,(145459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 37, 117, 120, 149, 148, 147],⟨areaIndex (0,1,7),true,(110273/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(110273/1000000)⟩, ⟨areaIndex (0,7,8),true,(145459/1000000)⟩, ⟨areaIndex (2,7,8),true,(20461/200000)⟩,
   ⟨areaIndex (4,7,8),true,(99309/1000000)⟩, ⟨areaIndex (3,8,9),true,(73931/500000)⟩, ⟨areaIndex (3,7,8),true,(2589/20000)⟩,
   ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (2,3,4),false,(128591/200000)⟩, ⟨areaIndex (2,4,5),false,(692457/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(291547/1000000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (4,5,9),false,(663959/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 38, 118, 121, 10, 128, 29],⟨areaIndex (1,5,7),true,(351969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 39, 119, 122, 35, 16],⟨areaIndex (2,5,7),true,(76573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 40, 120, 123, 59, 117],⟨areaIndex (3,5,7),false,(631163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 109, 25, 23, 89, 15],⟨areaIndex (2,8,9),false,(590967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[90, 108, 120, 122, 13, 20, 36],⟨areaIndex (0,5,7),true,(79761/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 105, 121, 7, 33, 118, 117],⟨areaIndex (3,4,7),true,(63381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 109, 11, 116, 155, 153, 6],⟨areaIndex (0,1,8),true,(4283/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 110, 12, 117, 135, 6],⟨areaIndex (1,5,8),true,(36051/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 111, 13, 118, 42, 6],⟨areaIndex (2,5,8),true,(31491/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[69, 110, 13, 119, 96, 21],⟨areaIndex (2,8,9),false,(293259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[21, 111, 29, 116, 26, 42],⟨areaIndex (0,5,8),true,(107237/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 114],⟨areaIndex (2,3,5),true,(140431/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(140431/200000)⟩, ⟨areaIndex (0,5,8),true,(107237/1000000)⟩, ⟨areaIndex (2,8,9),false,(293259/500000)⟩,
   ⟨areaIndex (2,5,8),true,(31491/250000)⟩, ⟨areaIndex (1,5,8),true,(36051/250000)⟩, ⟨areaIndex (0,1,8),true,(4283/40000)⟩,
   ⟨areaIndex (3,4,7),true,(63381/500000)⟩, ⟨areaIndex (0,5,7),true,(79761/250000)⟩, ⟨areaIndex (2,8,9),false,(590967/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(631163/1000000)⟩, ⟨areaIndex (2,5,7),true,(76573/500000)⟩, ⟨areaIndex (1,5,7),true,(351969/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[149, 1, 118],⟨areaIndex (0,4,5),true,(293237/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 146, 115],⟨areaIndex (0,5,9),true,(126261/250000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 147, 114],⟨areaIndex (0,8,9),true,(331459/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 142, 136],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩,
   .regular ⟨.polynomial 32,[86, 8, 122],⟨areaIndex (1,4,5),true,(331347/1000000)⟩⟩, .regular ⟨.polynomial 33,[138, 135, 11],⟨areaIndex (2,3,4),true,(156381/500000)⟩⟩,
   .regular ⟨.polynomial 46,[38, 9, 124],⟨areaIndex (2,4,5),true,(357903/1000000)⟩⟩, .regular ⟨.polynomial 34,[129, 24, 122],⟨areaIndex (3,5,7),true,(6309/20000)⟩⟩,
   .regular ⟨.polynomial 35,[130, 24, 121],⟨areaIndex (3,5,9),true,(166931/500000)⟩⟩, .regular ⟨.polynomial 36,[127, 24, 124],⟨areaIndex (4,5,7),true,(285309/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 140, 143, 3, 29],⟨areaIndex (2,5,7),true,(153331/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 124, 9, 129, 34],⟨areaIndex (0,5,8),true,(55907/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(55907/500000)⟩, ⟨areaIndex (2,5,7),true,(153331/1000000)⟩, ⟨areaIndex (4,5,7),true,(285309/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(166931/500000)⟩, ⟨areaIndex (3,5,7),true,(6309/20000)⟩, ⟨areaIndex (2,4,5),true,(357903/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(156381/500000)⟩, ⟨areaIndex (1,4,5),true,(331347/1000000)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩,
   ⟨areaIndex (0,8,9),true,(331459/1000000)⟩, ⟨areaIndex (0,5,9),true,(126261/250000)⟩, ⟨areaIndex (0,4,5),true,(293237/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[12, 127, 1, 134, 21],⟨areaIndex (2,5,8),true,(126053/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 3, 153, 143, 35, 19, 82],⟨areaIndex (1,4,7),true,(25227/125000)⟩⟩,
   .regular ⟨.polynomial 39,[170, 132, 14, 163, 35, 139, 124],⟨areaIndex (2,4,8),true,(140309/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 164, 13, 140, 44, 133, 125],⟨areaIndex (4,8,9),true,(23779/200000)⟩⟩,
   .regular ⟨.polynomial 41,[177, 130, 155, 14, 28, 7, 119],⟨areaIndex (0,3,7),true,(10417/100000)⟩⟩, .regular ⟨.polynomial 42,[0, 162, 137],⟨areaIndex (0,3,9),true,(29017/100000)⟩⟩,
   .regular ⟨.polynomial 43,[167, 6, 136],⟨areaIndex (0,4,5),true,(148907/500000)⟩⟩, .regular ⟨.polynomial 44,[4, 6, 137],⟨areaIndex (2,4,5),true,(179681/500000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 148, 134],⟨areaIndex (2,5,9),true,(339331/1000000)⟩⟩, .regular ⟨.polynomial 45,[139, 5, 134],⟨areaIndex (4,5,9),true,(60979/200000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,5,9),false,(139021/200000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(660669/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(660669/1000000)⟩, ⟨areaIndex (2,5,9),false,(139021/200000)⟩, ⟨areaIndex (4,5,9),true,(60979/200000)⟩,
   ⟨areaIndex (2,5,9),true,(339331/1000000)⟩, ⟨areaIndex (2,4,5),true,(179681/500000)⟩, ⟨areaIndex (0,4,5),true,(148907/500000)⟩,
   ⟨areaIndex (0,3,9),true,(29017/100000)⟩, ⟨areaIndex (0,3,7),true,(10417/100000)⟩, ⟨areaIndex (4,8,9),true,(23779/200000)⟩,
   ⟨areaIndex (2,4,8),true,(140309/1000000)⟩, ⟨areaIndex (1,4,7),true,(25227/125000)⟩, ⟨areaIndex (2,5,8),true,(126053/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (0,2,5),true,(148907/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(320319/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[136, 147, 172, 10, 189, 23, 169],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[136, 146, 16, 177, 11, 34, 20],⟨areaIndex (3,7,8),true,(33699/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[137, 147, 17, 178, 11, 153, 20],⟨areaIndex (3,8,9),true,(74631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[137, 163, 169, 2, 112, 15, 155],⟨areaIndex (4,7,8),true,(24873/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[136, 149, 35, 113, 3, 161, 20],⟨areaIndex (2,7,8),true,(25679/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[136, 148, 168, 18, 37, 181, 29],⟨areaIndex (0,7,8),true,(150093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 39, 163, 166, 195, 194, 193],⟨areaIndex (0,1,7),true,(22067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 40, 164, 167, 9, 174, 29],⟨areaIndex (1,5,7),true,(22157/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 41, 165, 168, 35, 15],⟨areaIndex (2,5,7),true,(77049/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(77049/500000)⟩, ⟨areaIndex (1,5,7),true,(22157/62500)⟩, ⟨areaIndex (0,1,7),true,(22067/200000)⟩,
   ⟨areaIndex (0,7,8),true,(150093/1000000)⟩, ⟨areaIndex (2,7,8),true,(25679/250000)⟩, ⟨areaIndex (4,7,8),true,(24873/250000)⟩,
   ⟨areaIndex (3,8,9),true,(74631/500000)⟩, ⟨areaIndex (3,7,8),true,(33699/250000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(320319/500000)⟩, ⟨areaIndex (0,2,5),true,(148907/500000)⟩, ⟨areaIndex (1,2,5),true,(75893/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 42, 166, 169, 105, 163],⟨areaIndex (3,5,7),false,(315083/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[135, 153, 165, 167, 11, 18, 35],⟨areaIndex (0,5,7),true,(82259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[40, 150, 166, 6, 32, 163, 162],⟨areaIndex (3,4,7),true,(63923/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 154, 10, 161, 200, 198, 5],⟨areaIndex (0,1,8),true,(53553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 155, 11, 162, 180, 5],⟨areaIndex (1,5,8),true,(144807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 156, 12, 163, 41, 5],⟨areaIndex (2,5,8),true,(25273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[114, 155, 12, 164, 141, 19],⟨areaIndex (2,8,9),false,(29143/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[19, 156, 27, 161, 24, 41],⟨areaIndex (0,5,8),true,(22603/200000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 159],⟨areaIndex (2,3,5),true,(351283/500000)⟩⟩, .regular ⟨.polynomial 28,[194, 1, 163],⟨areaIndex (0,4,5),true,(59803/200000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 191, 160],⟨areaIndex (0,5,9),true,(128759/250000)⟩⟩, .regular ⟨.polynomial 30,[14, 192, 159],⟨areaIndex (0,8,9),true,(336093/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(336093/1000000)⟩, ⟨areaIndex (0,5,9),true,(128759/250000)⟩, ⟨areaIndex (0,4,5),true,(59803/200000)⟩,
   ⟨areaIndex (2,3,5),true,(351283/500000)⟩, ⟨areaIndex (0,5,8),true,(22603/200000)⟩, ⟨areaIndex (2,8,9),false,(29143/50000)⟩,
   ⟨areaIndex (2,5,8),true,(25273/200000)⟩, ⟨areaIndex (1,5,8),true,(144807/1000000)⟩, ⟨areaIndex (0,1,8),true,(53553/500000)⟩,
   ⟨areaIndex (3,4,7),true,(63923/500000)⟩, ⟨areaIndex (0,5,7),true,(82259/250000)⟩, ⟨areaIndex (3,5,7),false,(315083/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 31,[20, 187, 181],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 32,[131, 8, 167],⟨areaIndex (1,4,5),true,(6639/20000)⟩⟩,
   .regular ⟨.polynomial 33,[183, 180, 11],⟨areaIndex (2,3,4),true,(156923/500000)⟩⟩, .regular ⟨.polynomial 46,[36, 9, 169],⟨areaIndex (2,4,5),true,(179837/500000)⟩⟩,
   .regular ⟨.polynomial 34,[174, 23, 167],⟨areaIndex (3,5,7),true,(80199/250000)⟩⟩, .regular ⟨.polynomial 35,[175, 23, 166],⟨areaIndex (3,5,9),true,(167631/500000)⟩⟩,
   .regular ⟨.polynomial 36,[172, 23, 169],⟨areaIndex (4,5,7),true,(71373/250000)⟩⟩, .regular ⟨.polynomial 2,[10, 185, 188, 3, 28],⟨areaIndex (2,5,7),true,(154203/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 169, 9, 174, 32],⟨areaIndex (0,5,8),true,(114591/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 172, 1, 179, 20],⟨areaIndex (2,5,8),true,(63221/500000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 3, 198, 188, 33, 19, 127],⟨areaIndex (1,4,7),true,(202699/1000000)⟩⟩, .regular ⟨.polynomial 39,[215, 177, 14, 208, 33, 184, 169],⟨areaIndex (2,4,8),true,(28203/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(28203/200000)⟩, ⟨areaIndex (1,4,7),true,(202699/1000000)⟩, ⟨areaIndex (2,5,8),true,(63221/500000)⟩,
   ⟨areaIndex (0,5,8),true,(114591/1000000)⟩, ⟨areaIndex (2,5,7),true,(154203/1000000)⟩, ⟨areaIndex (4,5,7),true,(71373/250000)⟩,
   ⟨areaIndex (3,5,9),true,(167631/500000)⟩, ⟨areaIndex (3,5,7),true,(80199/250000)⟩, ⟨areaIndex (2,4,5),true,(179837/500000)⟩,
   ⟨areaIndex (2,3,4),true,(156923/500000)⟩, ⟨areaIndex (1,4,5),true,(6639/20000)⟩, ⟨areaIndex (1,2,3),true,(303879/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[6, 209, 13, 185, 42, 178, 170],⟨areaIndex (4,8,9),true,(120507/1000000)⟩⟩, .regular ⟨.polynomial 41,[222, 175, 200, 14, 27, 7, 164],⟨areaIndex (0,3,7),true,(26331/250000)⟩⟩,
   .regular ⟨.polynomial 42,[0, 207, 182],⟨areaIndex (0,3,9),true,(72831/250000)⟩⟩, .regular ⟨.polynomial 43,[212, 6, 181],⟨areaIndex (0,4,5),true,(300591/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 6, 182],⟨areaIndex (2,4,5),true,(360457/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 193, 179],⟨areaIndex (2,5,9),true,(340203/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[184, 5, 179],⟨areaIndex (4,5,9),true,(306507/1000000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,5,9),false,(693493/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(659797/1000000)⟩⟩, .regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6],⟨areaIndex (0,2,5),true,(300591/1000000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(639543/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(639543/1000000)⟩, ⟨areaIndex (0,2,5),true,(300591/1000000)⟩, ⟨areaIndex (1,2,5),true,(303879/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(659797/1000000)⟩, ⟨areaIndex (2,5,9),false,(693493/1000000)⟩, ⟨areaIndex (4,5,9),true,(306507/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(340203/1000000)⟩, ⟨areaIndex (2,4,5),true,(360457/1000000)⟩, ⟨areaIndex (0,4,5),true,(300591/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(72831/250000)⟩, ⟨areaIndex (0,3,7),true,(26331/250000)⟩, ⟨areaIndex (4,8,9),true,(120507/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[181, 192, 217, 10, 234, 23, 214],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[181, 191, 16, 222, 11, 34, 20],⟨areaIndex (3,7,8),true,(34141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[182, 192, 17, 223, 11, 198, 20],⟨areaIndex (3,8,9),true,(14959/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[182, 208, 214, 2, 157, 15, 200],⟨areaIndex (4,7,8),true,(99587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[181, 194, 35, 158, 3, 206, 20],⟨areaIndex (2,7,8),true,(5141/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[181, 193, 213, 18, 37, 226, 29],⟨areaIndex (0,7,8),true,(6057/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 39, 208, 211, 240, 239, 238],⟨areaIndex (0,1,7),true,(22073/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 40, 209, 212, 9, 219, 29],⟨areaIndex (1,5,7),true,(44363/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 41, 210, 213, 35, 15],⟨areaIndex (2,5,7),true,(7729/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 42, 211, 214, 150, 208],⟨areaIndex (3,5,7),false,(157423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[180, 198, 210, 212, 11, 18, 35],⟨areaIndex (0,5,7),true,(3329/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[40, 195, 211, 6, 32, 208, 207],⟨areaIndex (3,4,7),true,(128237/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(128237/1000000)⟩, ⟨areaIndex (0,5,7),true,(3329/10000)⟩, ⟨areaIndex (3,5,7),false,(157423/250000)⟩,
   ⟨areaIndex (2,5,7),true,(7729/50000)⟩, ⟨areaIndex (1,5,7),true,(44363/125000)⟩, ⟨areaIndex (0,1,7),true,(22073/200000)⟩,
   ⟨areaIndex (0,7,8),true,(6057/40000)⟩, ⟨areaIndex (2,7,8),true,(5141/50000)⟩, ⟨areaIndex (4,7,8),true,(99587/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(14959/100000)⟩, ⟨areaIndex (3,7,8),true,(34141/250000)⟩, ⟨areaIndex (1,2,7),true,(23583/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 199, 10, 206, 245, 243, 5],⟨areaIndex (0,1,8),true,(107121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 200, 11, 207, 225, 5],⟨areaIndex (1,5,8),true,(72487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 201, 12, 208, 41, 5],⟨areaIndex (2,5,8),true,(1978/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[159, 200, 12, 209, 186, 19],⟨areaIndex (2,8,9),false,(581629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[19, 201, 27, 206, 24, 41],⟨areaIndex (0,5,8),true,(28741/250000)⟩⟩, .regular ⟨.polynomial 27,[12, 204],⟨areaIndex (2,3,5),true,(70267/100000)⟩⟩,
   .regular ⟨.polynomial 28,[239, 1, 208],⟨areaIndex (0,4,5),true,(75241/250000)⟩⟩, .regular ⟨.polynomial 29,[8, 236, 205],⟨areaIndex (0,5,9),true,(5189/10000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 237, 204],⟨areaIndex (0,8,9),true,(13497/40000)⟩⟩, .regular ⟨.polynomial 31,[20, 232, 226],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩,
   .regular ⟨.polynomial 32,[176, 8, 212],⟨areaIndex (1,4,5),true,(332117/1000000)⟩⟩, .regular ⟨.polynomial 33,[228, 225, 11],⟨areaIndex (2,3,4),true,(314237/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(314237/1000000)⟩, ⟨areaIndex (1,4,5),true,(332117/1000000)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩,
   ⟨areaIndex (0,8,9),true,(13497/40000)⟩, ⟨areaIndex (0,5,9),true,(5189/10000)⟩, ⟨areaIndex (0,4,5),true,(75241/250000)⟩,
   ⟨areaIndex (2,3,5),true,(70267/100000)⟩, ⟨areaIndex (0,5,8),true,(28741/250000)⟩, ⟨areaIndex (2,8,9),false,(581629/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(1978/15625)⟩, ⟨areaIndex (1,5,8),true,(72487/500000)⟩, ⟨areaIndex (0,1,8),true,(107121/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 46,[36, 9, 214],⟨areaIndex (2,4,5),true,(360607/1000000)⟩⟩, .regular ⟨.polynomial 34,[219, 23, 212],⟨areaIndex (3,5,7),true,(80641/250000)⟩⟩,
   .regular ⟨.polynomial 35,[220, 23, 211],⟨areaIndex (3,5,9),true,(33559/100000)⟩⟩, .regular ⟨.polynomial 36,[217, 23, 214],⟨areaIndex (4,5,7),true,(285587/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 230, 233, 3, 28],⟨areaIndex (2,5,7),true,(154617/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 214, 9, 219, 32],⟨areaIndex (0,5,8),true,(115561/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 217, 1, 224, 20],⟨areaIndex (2,5,8),true,(126613/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 3, 243, 233, 33, 19, 172],⟨areaIndex (1,4,7),true,(202917/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[260, 222, 14, 253, 33, 229, 214],⟨areaIndex (2,4,8),true,(141319/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 254, 13, 230, 42, 223, 215],⟨areaIndex (4,8,9),true,(7567/62500)⟩⟩,
   .regular ⟨.polynomial 41,[267, 220, 245, 14, 27, 7, 209],⟨areaIndex (0,3,7),true,(105747/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 221, 237, 8, 240, 40, 39],⟨areaIndex (3,4,7),true,(128247/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(128247/1000000)⟩, ⟨areaIndex (0,3,7),true,(105747/1000000)⟩, ⟨areaIndex (4,8,9),true,(7567/62500)⟩,
   ⟨areaIndex (2,4,8),true,(141319/1000000)⟩, ⟨areaIndex (1,4,7),true,(202917/1000000)⟩, ⟨areaIndex (2,5,8),true,(126613/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(115561/1000000)⟩, ⟨areaIndex (2,5,7),true,(154617/1000000)⟩, ⟨areaIndex (4,5,7),true,(285587/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(33559/100000)⟩, ⟨areaIndex (3,5,7),true,(80641/250000)⟩, ⟨areaIndex (2,4,5),true,(360607/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 42,[1, 253, 228],⟨areaIndex (0,3,9),true,(291747/1000000)⟩⟩, .regular ⟨.polynomial 43,[258, 7, 227],⟨areaIndex (0,4,5),true,(301561/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[243, 240, 2],⟨areaIndex (2,3,4),true,(314247/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 8, 229],⟨areaIndex (2,4,5),true,(90233/250000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 240, 226],⟨areaIndex (2,5,9),true,(340617/1000000)⟩⟩, .regular ⟨.polynomial 45,[231, 7, 226],⟨areaIndex (4,5,9),true,(4798/15625)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,5,9),false,(10827/15625)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(659383/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[22],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (0,2,5),true,(301561/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(159767/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[228, 239, 264, 12, 281, 25, 261],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (2,3,4),false,(159767/250000)⟩, ⟨areaIndex (0,2,5),true,(301561/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(60783/200000)⟩, ⟨areaIndex (4,5,9),false,(659383/1000000)⟩, ⟨areaIndex (2,5,9),false,(10827/15625)⟩,
   ⟨areaIndex (4,5,9),true,(4798/15625)⟩, ⟨areaIndex (2,5,9),true,(340617/1000000)⟩, ⟨areaIndex (2,4,5),true,(90233/250000)⟩,
   ⟨areaIndex (2,3,4),true,(314247/1000000)⟩, ⟨areaIndex (0,4,5),true,(301561/1000000)⟩, ⟨areaIndex (0,3,9),true,(291747/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[228, 238, 18, 269, 13, 12, 22],⟨areaIndex (3,7,8),true,(68593/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[229, 239, 19, 270, 12, 245, 22],⟨areaIndex (3,8,9),true,(149687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[229, 255, 261, 2, 204, 17, 247],⟨areaIndex (4,7,8),true,(24907/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[228, 241, 37, 205, 3, 253, 22],⟨areaIndex (2,7,8),true,(25717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[228, 240, 260, 20, 39, 273, 31],⟨areaIndex (0,7,8),true,(759/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 17, 255, 258, 287, 286, 285],⟨areaIndex (0,1,7),true,(55189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 18, 256, 259, 9, 266, 31],⟨areaIndex (1,5,7),true,(22187/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 19, 257, 260, 37, 15],⟨areaIndex (2,5,7),true,(7739/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 20, 258, 261, 197, 255],⟨areaIndex (3,5,7),false,(125897/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[227, 245, 257, 259, 11, 19, 37],⟨areaIndex (0,5,7),true,(167153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[42, 242, 258, 6, 19, 255, 254],⟨areaIndex (3,4,7),true,(16047/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 246, 10, 253, 292, 290, 5],⟨areaIndex (0,1,8),true,(13391/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(13391/125000)⟩, ⟨areaIndex (3,4,7),true,(16047/125000)⟩, ⟨areaIndex (0,5,7),true,(167153/500000)⟩,
   ⟨areaIndex (3,5,7),false,(125897/200000)⟩, ⟨areaIndex (2,5,7),true,(7739/50000)⟩, ⟨areaIndex (1,5,7),true,(22187/62500)⟩,
   ⟨areaIndex (0,1,7),true,(55189/500000)⟩, ⟨areaIndex (0,7,8),true,(759/5000)⟩, ⟨areaIndex (2,7,8),true,(25717/250000)⟩,
   ⟨areaIndex (4,7,8),true,(24907/250000)⟩, ⟨areaIndex (3,8,9),true,(149687/1000000)⟩, ⟨areaIndex (3,7,8),true,(68593/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 247, 11, 254, 272, 5],⟨areaIndex (1,5,8),true,(29007/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 248, 12, 255, 43, 5],⟨areaIndex (2,5,8),true,(126679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[18, 247, 28, 252, 24, 42],⟨areaIndex (0,5,8),true,(57859/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 250],⟨areaIndex (2,3,5),true,(351359/500000)⟩⟩,
   .regular ⟨.polynomial 28,[285, 1, 254],⟨areaIndex (0,4,5),true,(150859/500000)⟩⟩, .regular ⟨.polynomial 29,[7, 282, 251],⟨areaIndex (0,5,9),true,(260153/500000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 283, 250],⟨areaIndex (0,8,9),true,(1689/5000)⟩⟩, .regular ⟨.polynomial 31,[19, 278, 272],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[222, 7, 258],⟨areaIndex (1,4,5),true,(166089/500000)⟩⟩, .regular ⟨.polynomial 33,[274, 271, 10],⟨areaIndex (2,3,4),true,(39297/125000)⟩⟩,
   .regular ⟨.polynomial 46,[37, 8, 260],⟨areaIndex (2,4,5),true,(180499/500000)⟩⟩, .regular ⟨.polynomial 34,[265, 22, 258],⟨areaIndex (3,5,7),true,(161593/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(161593/500000)⟩, ⟨areaIndex (2,4,5),true,(180499/500000)⟩, ⟨areaIndex (2,3,4),true,(39297/125000)⟩,
   ⟨areaIndex (1,4,5),true,(166089/500000)⟩, ⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,8,9),true,(1689/5000)⟩,
   ⟨areaIndex (0,5,9),true,(260153/500000)⟩, ⟨areaIndex (0,4,5),true,(150859/500000)⟩, ⟨areaIndex (2,3,5),true,(351359/500000)⟩,
   ⟨areaIndex (0,5,8),true,(57859/500000)⟩, ⟨areaIndex (2,5,8),true,(126679/1000000)⟩, ⟨areaIndex (1,5,8),true,(29007/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 35,[266, 22, 257],⟨areaIndex (3,5,9),true,(335687/1000000)⟩⟩, .regular ⟨.polynomial 36,[263, 22, 260],⟨areaIndex (4,5,7),true,(71407/250000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 276, 279, 3, 27],⟨areaIndex (2,5,7),true,(38699/250000)⟩⟩, .regular ⟨.polynomial 37,[10, 260, 9, 265, 31],⟨areaIndex (0,5,8),true,(115939/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 263, 1, 270, 19],⟨areaIndex (2,5,8),true,(3959/31250)⟩⟩, .regular ⟨.polynomial 47,[3, 281, 263, 7, 35, 282, 218],⟨areaIndex (4,7,9),true,(93007/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 4, 290, 280, 33, 19, 219],⟨areaIndex (1,4,7),true,(25373/125000)⟩⟩, .regular ⟨.polynomial 39,[307, 269, 15, 300, 33, 276, 261],⟨areaIndex (2,4,8),true,(141427/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 301, 14, 277, 43, 270, 262],⟨areaIndex (4,8,9),true,(30319/250000)⟩⟩, .regular ⟨.polynomial 41,[314, 267, 292, 15, 27, 8, 256],⟨areaIndex (0,3,7),true,(1059/10000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 268, 284, 9, 287, 40, 39],⟨areaIndex (3,4,7),true,(6423/50000)⟩⟩, .regular ⟨.polynomial 42,[1, 300, 275],⟨areaIndex (0,3,9),true,(2919/10000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(2919/10000)⟩, ⟨areaIndex (3,4,7),true,(6423/50000)⟩, ⟨areaIndex (0,3,7),true,(1059/10000)⟩,
   ⟨areaIndex (4,8,9),true,(30319/250000)⟩, ⟨areaIndex (2,4,8),true,(141427/1000000)⟩, ⟨areaIndex (1,4,7),true,(25373/125000)⟩,
   ⟨areaIndex (4,7,9),true,(93007/1000000)⟩, ⟨areaIndex (2,5,8),true,(3959/31250)⟩, ⟨areaIndex (0,5,8),true,(115939/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(38699/250000)⟩, ⟨areaIndex (4,5,7),true,(71407/250000)⟩, ⟨areaIndex (3,5,9),true,(335687/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 43,[305, 8, 274],⟨areaIndex (0,4,5),true,(301939/1000000)⟩⟩, .regular ⟨.polynomial 18,[290, 287, 2],⟨areaIndex (2,3,4),true,(15723/50000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 9, 276],⟨areaIndex (2,4,5),true,(72223/200000)⟩⟩, .regular ⟨.polynomial 48,[289, 287, 9],⟨areaIndex (2,4,9),true,(279007/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 288, 274],⟨areaIndex (2,5,9),true,(85199/250000)⟩⟩, .regular ⟨.polynomial 45,[279, 8, 274],⟨areaIndex (4,5,9),true,(76819/250000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,5,9),false,(173181/250000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(164801/250000)⟩⟩,
   .regular ⟨.polynomial 23,[24],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (0,2,5),true,(301939/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8],⟨areaIndex (2,4,5),false,(34277/50000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (2,3,4),false,(127777/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(127777/200000)⟩, ⟨areaIndex (2,4,5),false,(34277/50000)⟩, ⟨areaIndex (0,2,5),true,(301939/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(303919/1000000)⟩, ⟨areaIndex (4,5,9),false,(164801/250000)⟩, ⟨areaIndex (2,5,9),false,(173181/250000)⟩,
   ⟨areaIndex (4,5,9),true,(76819/250000)⟩, ⟨areaIndex (2,5,9),true,(85199/250000)⟩, ⟨areaIndex (2,4,9),true,(279007/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(72223/200000)⟩, ⟨areaIndex (2,3,4),true,(15723/50000)⟩, ⟨areaIndex (0,4,5),true,(301939/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[277, 288, 313, 14, 330, 28, 310],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[277, 287, 21, 318, 15, 14, 25],⟨areaIndex (3,7,8),true,(137421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[278, 288, 22, 319, 14, 294, 25],⟨areaIndex (3,8,9),true,(149719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[278, 304, 310, 2, 253, 19, 296],⟨areaIndex (4,7,8),true,(49821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[277, 290, 39, 254, 3, 302, 25],⟨areaIndex (2,7,8),true,(12861/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[277, 23, 309, 22, 41, 322, 34],⟨areaIndex (0,7,8),true,(151907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 19, 304, 307, 336, 335, 334],⟨areaIndex (0,1,7),true,(110383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 20, 305, 308, 10, 315, 34],⟨areaIndex (1,5,7),true,(177509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 21, 306, 309, 40, 17],⟨areaIndex (2,5,7),true,(77429/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 22, 307, 310, 246, 304],⟨areaIndex (3,5,7),false,(314703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[276, 28, 306, 308, 12, 21, 40],⟨areaIndex (0,5,7),true,(334839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 294, 9, 301, 340, 338, 4],⟨areaIndex (0,1,8),true,(10713/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(10713/100000)⟩, ⟨areaIndex (0,5,7),true,(334839/1000000)⟩, ⟨areaIndex (3,5,7),false,(314703/500000)⟩,
   ⟨areaIndex (2,5,7),true,(77429/500000)⟩, ⟨areaIndex (1,5,7),true,(177509/500000)⟩, ⟨areaIndex (0,1,7),true,(110383/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(151907/1000000)⟩, ⟨areaIndex (2,7,8),true,(12861/125000)⟩, ⟨areaIndex (4,7,8),true,(49821/500000)⟩,
   ⟨areaIndex (3,8,9),true,(149719/1000000)⟩, ⟨areaIndex (3,7,8),true,(137421/1000000)⟩, ⟨areaIndex (1,2,7),true,(737/6250)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 295, 10, 302, 320, 4],⟨areaIndex (1,5,8),true,(145057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 296, 11, 303, 45, 4],⟨areaIndex (2,5,8),true,(63357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[18, 295, 29, 300, 25, 44],⟨areaIndex (0,5,8),true,(116001/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 298],⟨areaIndex (2,3,5),true,(351369/500000)⟩⟩,
   .regular ⟨.polynomial 28,[333, 1, 302],⟨areaIndex (0,4,5),true,(302001/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 330, 299],⟨areaIndex (0,5,9),true,(520839/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 331, 298],⟨areaIndex (0,8,9),true,(337907/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 326, 320],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 32,[270, 7, 306],⟨areaIndex (1,4,5),true,(1661/5000)⟩⟩, .regular ⟨.polynomial 46,[37, 7, 307],⟨areaIndex (2,4,5),true,(361141/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[312, 20, 305],⟨areaIndex (3,5,7),true,(323421/1000000)⟩⟩, .regular ⟨.polynomial 35,[313, 20, 304],⟨areaIndex (3,5,9),true,(335719/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(335719/1000000)⟩, ⟨areaIndex (3,5,7),true,(323421/1000000)⟩, ⟨areaIndex (2,4,5),true,(361141/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(1661/5000)⟩, ⟨areaIndex (1,2,3),true,(3799/12500)⟩, ⟨areaIndex (0,8,9),true,(337907/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(520839/1000000)⟩, ⟨areaIndex (0,4,5),true,(302001/1000000)⟩, ⟨areaIndex (2,3,5),true,(351369/500000)⟩,
   ⟨areaIndex (0,5,8),true,(116001/1000000)⟩, ⟨areaIndex (2,5,8),true,(63357/500000)⟩, ⟨areaIndex (1,5,8),true,(145057/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[310, 20, 307],⟨areaIndex (4,5,7),true,(142821/500000)⟩⟩, .regular ⟨.polynomial 2,[9, 323, 326, 3, 25],⟨areaIndex (2,5,7),true,(9679/62500)⟩⟩,
   .regular ⟨.polynomial 37,[9, 307, 8, 312, 30],⟨areaIndex (0,5,8),true,(23217/200000)⟩⟩, .regular ⟨.polynomial 38,[11, 310, 1, 317, 17],⟨areaIndex (2,5,8),true,(126717/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[3, 328, 310, 38, 34, 329, 265],⟨areaIndex (4,7,9),true,(46519/500000)⟩⟩, .regular ⟨.polynomial 49,[319, 37, 310, 39, 5, 45, 30],⟨areaIndex (3,8,9),true,(18721/125000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 5, 338, 328, 33, 43, 267],⟨areaIndex (1,4,7),true,(203017/1000000)⟩⟩, .regular ⟨.polynomial 39,[355, 317, 15, 348, 33, 324, 309],⟨areaIndex (2,4,8),true,(141469/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 349, 14, 325, 44, 318, 310],⟨areaIndex (4,8,9),true,(15169/125000)⟩⟩, .regular ⟨.polynomial 41,[362, 315, 340, 15, 26, 9, 304],⟨areaIndex (0,3,7),true,(105957/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 316, 332, 10, 335, 40, 39],⟨areaIndex (3,4,7),true,(6427/50000)⟩⟩, .regular ⟨.polynomial 42,[1, 348, 323],⟨areaIndex (0,3,9),true,(291957/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(291957/1000000)⟩, ⟨areaIndex (3,4,7),true,(6427/50000)⟩, ⟨areaIndex (0,3,7),true,(105957/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(15169/125000)⟩, ⟨areaIndex (2,4,8),true,(141469/1000000)⟩, ⟨areaIndex (1,4,7),true,(203017/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(18721/125000)⟩, ⟨areaIndex (4,7,9),true,(46519/500000)⟩, ⟨areaIndex (2,5,8),true,(126717/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(23217/200000)⟩, ⟨areaIndex (2,5,7),true,(9679/62500)⟩, ⟨areaIndex (4,5,7),true,(142821/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[353, 9, 322],⟨areaIndex (0,4,5),true,(60417/200000)⟩⟩, .regular ⟨.polynomial 18,[338, 335, 2],⟨areaIndex (2,3,4),true,(15727/50000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 10, 324],⟨areaIndex (2,4,5),true,(180593/500000)⟩⟩, .regular ⟨.polynomial 48,[337, 335, 10],⟨areaIndex (2,4,9),true,(139519/500000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 336, 322],⟨areaIndex (2,5,9),true,(5326/15625)⟩⟩, .regular ⟨.polynomial 20,[331, 11, 322],⟨areaIndex (3,5,9),true,(41971/125000)⟩⟩,
   .regular ⟨.polynomial 45,[328, 9, 323],⟨areaIndex (4,5,9),true,(38419/125000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,5,9),false,(86581/125000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(10299/15625)⟩⟩, .regular ⟨.polynomial 23,[25],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 24,[9],⟨areaIndex (0,2,5),true,(60417/200000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (2,4,5),false,(34273/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(34273/50000)⟩, ⟨areaIndex (0,2,5),true,(60417/200000)⟩, ⟨areaIndex (1,2,5),true,(3799/12500)⟩,
   ⟨areaIndex (4,5,9),false,(10299/15625)⟩, ⟨areaIndex (2,5,9),false,(86581/125000)⟩, ⟨areaIndex (4,5,9),true,(38419/125000)⟩,
   ⟨areaIndex (3,5,9),true,(41971/125000)⟩, ⟨areaIndex (2,5,9),true,(5326/15625)⟩, ⟨areaIndex (2,4,9),true,(139519/500000)⟩,
   ⟨areaIndex (2,4,5),true,(180593/500000)⟩, ⟨areaIndex (2,3,4),true,(15727/50000)⟩, ⟨areaIndex (0,4,5),true,(60417/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[9],⟨areaIndex (2,3,4),false,(319407/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[325, 335, 22, 366, 15, 14, 26],⟨areaIndex (3,7,8),true,(137509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[325, 351, 357, 49, 300, 18, 343],⟨areaIndex (4,7,8),true,(1557/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[324, 337, 38, 301, 50, 349, 25],⟨areaIndex (2,7,8),true,(6431/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[324, 23, 356, 21, 40, 369, 33],⟨areaIndex (0,7,8),true,(151943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 18, 351, 354, 383, 382, 381],⟨areaIndex (0,1,7),true,(22077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 19, 352, 355, 8, 362, 33],⟨areaIndex (1,5,7),true,(88757/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 20, 353, 356, 39, 16],⟨areaIndex (2,5,7),true,(19361/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 21, 354, 357, 293, 351],⟨areaIndex (3,5,7),false,(1007/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[323, 28, 353, 355, 10, 20, 39],⟨areaIndex (0,5,7),true,(335043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 341, 8, 348, 387, 385, 4],⟨areaIndex (0,1,8),true,(107131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 342, 9, 349, 367, 4],⟨areaIndex (1,5,8),true,(72533/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(72533/500000)⟩, ⟨areaIndex (0,1,8),true,(107131/1000000)⟩, ⟨areaIndex (0,5,7),true,(335043/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(1007/1600)⟩, ⟨areaIndex (2,5,7),true,(19361/125000)⟩, ⟨areaIndex (1,5,7),true,(88757/250000)⟩,
   ⟨areaIndex (0,1,7),true,(22077/200000)⟩, ⟨areaIndex (0,7,8),true,(151943/1000000)⟩, ⟨areaIndex (2,7,8),true,(6431/62500)⟩,
   ⟨areaIndex (4,7,8),true,(1557/15625)⟩, ⟨areaIndex (3,7,8),true,(137509/1000000)⟩, ⟨areaIndex (2,3,4),false,(319407/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 343, 10, 350, 44, 4],⟨areaIndex (2,5,8),true,(126727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[16, 342, 28, 347, 24, 43],⟨areaIndex (0,5,8),true,(116109/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 345],⟨areaIndex (2,3,5),true,(351373/500000)⟩⟩, .regular ⟨.polynomial 28,[380, 1, 349],⟨areaIndex (0,4,5),true,(302109/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 377, 346],⟨areaIndex (0,5,9),true,(521043/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 378, 345],⟨areaIndex (0,8,9),true,(337943/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[34, 5, 352],⟨areaIndex (2,4,5),true,(90299/250000)⟩⟩, .regular ⟨.polynomial 34,[357, 17, 350],⟨areaIndex (3,5,7),true,(323509/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[354, 17, 351],⟨areaIndex (4,5,7),true,(17853/62500)⟩⟩, .regular ⟨.polynomial 2,[6, 367, 370, 2, 20],⟨areaIndex (2,5,7),true,(154891/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 351, 5, 356, 25],⟨areaIndex (0,5,8),true,(116141/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 354, 1, 361, 14],⟨areaIndex (2,5,8),true,(126729/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(126729/1000000)⟩, ⟨areaIndex (0,5,8),true,(116141/1000000)⟩, ⟨areaIndex (2,5,7),true,(154891/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(17853/62500)⟩, ⟨areaIndex (3,5,7),true,(323509/1000000)⟩, ⟨areaIndex (2,4,5),true,(90299/250000)⟩,
   ⟨areaIndex (0,8,9),true,(337943/1000000)⟩, ⟨areaIndex (0,5,9),true,(521043/1000000)⟩, ⟨areaIndex (0,4,5),true,(302109/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(351373/500000)⟩, ⟨areaIndex (0,5,8),true,(116109/1000000)⟩, ⟨areaIndex (2,5,8),true,(126727/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 47,[3, 372, 354, 34, 29, 373, 309],⟨areaIndex (4,7,9),true,(18611/200000)⟩⟩, .regular ⟨.polynomial 49,[363, 33, 354, 35, 31, 41, 25],⟨areaIndex (3,8,9),true,(149831/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[54, 5, 382, 372, 28, 39, 311],⟨areaIndex (1,4,7),true,(101523/500000)⟩⟩, .regular ⟨.polynomial 39,[399, 361, 12, 392, 28, 368, 353],⟨areaIndex (2,4,8),true,(28297/200000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 393, 11, 369, 40, 362, 354],⟨areaIndex (4,8,9),true,(15173/125000)⟩⟩, .regular ⟨.polynomial 41,[406, 359, 384, 12, 23, 35, 348],⟨areaIndex (0,3,7),true,(105983/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[40, 360, 376, 36, 379, 35, 34],⟨areaIndex (3,4,7),true,(64291/500000)⟩⟩, .regular ⟨.polynomial 42,[1, 392, 367],⟨areaIndex (0,3,9),true,(291983/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[397, 9, 366],⟨areaIndex (0,4,5),true,(302141/1000000)⟩⟩, .regular ⟨.polynomial 18,[382, 379, 2],⟨areaIndex (2,3,4),true,(157291/500000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 10, 368],⟨areaIndex (2,4,5),true,(180607/500000)⟩⟩, .regular ⟨.polynomial 48,[381, 379, 10],⟨areaIndex (2,4,9),true,(55811/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(55811/200000)⟩, ⟨areaIndex (2,4,5),true,(180607/500000)⟩, ⟨areaIndex (2,3,4),true,(157291/500000)⟩,
   ⟨areaIndex (0,4,5),true,(302141/1000000)⟩, ⟨areaIndex (0,3,9),true,(291983/1000000)⟩, ⟨areaIndex (3,4,7),true,(64291/500000)⟩,
   ⟨areaIndex (0,3,7),true,(105983/1000000)⟩, ⟨areaIndex (4,8,9),true,(15173/125000)⟩, ⟨areaIndex (2,4,8),true,(28297/200000)⟩,
   ⟨areaIndex (1,4,7),true,(101523/500000)⟩, ⟨areaIndex (3,8,9),true,(149831/1000000)⟩, ⟨areaIndex (4,7,9),true,(18611/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 19,[14, 380, 366],⟨areaIndex (2,5,9),true,(340891/1000000)⟩⟩, .regular ⟨.polynomial 20,[375, 11, 366],⟨areaIndex (3,5,9),true,(335831/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[372, 9, 367],⟨areaIndex (4,5,9),true,(38423/125000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,5,9),false,(86577/125000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(659109/1000000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (0,2,5),true,(302141/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8],⟨areaIndex (2,4,5),false,(342709/500000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (2,3,4),false,(319393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[368, 378, 21, 409, 14, 13, 24],⟨areaIndex (3,7,8),true,(137547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[368, 394, 400, 92, 343, 17, 386],⟨areaIndex (4,7,8),true,(1993/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[367, 380, 34, 344, 93, 392, 24],⟨areaIndex (2,7,8),true,(102899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[367, 22, 399, 20, 36, 412, 29],⟨areaIndex (0,7,8),true,(3799/25000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(3799/25000)⟩, ⟨areaIndex (2,7,8),true,(102899/1000000)⟩, ⟨areaIndex (4,7,8),true,(1993/20000)⟩,
   ⟨areaIndex (3,7,8),true,(137547/1000000)⟩, ⟨areaIndex (2,3,4),false,(319393/500000)⟩, ⟨areaIndex (2,4,5),false,(342709/500000)⟩,
   ⟨areaIndex (0,2,5),true,(302141/1000000)⟩, ⟨areaIndex (4,5,9),false,(659109/1000000)⟩, ⟨areaIndex (2,5,9),false,(86577/125000)⟩,
   ⟨areaIndex (4,5,9),true,(38423/125000)⟩, ⟨areaIndex (3,5,9),true,(335831/1000000)⟩, ⟨areaIndex (2,5,9),true,(340891/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 17, 394, 397, 33, 13],⟨areaIndex (2,5,7),true,(1549/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 18, 395, 398, 334, 392],⟨areaIndex (3,5,7),false,(629363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[364, 25, 394, 396, 8, 17, 33],⟨areaIndex (0,5,7),true,(335121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 382, 6, 389, 428, 426, 45],⟨areaIndex (0,1,8),true,(26783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 383, 7, 390, 37, 3],⟨areaIndex (2,5,8),true,(126733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 382, 24, 387, 20, 36],⟨areaIndex (0,5,8),true,(2323/20000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 385],⟨areaIndex (2,3,5),true,(702749/1000000)⟩⟩, .regular ⟨.polynomial 28,[420, 1, 389],⟨areaIndex (0,4,5),true,(6043/20000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 417, 386],⟨areaIndex (0,5,9),true,(521121/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 418, 385],⟨areaIndex (0,8,9),true,(8449/25000)⟩⟩,
   .regular ⟨.polynomial 46,[30, 5, 392],⟨areaIndex (2,4,5),true,(180609/500000)⟩⟩, .regular ⟨.polynomial 34,[397, 14, 390],⟨areaIndex (3,5,7),true,(323547/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(323547/1000000)⟩, ⟨areaIndex (2,4,5),true,(180609/500000)⟩, ⟨areaIndex (0,8,9),true,(8449/25000)⟩,
   ⟨areaIndex (0,5,9),true,(521121/1000000)⟩, ⟨areaIndex (0,4,5),true,(6043/20000)⟩, ⟨areaIndex (2,3,5),true,(702749/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(2323/20000)⟩, ⟨areaIndex (2,5,8),true,(126733/1000000)⟩, ⟨areaIndex (0,1,8),true,(26783/250000)⟩,
   ⟨areaIndex (0,5,7),true,(335121/1000000)⟩, ⟨areaIndex (3,5,7),false,(629363/1000000)⟩, ⟨areaIndex (2,5,7),true,(1549/10000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 36,[394, 14, 391],⟨areaIndex (4,5,7),true,(5713/20000)⟩⟩, .regular ⟨.polynomial 2,[6, 407, 410, 2, 17],⟨areaIndex (2,5,7),true,(154901/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 391, 5, 396, 21],⟨areaIndex (0,5,8),true,(116163/1000000)⟩⟩, .regular ⟨.polynomial 47,[2, 411, 393, 29, 24, 412, 348],⟨areaIndex (4,7,9),true,(93063/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[402, 28, 393, 30, 26, 36, 21],⟨areaIndex (3,8,9),true,(149869/1000000)⟩⟩, .regular ⟨.polynomial 12,[93, 4, 421, 411, 67, 34, 350],⟨areaIndex (1,4,7),true,(203061/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[438, 400, 11, 431, 24, 407, 392],⟨areaIndex (2,4,8),true,(35373/250000)⟩⟩, .regular ⟨.polynomial 40,[29, 432, 10, 408, 35, 401, 393],⟨areaIndex (4,8,9),true,(60701/500000)⟩⟩,
   .regular ⟨.polynomial 41,[445, 398, 423, 11, 62, 30, 387],⟨areaIndex (0,3,7),true,(52999/500000)⟩⟩, .regular ⟨.polynomial 14,[35, 399, 415, 31, 418, 30, 29],⟨areaIndex (3,4,7),true,(64303/500000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 431, 406],⟨areaIndex (0,3,9),true,(145999/500000)⟩⟩, .regular ⟨.polynomial 43,[436, 8, 405],⟨areaIndex (0,4,5),true,(302163/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(302163/1000000)⟩, ⟨areaIndex (0,3,9),true,(145999/500000)⟩, ⟨areaIndex (3,4,7),true,(64303/500000)⟩,
   ⟨areaIndex (0,3,7),true,(52999/500000)⟩, ⟨areaIndex (4,8,9),true,(60701/500000)⟩, ⟨areaIndex (2,4,8),true,(35373/250000)⟩,
   ⟨areaIndex (1,4,7),true,(203061/1000000)⟩, ⟨areaIndex (3,8,9),true,(149869/1000000)⟩, ⟨areaIndex (4,7,9),true,(93063/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(116163/1000000)⟩, ⟨areaIndex (2,5,7),true,(154901/1000000)⟩, ⟨areaIndex (4,5,7),true,(5713/20000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 18,[421, 418, 2],⟨areaIndex (2,3,4),true,(157303/500000)⟩⟩, .regular ⟨.polynomial 44,[6, 20, 407],⟨areaIndex (2,4,5),true,(14449/40000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 418, 404],⟨areaIndex (2,5,9),true,(340901/1000000)⟩⟩, .regular ⟨.polynomial 20,[413, 10, 404],⟨areaIndex (3,5,9),true,(335869/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[410, 8, 405],⟨areaIndex (4,5,9),true,(153701/500000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,5,9),false,(346299/500000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(659099/1000000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (0,2,5),true,(302163/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(25551/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[405, 415, 18, 446, 12, 11, 21],⟨areaIndex (3,7,8),true,(137567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[402, 18, 434, 16, 30, 447, 24],⟨areaIndex (0,7,8),true,(4749/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 13, 429, 432, 28, 9],⟨areaIndex (2,5,7),true,(30981/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(30981/200000)⟩, ⟨areaIndex (0,7,8),true,(4749/31250)⟩, ⟨areaIndex (3,7,8),true,(137567/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(25551/40000)⟩, ⟨areaIndex (0,2,5),true,(302163/1000000)⟩, ⟨areaIndex (4,5,9),false,(659099/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(346299/500000)⟩, ⟨areaIndex (4,5,9),true,(153701/500000)⟩, ⟨areaIndex (3,5,9),true,(335869/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(340901/1000000)⟩, ⟨areaIndex (2,4,5),true,(14449/40000)⟩, ⟨areaIndex (2,3,4),true,(157303/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[398, 20, 428, 430, 4, 12, 27],⟨areaIndex (0,5,7),true,(20947/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[6, 414, 17, 419, 13, 28],⟨areaIndex (0,5,8),true,(58083/500000)⟩⟩,
   .regular ⟨.polynomial 28,[451, 0, 420],⟨areaIndex (0,4,5),true,(151083/500000)⟩⟩, .regular ⟨.polynomial 29,[2, 448, 417],⟨areaIndex (0,5,9),true,(8143/15625)⟩⟩,
   .regular ⟨.polynomial 30,[5, 449, 416],⟨areaIndex (0,8,9),true,(21123/62500)⟩⟩, .regular ⟨.polynomial 50,[5, 433, 419],⟨areaIndex (2,5,9),true,(68181/200000)⟩⟩,
   .regular ⟨.polynomial 34,[428, 8, 421],⟨areaIndex (3,5,7),true,(323567/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 420, 3, 425, 12],⟨areaIndex (0,5,8),true,(116171/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 457, 4, 433, 21, 426, 418],⟨areaIndex (4,8,9),true,(121411/1000000)⟩⟩, .regular ⟨.polynomial 14,[20, 423, 439, 17, 442, 16, 15],⟨areaIndex (3,4,7),true,(6431/50000)⟩⟩,
   .regular ⟨.polynomial 43,[459, 2, 428],⟨areaIndex (0,4,5),true,(302171/1000000)⟩⟩, .regular ⟨.polynomial 18,[444, 441, 1],⟨areaIndex (2,3,4),true,(15731/50000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(15731/50000)⟩, ⟨areaIndex (0,4,5),true,(302171/1000000)⟩, ⟨areaIndex (3,4,7),true,(6431/50000)⟩,
   ⟨areaIndex (4,8,9),true,(121411/1000000)⟩, ⟨areaIndex (0,5,8),true,(116171/1000000)⟩, ⟨areaIndex (3,5,7),true,(323567/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(68181/200000)⟩, ⟨areaIndex (0,8,9),true,(21123/62500)⟩, ⟨areaIndex (0,5,9),true,(8143/15625)⟩,
   ⟨areaIndex (0,4,5),true,(151083/500000)⟩, ⟨areaIndex (0,5,8),true,(58083/500000)⟩, ⟨areaIndex (0,5,7),true,(20947/62500)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 21,[6],⟨areaIndex (4,5,9),false,(131819/200000)⟩⟩, .regular ⟨.polynomial 26,[1],⟨areaIndex (2,4,5),false,(34269/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[1, 427, 5, 432, 3, 10],⟨areaIndex (0,5,8),true,(29043/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(29043/250000)⟩, ⟨areaIndex (2,4,5),false,(34269/50000)⟩, ⟨areaIndex (4,5,9),false,(131819/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(302171/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(29043/250000)⟩,
   ⟨areaIndex (0,5,9),true,(8143/15625)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(21123/62500)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(34269/50000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(323567/1000000)⟩]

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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmStage1
