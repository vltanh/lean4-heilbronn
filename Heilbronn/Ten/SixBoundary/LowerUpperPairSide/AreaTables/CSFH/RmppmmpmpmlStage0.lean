module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmpmpmL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7482/15625)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((171661/500000),(164473/200000)), ((128203/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((472133/1000000),(34839/40000)), ((169457/1000000),(632531/1000000)), ((131993/1000000),(750337/2000000)), ((457831/1000000),(447367/500000)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(410748387601/500000000000)⟩, ⟨areaIndex (2,5,8),false,(928322941781/2000000000000)⟩,
   ⟨areaIndex (2,4,9),false,(61721125883/100000000000)⟩, ⟨areaIndex (2,3,9),false,(440185114551/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(129522937/200000000)⟩, ⟨areaIndex (1,8,9),false,(99626616587/125000000000)⟩, ⟨areaIndex (1,5,9),false,(95719627307/100000000000)⟩,
   ⟨areaIndex (1,4,9),false,(865822314899/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(164473/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,8),false,(660399356169/2000000000000)⟩, ⟨areaIndex (0,4,5),false,(144758772801/200000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,3),false,(40696611509/62500000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(171661/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(591584756863/2000000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(112879021519/1000000000000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(156737185353/250000000000)⟩, ⟨areaIndex (1,3,4),true,(216689699/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(1231596463/3125000000)⟩, ⟨areaIndex (0,2,3),true,(167083947923/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(134177685101/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (928322941781/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (61721125883/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (129522937/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (99626616587/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (865822314899/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (164473/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (660399356169/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (144758772801/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (40696611509/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (171661/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (591584756863/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (112879021519/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (156737185353/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (216689699/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1231596463/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (134177685101/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation6 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 1 2 3 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 5 2 3 4 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 0 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 7 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 5 0 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 7 1 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 2 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,7,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (4,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,5,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (3,5,9) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (4,5,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 4 8 0 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 5 9 0 1 3 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,3,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,4,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 3 4 5 7 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 4 3 5 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 8 0 3 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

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
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[45, 44, 20],⟨areaIndex (1,5,9),true,(298879/1000000)⟩⟩, .regular ⟨.polynomial 1,[69, 49, 66, 52, 18],⟨areaIndex (1,2,5),true,(8087/62500)⟩⟩,
   .regular ⟨.polynomial 2,[44, 39, 43, 40, 8],⟨areaIndex (2,5,7),true,(148963/1000000)⟩⟩, .regular ⟨.polynomial 3,[64, 27, 59, 41, 17],⟨areaIndex (2,4,8),true,(2961/31250)⟩⟩,
   .regular ⟨.polynomial 4,[52, 23, 3, 32, 4],⟨areaIndex (1,5,8),true,(52881/500000)⟩⟩, .regular ⟨.polynomial 5,[47, 24, 41, 33, 5],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 25, 58, 30, 19],⟨areaIndex (4,8,9),true,(26193/250000)⟩⟩, .regular ⟨.polynomial 7,[47, 26, 41, 35, 9],⟨areaIndex (3,8,9),true,(57583/500000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 63, 50, 71, 6, 67, 19],⟨areaIndex (0,2,8),true,(5177/50000)⟩⟩, .regular ⟨.polynomial 9,[41, 7, 46, 57, 50, 55, 15],⟨areaIndex (1,5,7),true,(74339/500000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 71, 63, 48, 64, 47, 13],⟨areaIndex (0,5,7),true,(153153/1000000)⟩⟩, .regular ⟨.polynomial 11,[29, 72, 63, 48, 64, 7, 14],⟨areaIndex (0,7,8),true,(115699/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(115699/1000000)⟩, ⟨areaIndex (0,5,7),true,(153153/1000000)⟩, ⟨areaIndex (1,5,7),true,(74339/500000)⟩,
   ⟨areaIndex (0,2,8),true,(5177/50000)⟩, ⟨areaIndex (3,8,9),true,(57583/500000)⟩, ⟨areaIndex (4,8,9),true,(26193/250000)⟩,
   ⟨areaIndex (2,5,8),true,(111151/1000000)⟩, ⟨areaIndex (1,5,8),true,(52881/500000)⟩, ⟨areaIndex (2,4,8),true,(2961/31250)⟩,
   ⟨areaIndex (2,5,7),true,(148963/1000000)⟩, ⟨areaIndex (1,2,5),true,(8087/62500)⟩, ⟨areaIndex (1,5,9),true,(298879/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[73, 40, 68, 54, 3, 45, 28],⟨areaIndex (2,4,8),true,(31479/250000)⟩⟩, .regular ⟨.polynomial 13,[64, 38, 61, 50, 11, 45, 18],⟨areaIndex (1,4,7),true,(77257/500000)⟩⟩,
   .regular ⟨.polynomial 14,[81, 38, 62, 70, 79, 45, 30],⟨areaIndex (1,4,8),true,(94169/1000000)⟩⟩, .regular ⟨.polynomial 15,[58, 35, 52, 42, 56, 38, 16],⟨areaIndex (3,4,7),true,(18951/200000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 69, 36],⟨areaIndex (0,5,9),true,(339153/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 70, 35],⟨areaIndex (0,8,9),true,(301699/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 13, 42],⟨areaIndex (1,4,5),true,(292931/1000000)⟩⟩, .regular ⟨.polynomial 19,[60, 56, 3],⟨areaIndex (2,3,4),true,(56151/200000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 55, 40],⟨areaIndex (2,5,9),true,(334963/1000000)⟩⟩, .regular ⟨.polynomial 21,[49, 13, 40],⟨areaIndex (3,5,9),true,(150583/500000)⟩⟩,
   .regular ⟨.polynomial 22,[46, 15, 41],⟨areaIndex (4,5,9),true,(72693/250000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,5,9),false,(177307/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(177307/250000)⟩, ⟨areaIndex (4,5,9),true,(72693/250000)⟩, ⟨areaIndex (3,5,9),true,(150583/500000)⟩,
   ⟨areaIndex (2,5,9),true,(334963/1000000)⟩, ⟨areaIndex (2,3,4),true,(56151/200000)⟩, ⟨areaIndex (1,4,5),true,(292931/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(301699/1000000)⟩, ⟨areaIndex (0,5,9),true,(339153/1000000)⟩, ⟨areaIndex (3,4,7),true,(18951/200000)⟩,
   ⟨areaIndex (1,4,8),true,(94169/1000000)⟩, ⟨areaIndex (1,4,7),true,(77257/500000)⟩, ⟨areaIndex (2,4,8),true,(31479/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (4,5,9),false,(665037/1000000)⟩⟩, .regular ⟨.polynomial 24,[58],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[77],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 26,[84],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 27,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[71],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 28,[10],⟨areaIndex (2,4,5),false,(143849/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[46, 57, 84, 91, 99, 82, 81],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[46, 56, 87, 88, 96, 18, 22],⟨areaIndex (1,7,8),true,(108057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[47, 57, 88, 89, 95, 13, 75],⟨areaIndex (2,3,8),true,(68143/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[48, 58, 89, 90, 94, 18, 63],⟨areaIndex (3,7,8),true,(29281/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[49, 59, 90, 91, 93, 65, 13],⟨areaIndex (3,8,9),true,(71823/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(71823/500000)⟩, ⟨areaIndex (3,7,8),true,(29281/250000)⟩, ⟨areaIndex (2,3,8),true,(68143/200000)⟩,
   ⟨areaIndex (1,7,8),true,(108057/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (2,4,5),false,(143849/200000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(665037/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[48, 77, 83, 4, 21, 23, 67],⟨areaIndex (4,7,8),true,(97567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[47, 61, 32, 22, 5, 74, 34],⟨areaIndex (2,7,8),true,(101893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[45, 56, 82, 5, 87, 69, 68],⟨areaIndex (3,4,7),true,(13429/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[45, 0, 76, 80, 107, 106, 105],⟨areaIndex (0,1,7),true,(2203/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[46, 1, 77, 81, 13, 88, 21],⟨areaIndex (1,5,7),true,(330967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[47, 2, 78, 82, 12, 74],⟨areaIndex (3,5,7),false,(158287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[48, 3, 79, 83, 11, 12],⟨areaIndex (4,5,7),false,(69577/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[14, 71, 37, 9, 105, 15],⟨areaIndex (0,2,8),true,(72879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[13, 68, 38, 31, 47, 20],⟨areaIndex (2,8,9),false,(75413/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[48, 67, 80, 82, 17, 102, 28],⟨areaIndex (0,5,7),true,(288063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[49, 68, 81, 83, 2, 102, 28],⟨areaIndex (0,7,8),true,(26479/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 65, 82, 9, 27, 78, 77],⟨areaIndex (3,4,7),true,(60971/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(60971/500000)⟩, ⟨areaIndex (0,7,8),true,(26479/200000)⟩, ⟨areaIndex (0,5,7),true,(288063/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(75413/125000)⟩, ⟨areaIndex (0,2,8),true,(72879/500000)⟩, ⟨areaIndex (4,5,7),false,(69577/125000)⟩,
   ⟨areaIndex (3,5,7),false,(158287/250000)⟩, ⟨areaIndex (1,5,7),true,(330967/1000000)⟩, ⟨areaIndex (0,1,7),true,(2203/20000)⟩,
   ⟨areaIndex (3,4,7),true,(13429/125000)⟩, ⟨areaIndex (2,7,8),true,(101893/1000000)⟩, ⟨areaIndex (4,7,8),true,(97567/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 69, 13, 76, 115, 113, 8],⟨areaIndex (0,1,8),true,(107013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 70, 14, 77, 97, 8],⟨areaIndex (1,5,8),true,(140703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 71, 13, 74, 107, 4],⟨areaIndex (0,5,8),true,(18949/200000)⟩⟩, .regular ⟨.polynomial 29,[13, 72],⟨areaIndex (2,3,5),true,(701743/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[108, 1, 76],⟨areaIndex (0,4,5),true,(56149/200000)⟩⟩, .regular ⟨.polynomial 31,[7, 106, 73],⟨areaIndex (0,5,9),true,(474063/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 107, 72],⟨areaIndex (0,8,9),true,(63679/200000)⟩⟩, .regular ⟨.polynomial 33,[23, 102, 96],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 34,[41, 6, 80],⟨areaIndex (1,4,5),true,(5123/15625)⟩⟩, .regular ⟨.polynomial 35,[98, 94, 9],⟨areaIndex (2,3,4),true,(153971/500000)⟩⟩,
   .regular ⟨.polynomial 36,[86, 23, 79],⟨areaIndex (3,5,7),true,(75781/250000)⟩⟩, .regular ⟨.polynomial 37,[87, 23, 78],⟨areaIndex (3,5,9),true,(164823/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(164823/500000)⟩, ⟨areaIndex (3,5,7),true,(75781/250000)⟩, ⟨areaIndex (2,3,4),true,(153971/500000)⟩,
   ⟨areaIndex (1,4,5),true,(5123/15625)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(63679/200000)⟩,
   ⟨areaIndex (0,5,9),true,(474063/1000000)⟩, ⟨areaIndex (0,4,5),true,(56149/200000)⟩, ⟨areaIndex (2,3,5),true,(701743/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(18949/200000)⟩, ⟨areaIndex (1,5,8),true,(140703/1000000)⟩, ⟨areaIndex (0,1,8),true,(107013/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[84, 23, 81],⟨areaIndex (4,5,7),true,(283567/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 98, 102, 99, 67],⟨areaIndex (2,5,7),true,(6003/40000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 81, 8, 86, 37],⟨areaIndex (0,5,8),true,(105553/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 84, 1, 91, 21],⟨areaIndex (2,5,8),true,(125119/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[120, 83, 9, 88, 77],⟨areaIndex (4,8,9),true,(28967/250000)⟩⟩, .regular ⟨.polynomial 13,[9, 4, 113, 102, 38, 17, 36],⟨areaIndex (1,4,7),true,(48973/250000)⟩⟩,
   .regular ⟨.polynomial 41,[128, 90, 14, 122, 38, 97, 82],⟨areaIndex (2,4,8),true,(6947/50000)⟩⟩, .regular ⟨.polynomial 42,[134, 87, 114, 13, 27, 7, 75],⟨areaIndex (0,3,7),true,(12579/125000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 121, 94],⟨areaIndex (0,3,9),true,(35829/125000)⟩⟩, .regular ⟨.polynomial 44,[125, 6, 93],⟨areaIndex (0,4,5),true,(291553/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 6, 94],⟨areaIndex (2,4,5),true,(357059/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 106, 91],⟨areaIndex (2,5,9),true,(13443/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(13443/40000)⟩, ⟨areaIndex (2,4,5),true,(357059/1000000)⟩, ⟨areaIndex (0,4,5),true,(291553/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(35829/125000)⟩, ⟨areaIndex (0,3,7),true,(12579/125000)⟩, ⟨areaIndex (2,4,8),true,(6947/50000)⟩,
   ⟨areaIndex (1,4,7),true,(48973/250000)⟩, ⟨areaIndex (4,8,9),true,(28967/250000)⟩, ⟨areaIndex (2,5,8),true,(125119/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(105553/1000000)⟩, ⟨areaIndex (2,5,7),true,(6003/40000)⟩, ⟨areaIndex (4,5,7),true,(283567/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[96, 7, 91],⟨areaIndex (4,5,9),true,(75467/250000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,5,9),false,(174533/250000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (4,5,9),false,(26557/40000)⟩⟩, .regular ⟨.polynomial 25,[19],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (0,2,5),true,(291553/1000000)⟩⟩, .regular ⟨.polynomial 28,[19],⟨areaIndex (2,4,5),false,(346029/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (2,3,4),false,(642941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[94, 105, 132, 11, 147, 23, 129],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[94, 104, 17, 136, 12, 32, 21],⟨areaIndex (3,7,8),true,(129757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[95, 105, 18, 137, 12, 111, 21],⟨areaIndex (3,8,9),true,(74143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[94, 123, 129, 2, 67, 15, 113],⟨areaIndex (4,7,8),true,(6207/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[93, 107, 33, 68, 3, 120, 21],⟨areaIndex (2,7,8),true,(51157/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(51157/500000)⟩, ⟨areaIndex (4,7,8),true,(6207/62500)⟩, ⟨areaIndex (3,8,9),true,(74143/500000)⟩,
   ⟨areaIndex (3,7,8),true,(129757/1000000)⟩, ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (2,3,4),false,(642941/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(346029/500000)⟩, ⟨areaIndex (0,2,5),true,(291553/1000000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩,
   ⟨areaIndex (4,5,9),false,(26557/40000)⟩, ⟨areaIndex (2,5,9),false,(174533/250000)⟩, ⟨areaIndex (4,5,9),true,(75467/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[93, 106, 128, 18, 35, 140, 29],⟨areaIndex (0,7,8),true,(291/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 37, 122, 126, 153, 152, 151],⟨areaIndex (0,1,7),true,(4411/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 38, 123, 127, 10, 134, 29],⟨areaIndex (1,5,7),true,(22001/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 39, 124, 128, 35, 16],⟨areaIndex (2,5,7),true,(153153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 40, 125, 129, 59, 121],⟨areaIndex (3,5,7),false,(631157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 113, 25, 22, 92, 15],⟨areaIndex (2,8,9),false,(294843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[93, 112, 125, 127, 13, 20, 36],⟨areaIndex (0,5,7),true,(319053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 109, 126, 7, 33, 122, 121],⟨areaIndex (3,4,7),true,(63449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 113, 11, 120, 159, 157, 6],⟨areaIndex (0,1,8),true,(4283/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 114, 12, 121, 141, 6],⟨areaIndex (1,5,8),true,(18031/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 115, 13, 122, 42, 6],⟨areaIndex (2,5,8),true,(125967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[69, 114, 13, 123, 99, 21],⟨areaIndex (2,8,9),false,(146293/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(146293/250000)⟩, ⟨areaIndex (2,5,8),true,(125967/1000000)⟩, ⟨areaIndex (1,5,8),true,(18031/125000)⟩,
   ⟨areaIndex (0,1,8),true,(4283/40000)⟩, ⟨areaIndex (3,4,7),true,(63449/500000)⟩, ⟨areaIndex (0,5,7),true,(319053/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(294843/500000)⟩, ⟨areaIndex (3,5,7),false,(631157/1000000)⟩, ⟨areaIndex (2,5,7),true,(153153/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(22001/62500)⟩, ⟨areaIndex (0,1,7),true,(4411/40000)⟩, ⟨areaIndex (0,7,8),true,(291/2000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[21, 115, 31, 120, 26, 42],⟨areaIndex (0,5,8),true,(26811/250000)⟩⟩, .regular ⟨.polynomial 29,[13, 118],⟨areaIndex (2,3,5),true,(175541/250000)⟩⟩,
   .regular ⟨.polynomial 30,[154, 1, 122],⟨areaIndex (0,4,5),true,(73311/250000)⟩⟩, .regular ⟨.polynomial 31,[8, 152, 119],⟨areaIndex (0,5,9),true,(505053/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 153, 118],⟨areaIndex (0,8,9),true,(663/2000)⟩⟩, .regular ⟨.polynomial 33,[21, 148, 142],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩,
   .regular ⟨.polynomial 34,[87, 8, 126],⟨areaIndex (1,4,5),true,(331417/1000000)⟩⟩, .regular ⟨.polynomial 35,[144, 140, 11],⟨areaIndex (2,3,4),true,(156449/500000)⟩⟩,
   .regular ⟨.polynomial 46,[37, 9, 128],⟨areaIndex (2,4,5),true,(357907/1000000)⟩⟩, .regular ⟨.polynomial 36,[133, 24, 126],⟨areaIndex (3,5,7),true,(315757/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[134, 24, 125],⟨areaIndex (3,5,9),true,(167143/500000)⟩⟩, .regular ⟨.polynomial 38,[131, 24, 128],⟨areaIndex (4,5,7),true,(4458/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(4458/15625)⟩, ⟨areaIndex (3,5,9),true,(167143/500000)⟩, ⟨areaIndex (3,5,7),true,(315757/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(357907/1000000)⟩, ⟨areaIndex (2,3,4),true,(156449/500000)⟩, ⟨areaIndex (1,4,5),true,(331417/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(75893/250000)⟩, ⟨areaIndex (0,8,9),true,(663/2000)⟩, ⟨areaIndex (0,5,9),true,(505053/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(73311/250000)⟩, ⟨areaIndex (2,3,5),true,(175541/250000)⟩, ⟨areaIndex (0,5,8),true,(26811/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 2,[10, 145, 149, 3, 29],⟨areaIndex (2,5,7),true,(19167/125000)⟩⟩, .regular ⟨.polynomial 39,[10, 128, 9, 133, 34],⟨areaIndex (0,5,8),true,(55911/500000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 131, 1, 138, 21],⟨areaIndex (2,5,8),true,(15757/125000)⟩⟩, .regular ⟨.polynomial 6,[167, 130, 10, 135, 124],⟨areaIndex (4,8,9),true,(119559/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 4, 160, 149, 36, 20, 83],⟨areaIndex (1,4,7),true,(201887/1000000)⟩⟩, .regular ⟨.polynomial 41,[175, 137, 15, 169, 36, 144, 129],⟨areaIndex (2,4,8),true,(140311/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[181, 134, 161, 14, 28, 7, 122],⟨areaIndex (0,3,7),true,(5211/50000)⟩⟩, .regular ⟨.polynomial 43,[0, 168, 141],⟨areaIndex (0,3,9),true,(14511/50000)⟩⟩,
   .regular ⟨.polynomial 44,[172, 6, 140],⟨areaIndex (0,4,5),true,(148911/500000)⟩⟩, .regular ⟨.polynomial 45,[3, 6, 141],⟨areaIndex (2,4,5),true,(359367/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 153, 138],⟨areaIndex (2,5,9),true,(42417/125000)⟩⟩, .regular ⟨.polynomial 22,[143, 7, 138],⟨areaIndex (4,5,9),true,(305559/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(305559/1000000)⟩, ⟨areaIndex (2,5,9),true,(42417/125000)⟩, ⟨areaIndex (2,4,5),true,(359367/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(148911/500000)⟩, ⟨areaIndex (0,3,9),true,(14511/50000)⟩, ⟨areaIndex (0,3,7),true,(5211/50000)⟩,
   ⟨areaIndex (2,4,8),true,(140311/1000000)⟩, ⟨areaIndex (1,4,7),true,(201887/1000000)⟩, ⟨areaIndex (4,8,9),true,(119559/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(15757/125000)⟩, ⟨areaIndex (0,5,8),true,(55911/500000)⟩, ⟨areaIndex (2,5,7),true,(19167/125000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 23,[0],⟨areaIndex (2,5,9),false,(694441/1000000)⟩⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (4,5,9),false,(82583/125000)⟩⟩,
   .regular ⟨.polynomial 25,[20],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (0,2,5),true,(148911/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (2,3,4),false,(640633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[140, 151, 178, 10, 193, 23, 175],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[140, 150, 16, 182, 11, 34, 20],⟨areaIndex (3,7,8),true,(134903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[141, 151, 17, 183, 11, 157, 20],⟨areaIndex (3,8,9),true,(149343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[140, 169, 175, 2, 113, 14, 159],⟨areaIndex (4,7,8),true,(12437/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[139, 153, 35, 114, 3, 166, 20],⟨areaIndex (2,7,8),true,(51361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[139, 152, 174, 17, 37, 186, 29],⟨areaIndex (0,7,8),true,(150123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 39, 168, 172, 199, 198, 197],⟨areaIndex (0,1,7),true,(110337/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(110337/1000000)⟩, ⟨areaIndex (0,7,8),true,(150123/1000000)⟩, ⟨areaIndex (2,7,8),true,(51361/500000)⟩,
   ⟨areaIndex (4,7,8),true,(12437/125000)⟩, ⟨areaIndex (3,8,9),true,(149343/1000000)⟩, ⟨areaIndex (3,7,8),true,(134903/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (2,3,4),false,(640633/1000000)⟩, ⟨areaIndex (0,2,5),true,(148911/500000)⟩,
   ⟨areaIndex (1,2,5),true,(75893/250000)⟩, ⟨areaIndex (4,5,9),false,(82583/125000)⟩, ⟨areaIndex (2,5,9),false,(694441/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 40, 169, 173, 9, 180, 29],⟨areaIndex (1,5,7),true,(177279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 41, 170, 174, 35, 15],⟨areaIndex (2,5,7),true,(154101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 42, 171, 175, 105, 167],⟨areaIndex (3,5,7),false,(630163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[138, 157, 170, 172, 11, 18, 35],⟨areaIndex (0,5,7),true,(329047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[40, 154, 171, 6, 32, 167, 166],⟨areaIndex (3,4,7),true,(127947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 158, 10, 165, 204, 202, 5],⟨areaIndex (0,1,8),true,(107107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 159, 11, 166, 186, 5],⟨areaIndex (1,5,8),true,(144851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 160, 12, 167, 41, 5],⟨areaIndex (2,5,8),true,(3949/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[114, 159, 12, 168, 144, 19],⟨areaIndex (2,8,9),false,(582353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[19, 160, 29, 165, 24, 41],⟨areaIndex (0,5,8),true,(56509/500000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 163],⟨areaIndex (2,3,5),true,(175643/250000)⟩⟩, .regular ⟨.polynomial 30,[199, 1, 167],⟨areaIndex (0,4,5),true,(149509/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(149509/500000)⟩, ⟨areaIndex (2,3,5),true,(175643/250000)⟩, ⟨areaIndex (0,5,8),true,(56509/500000)⟩,
   ⟨areaIndex (2,8,9),false,(582353/1000000)⟩, ⟨areaIndex (2,5,8),true,(3949/31250)⟩, ⟨areaIndex (1,5,8),true,(144851/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(107107/1000000)⟩, ⟨areaIndex (3,4,7),true,(127947/1000000)⟩, ⟨areaIndex (0,5,7),true,(329047/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(630163/1000000)⟩, ⟨areaIndex (2,5,7),true,(154101/1000000)⟩, ⟨areaIndex (1,5,7),true,(177279/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 31,[8, 197, 164],⟨areaIndex (0,5,9),true,(515047/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 198, 163],⟨areaIndex (0,8,9),true,(336123/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[20, 193, 187],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 34,[132, 8, 171],⟨areaIndex (1,4,5),true,(16601/50000)⟩⟩,
   .regular ⟨.polynomial 35,[189, 185, 11],⟨areaIndex (2,3,4),true,(313947/1000000)⟩⟩, .regular ⟨.polynomial 46,[35, 9, 173],⟨areaIndex (2,4,5),true,(359679/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[178, 23, 171],⟨areaIndex (3,5,7),true,(320903/1000000)⟩⟩, .regular ⟨.polynomial 37,[179, 23, 170],⟨areaIndex (3,5,9),true,(335343/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[176, 23, 173],⟨areaIndex (4,5,7),true,(35687/125000)⟩⟩, .regular ⟨.polynomial 2,[10, 190, 194, 3, 28],⟨areaIndex (2,5,7),true,(30841/200000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 173, 9, 178, 32],⟨areaIndex (0,5,8),true,(114593/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 176, 1, 183, 20],⟨areaIndex (2,5,8),true,(126443/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(126443/1000000)⟩, ⟨areaIndex (0,5,8),true,(114593/1000000)⟩, ⟨areaIndex (2,5,7),true,(30841/200000)⟩,
   ⟨areaIndex (4,5,7),true,(35687/125000)⟩, ⟨areaIndex (3,5,9),true,(335343/1000000)⟩, ⟨areaIndex (3,5,7),true,(320903/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(359679/1000000)⟩, ⟨areaIndex (2,3,4),true,(313947/1000000)⟩, ⟨areaIndex (1,4,5),true,(16601/50000)⟩,
   ⟨areaIndex (1,2,3),true,(303879/1000000)⟩, ⟨areaIndex (0,8,9),true,(336123/1000000)⟩, ⟨areaIndex (0,5,9),true,(515047/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 6,[212, 175, 10, 180, 169],⟨areaIndex (4,8,9),true,(120861/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 4, 205, 194, 34, 20, 128],⟨areaIndex (1,4,7),true,(5069/25000)⟩⟩,
   .regular ⟨.polynomial 41,[220, 182, 15, 214, 34, 189, 174],⟨areaIndex (2,4,8),true,(17627/125000)⟩⟩, .regular ⟨.polynomial 42,[226, 179, 206, 14, 27, 7, 167],⟨areaIndex (0,3,7),true,(21067/200000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 213, 186],⟨areaIndex (0,3,9),true,(58267/200000)⟩⟩, .regular ⟨.polynomial 44,[217, 6, 185],⟨areaIndex (0,4,5),true,(300593/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 6, 186],⟨areaIndex (2,4,5),true,(360459/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 198, 183],⟨areaIndex (2,5,9),true,(68041/200000)⟩⟩,
   .regular ⟨.polynomial 22,[188, 7, 183],⟨areaIndex (4,5,9),true,(306861/1000000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,5,9),false,(693139/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (4,5,9),false,(131959/200000)⟩⟩, .regular ⟨.polynomial 25,[20],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(303879/1000000)⟩, ⟨areaIndex (4,5,9),false,(131959/200000)⟩, ⟨areaIndex (2,5,9),false,(693139/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(306861/1000000)⟩, ⟨areaIndex (2,5,9),true,(68041/200000)⟩, ⟨areaIndex (2,4,5),true,(360459/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(300593/1000000)⟩, ⟨areaIndex (0,3,9),true,(58267/200000)⟩, ⟨areaIndex (0,3,7),true,(21067/200000)⟩,
   ⟨areaIndex (2,4,8),true,(17627/125000)⟩, ⟨areaIndex (1,4,7),true,(5069/25000)⟩, ⟨areaIndex (4,8,9),true,(120861/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 26,[6],⟨areaIndex (0,2,5),true,(300593/1000000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,3,4),false,(639541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[185, 196, 223, 10, 238, 23, 220],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[185, 195, 16, 227, 11, 34, 20],⟨areaIndex (3,7,8),true,(136613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[186, 196, 17, 228, 11, 202, 20],⟨areaIndex (3,8,9),true,(74811/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[185, 214, 220, 2, 158, 14, 204],⟨areaIndex (4,7,8),true,(99591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[184, 198, 35, 159, 3, 211, 20],⟨areaIndex (2,7,8),true,(51413/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[184, 197, 219, 17, 37, 231, 29],⟨areaIndex (0,7,8),true,(3029/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 39, 213, 217, 244, 243, 242],⟨areaIndex (0,1,7),true,(110367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 40, 214, 218, 9, 225, 29],⟨areaIndex (1,5,7),true,(7099/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 41, 215, 219, 35, 15],⟨areaIndex (2,5,7),true,(77291/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 42, 216, 220, 150, 212],⟨areaIndex (3,5,7),false,(629691/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(629691/1000000)⟩, ⟨areaIndex (2,5,7),true,(77291/500000)⟩, ⟨areaIndex (1,5,7),true,(7099/20000)⟩,
   ⟨areaIndex (0,1,7),true,(110367/1000000)⟩, ⟨areaIndex (0,7,8),true,(3029/20000)⟩, ⟨areaIndex (2,7,8),true,(51413/500000)⟩,
   ⟨areaIndex (4,7,8),true,(99591/1000000)⟩, ⟨areaIndex (3,8,9),true,(74811/500000)⟩, ⟨areaIndex (3,7,8),true,(136613/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (2,3,4),false,(639541/1000000)⟩, ⟨areaIndex (0,2,5),true,(300593/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[183, 202, 215, 217, 11, 18, 35],⟨areaIndex (0,5,7),true,(166453/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[40, 199, 216, 6, 32, 212, 211],⟨areaIndex (3,4,7),true,(32071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 203, 10, 210, 249, 247, 5],⟨areaIndex (0,1,8),true,(53561/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 204, 11, 211, 231, 5],⟨areaIndex (1,5,8),true,(72509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 205, 12, 212, 41, 5],⟨areaIndex (2,5,8),true,(63297/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[159, 204, 12, 213, 189, 19],⟨areaIndex (2,8,9),false,(581359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[19, 205, 29, 210, 24, 41],⟨areaIndex (0,5,8),true,(57483/500000)⟩⟩, .regular ⟨.polynomial 29,[12, 208],⟨areaIndex (2,3,5),true,(175669/250000)⟩⟩,
   .regular ⟨.polynomial 30,[244, 1, 212],⟨areaIndex (0,4,5),true,(150483/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 242, 209],⟨areaIndex (0,5,9),true,(259453/500000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 243, 208],⟨areaIndex (0,8,9),true,(6749/20000)⟩⟩, .regular ⟨.polynomial 33,[20, 238, 232],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,8,9),true,(6749/20000)⟩, ⟨areaIndex (0,5,9),true,(259453/500000)⟩,
   ⟨areaIndex (0,4,5),true,(150483/500000)⟩, ⟨areaIndex (2,3,5),true,(175669/250000)⟩, ⟨areaIndex (0,5,8),true,(57483/500000)⟩,
   ⟨areaIndex (2,8,9),false,(581359/1000000)⟩, ⟨areaIndex (2,5,8),true,(63297/500000)⟩, ⟨areaIndex (1,5,8),true,(72509/500000)⟩,
   ⟨areaIndex (0,1,8),true,(53561/500000)⟩, ⟨areaIndex (3,4,7),true,(32071/250000)⟩, ⟨areaIndex (0,5,7),true,(166453/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[177, 8, 216],⟨areaIndex (1,4,5),true,(332187/1000000)⟩⟩, .regular ⟨.polynomial 35,[234, 230, 11],⟨areaIndex (2,3,4),true,(78571/250000)⟩⟩,
   .regular ⟨.polynomial 46,[35, 9, 218],⟨areaIndex (2,4,5),true,(36061/100000)⟩⟩, .regular ⟨.polynomial 36,[223, 23, 216],⟨areaIndex (3,5,7),true,(322613/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[224, 23, 215],⟨areaIndex (3,5,9),true,(167811/500000)⟩⟩, .regular ⟨.polynomial 38,[221, 23, 218],⟨areaIndex (4,5,7),true,(285591/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 235, 239, 3, 28],⟨areaIndex (2,5,7),true,(154619/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 218, 9, 223, 32],⟨areaIndex (0,5,8),true,(115563/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 221, 1, 228, 20],⟨areaIndex (2,5,8),true,(25323/200000)⟩⟩, .regular ⟨.polynomial 6,[257, 220, 10, 225, 214],⟨areaIndex (4,8,9),true,(24247/200000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 4, 250, 239, 34, 20, 173],⟨areaIndex (1,4,7),true,(202959/1000000)⟩⟩, .regular ⟨.polynomial 41,[265, 227, 15, 259, 34, 234, 219],⟨areaIndex (2,4,8),true,(3533/25000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(3533/25000)⟩, ⟨areaIndex (1,4,7),true,(202959/1000000)⟩, ⟨areaIndex (4,8,9),true,(24247/200000)⟩,
   ⟨areaIndex (2,5,8),true,(25323/200000)⟩, ⟨areaIndex (0,5,8),true,(115563/1000000)⟩, ⟨areaIndex (2,5,7),true,(154619/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(285591/1000000)⟩, ⟨areaIndex (3,5,9),true,(167811/500000)⟩, ⟨areaIndex (3,5,7),true,(322613/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(36061/100000)⟩, ⟨areaIndex (2,3,4),true,(78571/250000)⟩, ⟨areaIndex (1,4,5),true,(332187/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 42,[271, 224, 251, 14, 27, 7, 212],⟨areaIndex (0,3,7),true,(13219/125000)⟩⟩, .regular ⟨.polynomial 15,[11, 225, 242, 8, 246, 40, 39],⟨areaIndex (3,4,7),true,(128371/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 259, 232],⟨areaIndex (0,3,9),true,(36469/125000)⟩⟩, .regular ⟨.polynomial 44,[263, 7, 231],⟨areaIndex (0,4,5),true,(301563/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[249, 245, 2],⟨areaIndex (2,3,4),true,(314371/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 8, 233],⟨areaIndex (2,4,5),true,(72187/200000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 245, 230],⟨areaIndex (2,5,9),true,(340619/1000000)⟩⟩, .regular ⟨.polynomial 22,[235, 9, 230],⟨areaIndex (4,5,9),true,(61447/200000)⟩⟩,
   .regular ⟨.polynomial 23,[0],⟨areaIndex (2,5,9),false,(138553/200000)⟩⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (4,5,9),false,(659381/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (0,2,5),true,(301563/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(301563/1000000)⟩, ⟨areaIndex (1,2,5),true,(60783/200000)⟩, ⟨areaIndex (4,5,9),false,(659381/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(138553/200000)⟩, ⟨areaIndex (4,5,9),true,(61447/200000)⟩, ⟨areaIndex (2,5,9),true,(340619/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(72187/200000)⟩, ⟨areaIndex (2,3,4),true,(314371/1000000)⟩, ⟨areaIndex (0,4,5),true,(301563/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(36469/125000)⟩, ⟨areaIndex (3,4,7),true,(128371/1000000)⟩, ⟨areaIndex (0,3,7),true,(13219/125000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[6],⟨areaIndex (2,3,4),false,(127813/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[232, 243, 270, 12, 285, 25, 267],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[232, 242, 18, 274, 13, 12, 22],⟨areaIndex (3,7,8),true,(137227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[233, 243, 19, 275, 12, 249, 22],⟨areaIndex (3,8,9),true,(149711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[232, 261, 267, 2, 205, 16, 251],⟨areaIndex (4,7,8),true,(99631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[231, 245, 37, 206, 3, 258, 22],⟨areaIndex (2,7,8),true,(51437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[231, 244, 266, 19, 39, 278, 31],⟨areaIndex (0,7,8),true,(75909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 17, 260, 264, 291, 290, 289],⟨areaIndex (0,1,7),true,(110379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 18, 261, 265, 9, 272, 31],⟨areaIndex (1,5,7),true,(177519/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 19, 262, 266, 37, 15],⟨areaIndex (2,5,7),true,(77391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 20, 263, 267, 197, 259],⟨areaIndex (3,5,7),false,(157371/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[230, 249, 262, 264, 11, 19, 37],⟨areaIndex (0,5,7),true,(334311/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(334311/1000000)⟩, ⟨areaIndex (3,5,7),false,(157371/250000)⟩, ⟨areaIndex (2,5,7),true,(77391/500000)⟩,
   ⟨areaIndex (1,5,7),true,(177519/500000)⟩, ⟨areaIndex (0,1,7),true,(110379/1000000)⟩, ⟨areaIndex (0,7,8),true,(75909/500000)⟩,
   ⟨areaIndex (2,7,8),true,(51437/500000)⟩, ⟨areaIndex (4,7,8),true,(99631/1000000)⟩, ⟨areaIndex (3,8,9),true,(149711/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(137227/1000000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (2,3,4),false,(127813/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[42, 246, 263, 6, 19, 259, 258],⟨areaIndex (3,4,7),true,(32103/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 250, 10, 257, 296, 294, 5],⟨areaIndex (0,1,8),true,(13391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 251, 11, 258, 278, 5],⟨areaIndex (1,5,8),true,(72539/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 252, 12, 259, 43, 5],⟨areaIndex (2,5,8),true,(3167/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[18, 251, 30, 256, 24, 42],⟨areaIndex (0,5,8),true,(2893/25000)⟩⟩, .regular ⟨.polynomial 29,[11, 254],⟨areaIndex (2,3,5),true,(175681/250000)⟩⟩,
   .regular ⟨.polynomial 30,[290, 1, 258],⟨areaIndex (0,4,5),true,(7543/25000)⟩⟩, .regular ⟨.polynomial 31,[7, 288, 255],⟨areaIndex (0,5,9),true,(520311/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 289, 254],⟨areaIndex (0,8,9),true,(168909/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 284, 278],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[223, 7, 262],⟨areaIndex (1,4,5),true,(332247/1000000)⟩⟩, .regular ⟨.polynomial 35,[280, 276, 10],⟨areaIndex (2,3,4),true,(78603/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(78603/250000)⟩, ⟨areaIndex (1,4,5),true,(332247/1000000)⟩, ⟨areaIndex (1,2,3),true,(303919/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(168909/500000)⟩, ⟨areaIndex (0,5,9),true,(520311/1000000)⟩, ⟨areaIndex (0,4,5),true,(7543/25000)⟩,
   ⟨areaIndex (2,3,5),true,(175681/250000)⟩, ⟨areaIndex (0,5,8),true,(2893/25000)⟩, ⟨areaIndex (2,5,8),true,(3167/25000)⟩,
   ⟨areaIndex (1,5,8),true,(72539/500000)⟩, ⟨areaIndex (0,1,8),true,(13391/125000)⟩, ⟨areaIndex (3,4,7),true,(32103/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 46,[36, 8, 264],⟨areaIndex (2,4,5),true,(361/1000)⟩⟩, .regular ⟨.polynomial 36,[269, 22, 262],⟨areaIndex (3,5,7),true,(323227/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[270, 22, 261],⟨areaIndex (3,5,9),true,(335711/1000000)⟩⟩, .regular ⟨.polynomial 38,[267, 22, 264],⟨areaIndex (4,5,7),true,(285631/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 281, 285, 3, 27],⟨areaIndex (2,5,7),true,(77399/500000)⟩⟩, .regular ⟨.polynomial 39,[10, 264, 9, 269, 31],⟨areaIndex (0,5,8),true,(5797/50000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 267, 1, 274, 19],⟨areaIndex (2,5,8),true,(12669/100000)⟩⟩, .regular ⟨.polynomial 6,[303, 266, 10, 271, 260],⟨areaIndex (4,8,9),true,(60669/500000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 287, 268, 8, 36, 289, 219],⟨areaIndex (4,7,9),true,(23257/250000)⟩⟩, .regular ⟨.polynomial 13,[11, 5, 297, 286, 34, 20, 220],⟨areaIndex (1,4,7),true,(101511/500000)⟩⟩,
   .regular ⟨.polynomial 41,[312, 274, 16, 306, 34, 281, 266],⟨areaIndex (2,4,8),true,(35357/250000)⟩⟩, .regular ⟨.polynomial 42,[318, 271, 298, 15, 27, 8, 259],⟨areaIndex (0,3,7),true,(105903/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(105903/1000000)⟩, ⟨areaIndex (2,4,8),true,(35357/250000)⟩, ⟨areaIndex (1,4,7),true,(101511/500000)⟩,
   ⟨areaIndex (4,7,9),true,(23257/250000)⟩, ⟨areaIndex (4,8,9),true,(60669/500000)⟩, ⟨areaIndex (2,5,8),true,(12669/100000)⟩,
   ⟨areaIndex (0,5,8),true,(5797/50000)⟩, ⟨areaIndex (2,5,7),true,(77399/500000)⟩, ⟨areaIndex (4,5,7),true,(285631/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(335711/1000000)⟩, ⟨areaIndex (3,5,7),true,(323227/1000000)⟩, ⟨areaIndex (2,4,5),true,(361/1000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 15,[12, 272, 289, 9, 293, 40, 39],⟨areaIndex (3,4,7),true,(3213/25000)⟩⟩, .regular ⟨.polynomial 43,[1, 306, 279],⟨areaIndex (0,3,9),true,(291903/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[310, 8, 278],⟨areaIndex (0,4,5),true,(15097/50000)⟩⟩, .regular ⟨.polynomial 19,[296, 292, 2],⟨areaIndex (2,3,4),true,(7863/25000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 9, 280],⟨areaIndex (2,4,5),true,(180559/500000)⟩⟩, .regular ⟨.polynomial 48,[294, 292, 8],⟨areaIndex (2,4,9),true,(69757/250000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 293, 278],⟨areaIndex (2,5,9),true,(170399/500000)⟩⟩, .regular ⟨.polynomial 22,[283, 11, 278],⟨areaIndex (4,5,9),true,(153669/500000)⟩⟩,
   .regular ⟨.polynomial 23,[0],⟨areaIndex (2,5,9),false,(346331/500000)⟩⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (4,5,9),false,(329601/500000)⟩⟩,
   .regular ⟨.polynomial 25,[24],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (0,2,5),true,(15097/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(15097/50000)⟩, ⟨areaIndex (1,2,5),true,(303919/1000000)⟩, ⟨areaIndex (4,5,9),false,(329601/500000)⟩,
   ⟨areaIndex (2,5,9),false,(346331/500000)⟩, ⟨areaIndex (4,5,9),true,(153669/500000)⟩, ⟨areaIndex (2,5,9),true,(170399/500000)⟩,
   ⟨areaIndex (2,4,9),true,(69757/250000)⟩, ⟨areaIndex (2,4,5),true,(180559/500000)⟩, ⟨areaIndex (2,3,4),true,(7863/25000)⟩,
   ⟨areaIndex (0,4,5),true,(15097/50000)⟩, ⟨areaIndex (0,3,9),true,(291903/1000000)⟩, ⟨areaIndex (3,4,7),true,(3213/25000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[8],⟨areaIndex (2,4,5),false,(17137/25000)⟩⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (2,3,4),false,(319441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[281, 292, 319, 14, 334, 28, 316],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[281, 291, 21, 323, 15, 14, 25],⟨areaIndex (3,7,8),true,(137449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[282, 292, 22, 324, 14, 298, 25],⟨areaIndex (3,8,9),true,(74871/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[281, 310, 316, 2, 254, 18, 300],⟨areaIndex (4,7,8),true,(49823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[280, 294, 39, 255, 3, 307, 25],⟨areaIndex (2,7,8),true,(51447/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[280, 22, 315, 21, 41, 327, 34],⟨areaIndex (0,7,8),true,(37981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 19, 309, 313, 340, 339, 338],⟨areaIndex (0,1,7),true,(6899/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 20, 310, 314, 10, 321, 34],⟨areaIndex (1,5,7),true,(71013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 21, 311, 315, 40, 17],⟨areaIndex (2,5,7),true,(7743/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 22, 312, 316, 246, 308],⟨areaIndex (3,5,7),false,(125881/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(125881/200000)⟩, ⟨areaIndex (2,5,7),true,(7743/50000)⟩, ⟨areaIndex (1,5,7),true,(71013/200000)⟩,
   ⟨areaIndex (0,1,7),true,(6899/62500)⟩, ⟨areaIndex (0,7,8),true,(37981/250000)⟩, ⟨areaIndex (2,7,8),true,(51447/500000)⟩,
   ⟨areaIndex (4,7,8),true,(49823/500000)⟩, ⟨areaIndex (3,8,9),true,(74871/500000)⟩, ⟨areaIndex (3,7,8),true,(137449/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (2,3,4),false,(319441/500000)⟩, ⟨areaIndex (2,4,5),false,(17137/25000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[279, 27, 311, 313, 12, 21, 40],⟨areaIndex (0,5,7),true,(334843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 298, 9, 305, 325, 3],⟨areaIndex (1,5,8),true,(1451/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 299, 10, 306, 44, 3],⟨areaIndex (2,5,8),true,(25343/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[17, 298, 31, 303, 24, 43],⟨areaIndex (0,5,8),true,(58001/500000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 301],⟨areaIndex (2,3,5),true,(87843/125000)⟩⟩, .regular ⟨.polynomial 30,[337, 1, 305],⟨areaIndex (0,4,5),true,(151001/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 335, 302],⟨areaIndex (0,5,9),true,(520843/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 336, 301],⟨areaIndex (0,8,9),true,(84481/250000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 5, 308],⟨areaIndex (2,4,5),true,(361143/1000000)⟩⟩, .regular ⟨.polynomial 36,[313, 17, 306],⟨areaIndex (3,5,7),true,(323449/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[314, 17, 305],⟨areaIndex (3,5,9),true,(167871/500000)⟩⟩, .regular ⟨.polynomial 38,[311, 17, 308],⟨areaIndex (4,5,7),true,(142823/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(142823/500000)⟩, ⟨areaIndex (3,5,9),true,(167871/500000)⟩, ⟨areaIndex (3,5,7),true,(323449/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(361143/1000000)⟩, ⟨areaIndex (0,8,9),true,(84481/250000)⟩, ⟨areaIndex (0,5,9),true,(520843/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(151001/500000)⟩, ⟨areaIndex (2,3,5),true,(87843/125000)⟩, ⟨areaIndex (0,5,8),true,(58001/500000)⟩,
   ⟨areaIndex (2,5,8),true,(25343/200000)⟩, ⟨areaIndex (1,5,8),true,(1451/10000)⟩, ⟨areaIndex (0,5,7),true,(334843/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 2,[7, 325, 329, 3, 22],⟨areaIndex (2,5,7),true,(77433/500000)⟩⟩, .regular ⟨.polynomial 39,[7, 308, 6, 313, 27],⟨areaIndex (0,5,8),true,(58043/500000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 311, 1, 318, 14],⟨areaIndex (2,5,8),true,(126719/1000000)⟩⟩, .regular ⟨.polynomial 6,[347, 310, 7, 315, 304],⟨areaIndex (4,8,9),true,(15171/125000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 331, 312, 36, 32, 333, 263],⟨areaIndex (4,7,9),true,(93051/1000000)⟩⟩, .regular ⟨.polynomial 49,[321, 35, 312, 37, 6, 42, 28],⟨areaIndex (3,8,9),true,(149797/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[356, 318, 13, 350, 30, 325, 310],⟨areaIndex (2,4,8),true,(14147/100000)⟩⟩, .regular ⟨.polynomial 42,[362, 315, 342, 12, 22, 8, 303],⟨areaIndex (0,3,7),true,(2649/25000)⟩⟩,
   .regular ⟨.polynomial 15,[40, 316, 333, 9, 337, 36, 35],⟨areaIndex (3,4,7),true,(128571/1000000)⟩⟩, .regular ⟨.polynomial 43,[1, 350, 323],⟨areaIndex (0,3,9),true,(7299/25000)⟩⟩,
   .regular ⟨.polynomial 44,[354, 8, 322],⟨areaIndex (0,4,5),true,(151043/500000)⟩⟩, .regular ⟨.polynomial 19,[340, 336, 2],⟨areaIndex (2,3,4),true,(314571/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(314571/1000000)⟩, ⟨areaIndex (0,4,5),true,(151043/500000)⟩, ⟨areaIndex (0,3,9),true,(7299/25000)⟩,
   ⟨areaIndex (3,4,7),true,(128571/1000000)⟩, ⟨areaIndex (0,3,7),true,(2649/25000)⟩, ⟨areaIndex (2,4,8),true,(14147/100000)⟩,
   ⟨areaIndex (3,8,9),true,(149797/1000000)⟩, ⟨areaIndex (4,7,9),true,(93051/1000000)⟩, ⟨areaIndex (4,8,9),true,(15171/125000)⟩,
   ⟨areaIndex (2,5,8),true,(126719/1000000)⟩, ⟨areaIndex (0,5,8),true,(58043/500000)⟩, ⟨areaIndex (2,5,7),true,(77433/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 45,[5, 9, 324],⟨areaIndex (2,4,5),true,(361189/1000000)⟩⟩, .regular ⟨.polynomial 48,[338, 336, 8],⟨areaIndex (2,4,9),true,(279051/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 337, 322],⟨areaIndex (2,5,9),true,(170433/500000)⟩⟩, .regular ⟨.polynomial 21,[331, 9, 322],⟨areaIndex (3,5,9),true,(335797/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[328, 12, 323],⟨areaIndex (4,5,9),true,(38421/125000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,5,9),false,(86579/125000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (4,5,9),false,(329567/500000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (0,2,5),true,(151043/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (2,4,5),false,(685429/1000000)⟩⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (2,3,4),false,(638811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[324, 334, 20, 366, 14, 13, 24],⟨areaIndex (3,7,8),true,(137531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[323, 352, 358, 44, 296, 16, 342],⟨areaIndex (4,7,8),true,(99651/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99651/1000000)⟩, ⟨areaIndex (3,7,8),true,(137531/1000000)⟩, ⟨areaIndex (2,3,4),false,(638811/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(685429/1000000)⟩, ⟨areaIndex (0,2,5),true,(151043/500000)⟩, ⟨areaIndex (4,5,9),false,(329567/500000)⟩,
   ⟨areaIndex (2,5,9),false,(86579/125000)⟩, ⟨areaIndex (4,5,9),true,(38421/125000)⟩, ⟨areaIndex (3,5,9),true,(335797/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(170433/500000)⟩, ⟨areaIndex (2,4,9),true,(279051/1000000)⟩, ⟨areaIndex (2,4,5),true,(361189/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[322, 336, 34, 297, 45, 349, 23],⟨areaIndex (2,7,8),true,(51451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 16, 350, 354, 381, 380, 379],⟨areaIndex (0,1,7),true,(55193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 17, 351, 355, 33, 13],⟨areaIndex (2,5,7),true,(15489/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 18, 352, 356, 286, 348],⟨areaIndex (3,5,7),false,(314687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[319, 23, 351, 353, 8, 17, 33],⟨areaIndex (0,5,7),true,(335047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 338, 6, 345, 36, 2],⟨areaIndex (2,5,8),true,(126729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[11, 337, 26, 342, 19, 35],⟨areaIndex (0,5,8),true,(11611/100000)⟩⟩, .regular ⟨.polynomial 29,[6, 340],⟨areaIndex (2,3,5),true,(21961/31250)⟩⟩,
   .regular ⟨.polynomial 30,[376, 1, 344],⟨areaIndex (0,4,5),true,(30211/100000)⟩⟩, .regular ⟨.polynomial 31,[4, 374, 341],⟨areaIndex (0,5,9),true,(521047/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 4, 346],⟨areaIndex (2,4,5),true,(361199/1000000)⟩⟩, .regular ⟨.polynomial 36,[351, 12, 344],⟨areaIndex (3,5,7),true,(323531/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(323531/1000000)⟩, ⟨areaIndex (2,4,5),true,(361199/1000000)⟩, ⟨areaIndex (0,5,9),true,(521047/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(30211/100000)⟩, ⟨areaIndex (2,3,5),true,(21961/31250)⟩, ⟨areaIndex (0,5,8),true,(11611/100000)⟩,
   ⟨areaIndex (2,5,8),true,(126729/1000000)⟩, ⟨areaIndex (0,5,7),true,(335047/1000000)⟩, ⟨areaIndex (3,5,7),false,(314687/500000)⟩,
   ⟨areaIndex (2,5,7),true,(15489/100000)⟩, ⟨areaIndex (0,1,7),true,(55193/500000)⟩, ⟨areaIndex (2,7,8),true,(51451/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 38,[348, 12, 345],⟨areaIndex (4,5,7),true,(285651/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 362, 366, 2, 15],⟨areaIndex (2,5,7),true,(154893/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 345, 4, 350, 19],⟨areaIndex (0,5,8),true,(58071/500000)⟩⟩, .regular ⟨.polynomial 40,[7, 348, 1, 355, 11],⟨areaIndex (2,5,8),true,(12673/100000)⟩⟩,
   .regular ⟨.polynomial 47,[3, 367, 348, 28, 23, 369, 299],⟨areaIndex (4,7,9),true,(4653/50000)⟩⟩, .regular ⟨.polynomial 49,[357, 27, 348, 29, 25, 34, 20],⟨areaIndex (3,8,9),true,(2997/20000)⟩⟩,
   .regular ⟨.polynomial 41,[392, 354, 10, 386, 22, 361, 346],⟨areaIndex (2,4,8),true,(70743/500000)⟩⟩, .regular ⟨.polynomial 50,[27, 387, 9, 362, 33, 355, 347],⟨areaIndex (4,8,9),true,(30347/250000)⟩⟩,
   .regular ⟨.polynomial 42,[399, 352, 379, 10, 18, 28, 340],⟨areaIndex (0,3,7),true,(105987/1000000)⟩⟩, .regular ⟨.polynomial 15,[33, 353, 370, 29, 374, 28, 27],⟨areaIndex (3,4,7),true,(25719/200000)⟩⟩,
   .regular ⟨.polynomial 44,[390, 7, 358],⟨areaIndex (0,4,5),true,(151071/500000)⟩⟩, .regular ⟨.polynomial 19,[376, 372, 1],⟨areaIndex (2,3,4),true,(62919/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(62919/200000)⟩, ⟨areaIndex (0,4,5),true,(151071/500000)⟩, ⟨areaIndex (3,4,7),true,(25719/200000)⟩,
   ⟨areaIndex (0,3,7),true,(105987/1000000)⟩, ⟨areaIndex (4,8,9),true,(30347/250000)⟩, ⟨areaIndex (2,4,8),true,(70743/500000)⟩,
   ⟨areaIndex (3,8,9),true,(2997/20000)⟩, ⟨areaIndex (4,7,9),true,(4653/50000)⟩, ⟨areaIndex (2,5,8),true,(12673/100000)⟩,
   ⟨areaIndex (0,5,8),true,(58071/500000)⟩, ⟨areaIndex (2,5,7),true,(154893/1000000)⟩, ⟨areaIndex (4,5,7),true,(285651/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 45,[5, 8, 360],⟨areaIndex (2,4,5),true,(5644/15625)⟩⟩, .regular ⟨.polynomial 20,[11, 372, 357],⟨areaIndex (2,5,9),true,(340893/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[366, 8, 357],⟨areaIndex (3,5,9),true,(6717/20000)⟩⟩, .regular ⟨.polynomial 22,[363, 7, 358],⟨areaIndex (4,5,9),true,(76847/250000)⟩⟩,
   .regular ⟨.polynomial 23,[0],⟨areaIndex (2,5,9),false,(173153/250000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (4,5,9),false,(659107/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (0,2,5),true,(151071/500000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,3,4),false,(9981/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[358, 368, 17, 400, 11, 10, 20],⟨areaIndex (3,7,8),true,(68783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[1, 11, 382, 386, 413, 412, 411],⟨areaIndex (0,1,7),true,(110387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[349, 17, 381, 383, 3, 11, 24],⟨areaIndex (0,5,7),true,(167563/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[5, 366, 15, 371, 12, 25],⟨areaIndex (0,5,8),true,(116151/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(116151/1000000)⟩, ⟨areaIndex (0,5,7),true,(167563/500000)⟩, ⟨areaIndex (0,1,7),true,(110387/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(68783/500000)⟩, ⟨areaIndex (2,3,4),false,(9981/15625)⟩, ⟨areaIndex (0,2,5),true,(151071/500000)⟩,
   ⟨areaIndex (4,5,9),false,(659107/1000000)⟩, ⟨areaIndex (2,5,9),false,(173153/250000)⟩, ⟨areaIndex (4,5,9),true,(76847/250000)⟩,
   ⟨areaIndex (3,5,9),true,(6717/20000)⟩, ⟨areaIndex (2,5,9),true,(340893/1000000)⟩, ⟨areaIndex (2,4,5),true,(5644/15625)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 30,[404, 0, 372],⟨areaIndex (0,4,5),true,(302151/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 402, 369],⟨areaIndex (0,5,9),true,(260563/500000)⟩⟩,
   .regular ⟨.polynomial 36,[378, 5, 371],⟨areaIndex (3,5,7),true,(161783/500000)⟩⟩, .regular ⟨.polynomial 39,[2, 370, 1, 375, 9],⟨areaIndex (0,5,8),true,(29041/250000)⟩⟩,
   .regular ⟨.polynomial 42,[419, 372, 399, 2, 6, 13, 360],⟨areaIndex (0,3,7),true,(106001/1000000)⟩⟩, .regular ⟨.polynomial 15,[17, 373, 390, 14, 394, 13, 12],⟨areaIndex (3,4,7),true,(32153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[368, 378, 2, 410, 1, 0, 3],⟨areaIndex (3,7,8),true,(8599/62500)⟩⟩, .regular ⟨.polynomial 36,[383, 0, 376],⟨areaIndex (3,5,7),true,(5056/15625)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(5056/15625)⟩, ⟨areaIndex (3,7,8),true,(8599/62500)⟩, ⟨areaIndex (3,4,7),true,(32153/250000)⟩,
   ⟨areaIndex (0,3,7),true,(106001/1000000)⟩, ⟨areaIndex (0,5,8),true,(29041/250000)⟩, ⟨areaIndex (3,5,7),true,(161783/500000)⟩,
   ⟨areaIndex (0,5,9),true,(260563/500000)⟩, ⟨areaIndex (0,4,5),true,(302151/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(5056/15625)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlStage0
