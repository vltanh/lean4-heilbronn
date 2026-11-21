module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7482/15625)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((1165687/2000000),(164473/200000)), ((128203/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((472133/1000000),(435477/500000)), ((42367/250000),(158127/250000)), ((131993/1000000),(750337/2000000)), ((24831/50000),(13858/15625)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(410748387601/500000000000)⟩, ⟨areaIndex (2,4,9),false,(1084388966221/2000000000000)⟩, ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(946244069887/2000000000000)⟩, ⟨areaIndex (1,8,9),false,(395008839493/500000000000)⟩, ⟨areaIndex (1,5,9),false,(95719627307/100000000000)⟩,
   ⟨areaIndex (1,5,8),false,(2270097899/6250000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,8),false,(660399356169/2000000000000)⟩,
   ⟨areaIndex (0,4,5),false,(144758772801/200000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(40696611509/62500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(49241424861/500000000000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(13616156523/100000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(212737502999/400000000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(164621738291/400000000000)⟩, ⟨areaIndex (1,3,8),true,(998586423/5000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(156737185353/250000000000)⟩, ⟨areaIndex (1,3,4),true,(216689699/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(915611033779/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(167083947923/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(325774901311/2000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (410748387601/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (1084388966221/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (946244069887/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (395008839493/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (2270097899/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (49241424861/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (13616156523/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (212737502999/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (164621738291/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (998586423/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (915611033779/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (325774901311/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 5 2 3 4 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 0 5 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 7 1 2 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 8 0 1 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 5 8 2 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 5 9 2 3 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,5,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,5,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,2,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,4,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,5,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,5,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (3,5,9) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (4,5,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 0 3 4 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 5 0 1 4 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 3 5 0 2 4 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 5 9 0 1 3 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 9 2 3 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,3,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,6,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,3,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,8,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,3,6) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 8 2 3 4 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (2,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 4 3 5 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,0,4,6,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 36, 34],⟨areaIndex (3,4,7),false,(287123/1000000)⟩⟩, .regular ⟨.polynomial 1,[21, 19, 15],⟨areaIndex (4,5,9),true,(142241/500000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 47, 63, 51, 14],⟨areaIndex (1,2,5),true,(8087/62500)⟩⟩, .regular ⟨.polynomial 3,[62, 37, 61, 39, 6],⟨areaIndex (0,2,7),true,(6227/40000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 38, 40, 39, 7],⟨areaIndex (2,5,7),true,(240959/1000000)⟩⟩, .regular ⟨.polynomial 5,[48, 19, 45, 30, 11],⟨areaIndex (3,8,9),true,(122573/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 3, 40, 51, 42, 48, 9],⟨areaIndex (1,5,7),true,(229569/1000000)⟩⟩, .regular ⟨.polynomial 7,[22, 65, 57, 42, 58, 41, 8],⟨areaIndex (0,5,7),true,(43521/200000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 29, 53, 42, 5, 37, 10],⟨areaIndex (1,4,7),true,(77257/500000)⟩⟩, .regular ⟨.polynomial 9,[72, 29, 54, 63, 70, 37, 20],⟨areaIndex (1,4,8),true,(94169/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 26, 44, 35, 46, 30, 9],⟨areaIndex (2,5,8),true,(75307/500000)⟩⟩, .regular ⟨.polynomial 11,[50, 26, 45, 35, 47, 9, 11],⟨areaIndex (3,4,7),true,(763/8000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(763/8000)⟩, ⟨areaIndex (2,5,8),true,(75307/500000)⟩, ⟨areaIndex (1,4,8),true,(94169/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(77257/500000)⟩, ⟨areaIndex (0,5,7),true,(43521/200000)⟩, ⟨areaIndex (1,5,7),true,(229569/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(122573/1000000)⟩, ⟨areaIndex (2,5,7),true,(240959/1000000)⟩, ⟨areaIndex (0,2,7),true,(6227/40000)⟩,
   ⟨areaIndex (1,2,5),true,(8087/62500)⟩, ⟨areaIndex (4,5,9),true,(142241/500000)⟩, ⟨areaIndex (3,4,7),false,(287123/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[8, 69, 48],⟨areaIndex (0,2,3),true,(13667/40000)⟩⟩, .regular ⟨.polynomial 13,[5, 63, 28],⟨areaIndex (0,5,9),true,(80721/200000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 48, 2],⟨areaIndex (2,3,4),true,(2251/8000)⟩⟩, .regular ⟨.polynomial 15,[40, 9, 29],⟨areaIndex (3,5,9),true,(308573/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[65],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 17,[72],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 18,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 18,[57],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (2,4,5),false,(5749/8000)⟩⟩, .regular ⟨.polynomial 19,[56],⟨areaIndex (2,3,4),false,(468157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[32, 44, 72, 79, 86, 71, 69],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[32, 43, 75, 77, 83, 14, 16],⟨areaIndex (1,7,8),true,(118451/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(118451/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (2,3,4),false,(468157/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(5749/8000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(308573/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(2251/8000)⟩, ⟨areaIndex (0,5,9),true,(80721/200000)⟩, ⟨areaIndex (0,2,3),true,(13667/40000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[33, 44, 76, 78, 20, 58, 19],⟨areaIndex (2,7,8),true,(1876/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[34, 45, 77, 79, 82, 13, 51],⟨areaIndex (3,7,8),true,(29301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[35, 46, 78, 80, 82, 53, 10],⟨areaIndex (3,8,9),true,(144597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[34, 63, 71, 4, 17, 60, 55],⟨areaIndex (4,7,8),true,(4947/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[32, 41, 69, 4, 74, 56, 55],⟨areaIndex (3,4,7),true,(2689/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 0, 63, 65, 93, 92, 91],⟨areaIndex (0,1,7),true,(30607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 1, 64, 66, 17, 88],⟨areaIndex (0,2,7),true,(158817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 2, 65, 67, 14, 76, 73],⟨areaIndex (1,5,7),true,(93613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 3, 66, 68, 13, 62],⟨areaIndex (3,5,7),false,(132043/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 4, 67, 69, 12, 13],⟨areaIndex (4,5,7),false,(493901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[13, 54, 23, 67, 35, 34],⟨areaIndex (2,8,9),false,(328323/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[36, 54, 66, 69, 17, 90, 21],⟨areaIndex (0,5,7),true,(75093/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(75093/250000)⟩, ⟨areaIndex (2,8,9),false,(328323/500000)⟩, ⟨areaIndex (4,5,7),false,(493901/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(132043/250000)⟩, ⟨areaIndex (1,5,7),true,(93613/250000)⟩, ⟨areaIndex (0,2,7),true,(158817/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(30607/250000)⟩, ⟨areaIndex (3,4,7),true,(2689/25000)⟩, ⟨areaIndex (4,7,8),true,(4947/50000)⟩,
   ⟨areaIndex (3,8,9),true,(144597/1000000)⟩, ⟨areaIndex (3,7,8),true,(29301/250000)⟩, ⟨areaIndex (2,7,8),true,(1876/15625)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 49, 67, 11, 21, 64, 63],⟨areaIndex (3,4,7),true,(119679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 53, 11, 62, 100, 98, 7],⟨areaIndex (0,1,8),true,(2799/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 54, 10, 58, 96, 20, 7],⟨areaIndex (0,2,8),true,(239191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 55, 11, 59, 94, 3],⟨areaIndex (0,5,8),true,(109093/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 56],⟨areaIndex (2,3,5),true,(359957/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 98, 77],⟨areaIndex (0,2,3),true,(344817/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[96, 2, 62],⟨areaIndex (0,4,5),true,(295093/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 93, 58],⟨areaIndex (0,5,9),true,(121593/250000)⟩⟩,
   .regular ⟨.polynomial 24,[21, 88, 80],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 0,[81, 79, 8],⟨areaIndex (2,3,4),true,(305679/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[71, 20, 62],⟨areaIndex (3,5,7),true,(75801/250000)⟩⟩, .regular ⟨.polynomial 26,[72, 20, 61],⟨areaIndex (3,5,9),true,(330597/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(330597/1000000)⟩, ⟨areaIndex (3,5,7),true,(75801/250000)⟩, ⟨areaIndex (2,3,4),true,(305679/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,5,9),true,(121593/250000)⟩, ⟨areaIndex (0,4,5),true,(295093/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(344817/1000000)⟩, ⟨areaIndex (2,3,5),true,(359957/500000)⟩, ⟨areaIndex (0,5,8),true,(109093/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(239191/1000000)⟩, ⟨areaIndex (0,1,8),true,(2799/25000)⟩, ⟨areaIndex (3,4,7),true,(119679/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[68, 20, 64],⟨areaIndex (4,5,7),true,(14247/50000)⟩⟩, .regular ⟨.polynomial 3,[7, 83, 107, 85, 27],⟨areaIndex (0,2,7),true,(79721/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 82, 87, 85, 31],⟨areaIndex (2,4,6),true,(97471/500000)⟩⟩, .regular ⟨.polynomial 4,[10, 85, 87, 86, 29],⟨areaIndex (2,5,7),true,(248663/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[89, 86, 88, 1, 30],⟨areaIndex (2,6,7),true,(94149/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 83, 98, 7, 34],⟨areaIndex (1,3,4),true,(60539/250000)⟩⟩,
   .regular ⟨.polynomial 31,[112, 84, 11, 8, 33],⟨areaIndex (0,3,4),true,(184769/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 71, 19, 75, 21],⟨areaIndex (0,5,8),true,(28031/250000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 72, 4, 81, 23],⟨areaIndex (2,5,8),true,(85273/500000)⟩⟩, .regular ⟨.polynomial 34,[2, 0, 85, 39, 111, 16, 36],⟨areaIndex (0,3,8),true,(173123/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[120, 83, 112, 103, 20, 88, 69],⟨areaIndex (1,4,8),true,(11911/125000)⟩⟩, .regular ⟨.polynomial 36,[117, 84, 113, 18, 20, 89, 70],⟨areaIndex (2,4,8),true,(74859/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(74859/500000)⟩, ⟨areaIndex (1,4,8),true,(11911/125000)⟩, ⟨areaIndex (0,3,8),true,(173123/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(85273/500000)⟩, ⟨areaIndex (0,5,8),true,(28031/250000)⟩, ⟨areaIndex (0,3,4),true,(184769/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(60539/250000)⟩, ⟨areaIndex (2,6,7),true,(94149/1000000)⟩, ⟨areaIndex (2,5,7),true,(248663/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(97471/500000)⟩, ⟨areaIndex (0,2,7),true,(79721/500000)⟩, ⟨areaIndex (4,5,7),true,(14247/50000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[15, 11, 105, 94, 43, 23, 41],⟨areaIndex (1,4,7),true,(48913/250000)⟩⟩, .regular ⟨.polynomial 37,[124, 76, 105, 17, 31, 13, 66],⟨areaIndex (0,3,7),true,(53089/500000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 77, 92, 93, 97, 84, 43],⟨areaIndex (4,7,9),true,(95411/1000000)⟩⟩, .regular ⟨.polynomial 12,[13, 1, 99],⟨areaIndex (0,2,3),true,(17931/50000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 8, 89],⟨areaIndex (0,3,5),true,(378247/1000000)⟩⟩, .regular ⟨.polynomial 40,[3, 115, 87],⟨areaIndex (0,3,9),true,(146089/500000)⟩⟩,
   .regular ⟨.polynomial 41,[120, 10, 86],⟨areaIndex (0,4,5),true,(74531/250000)⟩⟩, .regular ⟨.polynomial 42,[103, 14, 90],⟨areaIndex (2,3,6),true,(280149/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (0,2,5),true,(74531/250000)⟩⟩, .regular ⟨.polynomial 18,[28],⟨areaIndex (3,4,5),false,(140043/500000)⟩⟩,
   .regular ⟨.polynomial 19,[24],⟨areaIndex (2,4,5),false,(694321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[81, 93, 121, 9, 135, 26, 118],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (2,4,5),false,(694321/1000000)⟩, ⟨areaIndex (3,4,5),false,(140043/500000)⟩,
   ⟨areaIndex (0,2,5),true,(74531/250000)⟩, ⟨areaIndex (2,3,6),true,(280149/1000000)⟩, ⟨areaIndex (0,4,5),true,(74531/250000)⟩,
   ⟨areaIndex (0,3,9),true,(146089/500000)⟩, ⟨areaIndex (0,3,5),true,(378247/1000000)⟩, ⟨areaIndex (0,2,3),true,(17931/50000)⟩,
   ⟨areaIndex (4,7,9),true,(95411/1000000)⟩, ⟨areaIndex (0,3,7),true,(53089/500000)⟩, ⟨areaIndex (1,4,7),true,(48913/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[81, 92, 16, 126, 135, 18, 117],⟨areaIndex (1,3,8),true,(240787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[82, 93, 17, 127, 43, 12, 41],⟨areaIndex (1,7,8),true,(166153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[83, 94, 18, 128, 24, 108, 22],⟨areaIndex (2,7,8),true,(60769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[84, 95, 19, 129, 13, 38, 28],⟨areaIndex (3,7,8),true,(26717/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[85, 96, 20, 130, 10, 103, 28],⟨areaIndex (3,8,9),true,(149121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[84, 113, 121, 5, 18, 17, 105],⟨areaIndex (4,7,8),true,(100907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[56, 41, 112, 114, 14, 136],⟨areaIndex (0,2,7),true,(162183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[57, 42, 113, 115, 11, 28],⟨areaIndex (2,6,7),true,(94377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[58, 43, 114, 116, 9, 10],⟨areaIndex (4,5,7),false,(94821/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[10, 101, 24, 21, 82, 81],⟨areaIndex (2,8,9),false,(321429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[83, 19, 113, 116, 13, 15, 38],⟨areaIndex (0,5,7),true,(330413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 96, 114, 8, 37, 111, 110],⟨areaIndex (3,4,7),true,(123767/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(123767/1000000)⟩, ⟨areaIndex (0,5,7),true,(330413/1000000)⟩, ⟨areaIndex (2,8,9),false,(321429/500000)⟩,
   ⟨areaIndex (4,5,7),false,(94821/200000)⟩, ⟨areaIndex (2,6,7),true,(94377/1000000)⟩, ⟨areaIndex (0,2,7),true,(162183/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(100907/1000000)⟩, ⟨areaIndex (3,8,9),true,(149121/1000000)⟩, ⟨areaIndex (3,7,8),true,(26717/200000)⟩,
   ⟨areaIndex (2,7,8),true,(60769/500000)⟩, ⟨areaIndex (1,7,8),true,(166153/1000000)⟩, ⟨areaIndex (1,3,8),true,(240787/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[51, 100, 8, 109, 19, 1],⟨areaIndex (0,5,8),true,(6239/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 101, 7, 105, 147, 146, 55],⟨areaIndex (0,1,8),true,(112481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 102, 8, 106, 144, 17, 7],⟨areaIndex (0,2,8),true,(49821/200000)⟩⟩, .regular ⟨.polynomial 20,[12, 103],⟨areaIndex (2,3,5),true,(180347/250000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 26, 124],⟨areaIndex (0,2,3),true,(361361/1000000)⟩⟩, .regular ⟨.polynomial 43,[31, 4, 114],⟨areaIndex (0,3,5),true,(390903/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 140, 105],⟨areaIndex (0,5,9),true,(516413/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 135, 127],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 133, 105],⟨areaIndex (1,8,9),true,(352153/1000000)⟩⟩, .regular ⟨.polynomial 0,[129, 127, 9],⟨areaIndex (2,3,4),true,(309767/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[130, 14, 117],⟨areaIndex (2,3,6),true,(280377/1000000)⟩⟩, .regular ⟨.polynomial 25,[120, 19, 111],⟨areaIndex (3,5,7),true,(63917/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(63917/200000)⟩, ⟨areaIndex (2,3,6),true,(280377/1000000)⟩, ⟨areaIndex (2,3,4),true,(309767/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(352153/1000000)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩, ⟨areaIndex (0,5,9),true,(516413/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(390903/1000000)⟩, ⟨areaIndex (0,2,3),true,(361361/1000000)⟩, ⟨areaIndex (2,3,5),true,(180347/250000)⟩,
   ⟨areaIndex (0,2,8),true,(49821/200000)⟩, ⟨areaIndex (0,1,8),true,(112481/1000000)⟩, ⟨areaIndex (0,5,8),true,(6239/50000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[121, 19, 110],⟨areaIndex (3,5,9),true,(335121/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 131, 155, 133, 75],⟨areaIndex (0,2,7),true,(20341/125000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 130, 3, 133, 79],⟨areaIndex (2,4,6),true,(24521/125000)⟩⟩, .regular ⟨.polynomial 4,[11, 133, 135, 134, 77],⟨areaIndex (2,5,7),true,(62239/250000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 134, 136, 1, 78],⟨areaIndex (2,6,7),true,(47333/500000)⟩⟩, .regular ⟨.polynomial 46,[11, 117, 18, 126, 68],⟨areaIndex (0,5,8),true,(3969/31250)⟩⟩,
   .regular ⟨.polynomial 33,[14, 118, 2, 127, 69],⟨areaIndex (2,5,8),true,(170857/1000000)⟩⟩, .regular ⟨.polynomial 5,[30, 117, 10, 128, 109],⟨areaIndex (3,8,9),true,(7591/50000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 2, 134, 17, 16, 158, 33],⟨areaIndex (0,3,8),true,(37331/200000)⟩⟩, .regular ⟨.polynomial 35,[167, 130, 159, 150, 19, 135, 116],⟨areaIndex (1,4,8),true,(95343/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[164, 131, 160, 18, 19, 136, 117],⟨areaIndex (2,4,8),true,(150921/1000000)⟩⟩, .regular ⟨.polynomial 37,[170, 122, 151, 16, 77, 10, 112],⟨areaIndex (0,3,7),true,(4387/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(4387/40000)⟩, ⟨areaIndex (2,4,8),true,(150921/1000000)⟩, ⟨areaIndex (1,4,8),true,(95343/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(37331/200000)⟩, ⟨areaIndex (3,8,9),true,(7591/50000)⟩, ⟨areaIndex (2,5,8),true,(170857/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3969/31250)⟩, ⟨areaIndex (2,6,7),true,(47333/500000)⟩, ⟨areaIndex (2,5,7),true,(62239/250000)⟩,
   ⟨areaIndex (2,4,6),true,(24521/125000)⟩, ⟨areaIndex (0,2,7),true,(20341/125000)⟩, ⟨areaIndex (3,5,9),true,(335121/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[14, 123, 138, 139, 143, 130, 89],⟨areaIndex (4,7,9),true,(95831/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 1, 145],⟨areaIndex (0,2,3),true,(365403/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 8, 135],⟨areaIndex (0,3,5),true,(406663/1000000)⟩⟩, .regular ⟨.polynomial 41,[165, 9, 131],⟨areaIndex (0,4,5),true,(19563/62500)⟩⟩,
   .regular ⟨.polynomial 42,[148, 11, 135],⟨areaIndex (2,3,6),true,(140333/500000)⟩⟩, .regular ⟨.polynomial 48,[147, 144, 4],⟨areaIndex (2,4,9),true,(281831/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[139, 10, 128],⟨areaIndex (3,5,9),true,(16891/50000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (0,2,5),true,(19563/62500)⟩⟩,
   .regular ⟨.polynomial 18,[28],⟨areaIndex (3,4,5),false,(69653/250000)⟩⟩, .regular ⟨.polynomial 19,[23],⟨areaIndex (2,4,5),false,(690233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[128, 140, 168, 10, 182, 26, 165],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[128, 139, 17, 173, 21, 153, 19],⟨areaIndex (2,7,8),true,(60999/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(60999/500000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (2,4,5),false,(690233/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(69653/250000)⟩, ⟨areaIndex (0,2,5),true,(19563/62500)⟩, ⟨areaIndex (3,5,9),true,(16891/50000)⟩,
   ⟨areaIndex (2,4,9),true,(281831/1000000)⟩, ⟨areaIndex (2,3,6),true,(140333/500000)⟩, ⟨areaIndex (0,4,5),true,(19563/62500)⟩,
   ⟨areaIndex (0,3,5),true,(406663/1000000)⟩, ⟨areaIndex (0,2,3),true,(365403/1000000)⟩, ⟨areaIndex (4,7,9),true,(95831/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[129, 140, 18, 174, 12, 36, 24],⟨areaIndex (3,7,8),true,(139119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[128, 157, 165, 2, 15, 14, 149],⟨areaIndex (4,7,8),true,(4043/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[100, 38, 156, 158, 12, 180],⟨areaIndex (0,2,7),true,(163531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[101, 39, 157, 159, 10, 24],⟨areaIndex (2,6,7),true,(94723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[102, 40, 158, 160, 6, 7],⟨areaIndex (4,5,7),false,(471349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[7, 145, 22, 18, 126, 125],⟨areaIndex (2,8,9),false,(320837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[127, 17, 157, 160, 10, 14, 35],⟨areaIndex (0,5,7),true,(347897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 140, 158, 7, 33, 155, 154],⟨areaIndex (3,4,7),true,(1944/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[95, 144, 7, 153, 17, 1],⟨areaIndex (0,5,8),true,(66431/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 145, 7, 149, 191, 190, 99],⟨areaIndex (0,1,8),true,(22519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 146, 8, 150, 188, 14, 7],⟨areaIndex (0,2,8),true,(126823/500000)⟩⟩, .regular ⟨.polynomial 20,[11, 147],⟨areaIndex (2,3,5),true,(90231/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(90231/125000)⟩, ⟨areaIndex (0,2,8),true,(126823/500000)⟩, ⟨areaIndex (0,1,8),true,(22519/200000)⟩,
   ⟨areaIndex (0,5,8),true,(66431/500000)⟩, ⟨areaIndex (3,4,7),true,(1944/15625)⟩, ⟨areaIndex (0,5,7),true,(347897/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(320837/500000)⟩, ⟨areaIndex (4,5,7),false,(471349/1000000)⟩, ⟨areaIndex (2,6,7),true,(94723/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(163531/1000000)⟩, ⟨areaIndex (4,7,8),true,(4043/40000)⟩, ⟨areaIndex (3,7,8),true,(139119/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[9, 24, 168],⟨areaIndex (0,2,3),true,(183103/500000)⟩⟩, .regular ⟨.polynomial 43,[28, 4, 158],⟨areaIndex (0,3,5),true,(412517/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 184, 149],⟨areaIndex (0,5,9),true,(533897/1000000)⟩⟩, .regular ⟨.polynomial 24,[16, 179, 171],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[172, 170, 8],⟨areaIndex (2,3,4),true,(19401/62500)⟩⟩, .regular ⟨.polynomial 45,[173, 13, 160],⟨areaIndex (2,3,6),true,(280723/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[163, 17, 154],⟨areaIndex (3,5,7),true,(325119/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 173, 197, 175, 117],⟨areaIndex (0,2,7),true,(16369/100000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 172, 2, 175, 121],⟨areaIndex (2,4,6),true,(98219/500000)⟩⟩, .regular ⟨.polynomial 4,[9, 175, 177, 176, 119],⟨areaIndex (2,5,7),true,(249047/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 176, 178, 1, 120],⟨areaIndex (2,6,7),true,(23697/250000)⟩⟩, .regular ⟨.polynomial 46,[9, 159, 16, 168, 110],⟨areaIndex (0,5,8),true,(33473/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(33473/250000)⟩, ⟨areaIndex (2,6,7),true,(23697/250000)⟩, ⟨areaIndex (2,5,7),true,(249047/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(98219/500000)⟩, ⟨areaIndex (0,2,7),true,(16369/100000)⟩, ⟨areaIndex (3,5,7),true,(325119/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(280723/1000000)⟩, ⟨areaIndex (2,3,4),true,(19401/62500)⟩, ⟨areaIndex (1,2,3),true,(303879/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(533897/1000000)⟩, ⟨areaIndex (0,3,5),true,(412517/1000000)⟩, ⟨areaIndex (0,2,3),true,(183103/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[12, 160, 2, 169, 111],⟨areaIndex (2,5,8),true,(85477/500000)⟩⟩, .regular ⟨.polynomial 47,[8, 1, 175, 14, 13, 199, 27],⟨areaIndex (0,3,8),true,(3833/20000)⟩⟩,
   .regular ⟨.polynomial 49,[171, 32, 160, 9, 31, 39, 28],⟨areaIndex (3,8,9),true,(76831/500000)⟩⟩, .regular ⟨.polynomial 35,[209, 172, 201, 192, 17, 177, 158],⟨areaIndex (1,4,8),true,(19071/200000)⟩⟩,
   .regular ⟨.polynomial 36,[206, 173, 202, 16, 17, 178, 159],⟨areaIndex (2,4,8),true,(3029/20000)⟩⟩, .regular ⟨.polynomial 37,[212, 164, 193, 14, 119, 34, 154],⟨areaIndex (0,3,7),true,(111719/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 165, 180, 181, 185, 172, 131],⟨areaIndex (4,7,9),true,(95897/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 1, 187],⟨areaIndex (0,2,3),true,(368409/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 8, 177],⟨areaIndex (0,3,5),true,(209271/500000)⟩⟩, .regular ⟨.polynomial 41,[207, 9, 173],⟨areaIndex (0,4,5),true,(79973/250000)⟩⟩,
   .regular ⟨.polynomial 42,[190, 11, 177],⟨areaIndex (2,3,6),true,(70197/250000)⟩⟩, .regular ⟨.polynomial 48,[189, 186, 4],⟨areaIndex (2,4,9),true,(281897/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(281897/1000000)⟩, ⟨areaIndex (2,3,6),true,(70197/250000)⟩, ⟨areaIndex (0,4,5),true,(79973/250000)⟩,
   ⟨areaIndex (0,3,5),true,(209271/500000)⟩, ⟨areaIndex (0,2,3),true,(368409/1000000)⟩, ⟨areaIndex (4,7,9),true,(95897/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(111719/1000000)⟩, ⟨areaIndex (2,4,8),true,(3029/20000)⟩, ⟨areaIndex (1,4,8),true,(19071/200000)⟩,
   ⟨areaIndex (3,8,9),true,(76831/500000)⟩, ⟨areaIndex (0,3,8),true,(3833/20000)⟩, ⟨areaIndex (2,5,8),true,(85477/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 15,[181, 9, 170],⟨areaIndex (3,5,9),true,(169831/500000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (0,2,5),true,(79973/250000)⟩⟩,
   .regular ⟨.polynomial 18,[26],⟨areaIndex (3,4,5),false,(34769/125000)⟩⟩, .regular ⟨.polynomial 19,[22],⟨areaIndex (2,4,5),false,(43099/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[170, 182, 210, 10, 224, 24, 207],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[170, 181, 17, 215, 21, 195, 19],⟨areaIndex (2,7,8),true,(122133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[171, 182, 18, 216, 12, 34, 23],⟨areaIndex (3,7,8),true,(141487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[170, 199, 207, 2, 15, 14, 191],⟨areaIndex (4,7,8),true,(25287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[142, 36, 198, 200, 12, 222],⟨areaIndex (0,2,7),true,(5129/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[143, 37, 199, 201, 10, 24],⟨areaIndex (2,6,7),true,(94801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[144, 38, 200, 202, 6, 7],⟨areaIndex (4,5,7),false,(235433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[7, 187, 22, 18, 168, 167],⟨areaIndex (2,8,9),false,(128293/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(128293/200000)⟩, ⟨areaIndex (4,5,7),false,(235433/500000)⟩, ⟨areaIndex (2,6,7),true,(94801/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(5129/31250)⟩, ⟨areaIndex (4,7,8),true,(25287/250000)⟩, ⟨areaIndex (3,7,8),true,(141487/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(122133/1000000)⟩, ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (2,4,5),false,(43099/62500)⟩,
   ⟨areaIndex (3,4,5),false,(34769/125000)⟩, ⟨areaIndex (0,2,5),true,(79973/250000)⟩, ⟨areaIndex (3,5,9),true,(169831/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[169, 17, 199, 202, 10, 14, 33],⟨areaIndex (0,5,7),true,(356599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 182, 200, 7, 32, 197, 196],⟨areaIndex (3,4,7),true,(124521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[137, 186, 7, 195, 17, 1],⟨areaIndex (0,5,8),true,(68243/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 187, 7, 191, 233, 232, 141],⟨areaIndex (0,1,8),true,(22523/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 188, 8, 192, 230, 14, 7],⟨areaIndex (0,2,8),true,(255591/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 189],⟨areaIndex (2,3,5),true,(721983/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 24, 210],⟨areaIndex (0,2,3),true,(368847/1000000)⟩⟩, .regular ⟨.polynomial 43,[29, 4, 200],⟨areaIndex (0,3,5),true,(26321/62500)⟩⟩,
   .regular ⟨.polynomial 23,[7, 226, 191],⟨areaIndex (0,5,9),true,(542599/1000000)⟩⟩, .regular ⟨.polynomial 24,[16, 221, 213],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩,
   .regular ⟨.polynomial 0,[214, 212, 8],⟨areaIndex (2,3,4),true,(310521/1000000)⟩⟩, .regular ⟨.polynomial 45,[215, 13, 202],⟨areaIndex (2,3,6),true,(280801/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(280801/1000000)⟩, ⟨areaIndex (2,3,4),true,(310521/1000000)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩,
   ⟨areaIndex (0,5,9),true,(542599/1000000)⟩, ⟨areaIndex (0,3,5),true,(26321/62500)⟩, ⟨areaIndex (0,2,3),true,(368847/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(721983/1000000)⟩, ⟨areaIndex (0,2,8),true,(255591/1000000)⟩, ⟨areaIndex (0,1,8),true,(22523/200000)⟩,
   ⟨areaIndex (0,5,8),true,(68243/500000)⟩, ⟨areaIndex (3,4,7),true,(124521/1000000)⟩, ⟨areaIndex (0,5,7),true,(356599/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 25,[205, 17, 196],⟨areaIndex (3,5,7),true,(327487/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 215, 239, 217, 159],⟨areaIndex (0,2,7),true,(32843/200000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 214, 2, 217, 163],⟨areaIndex (2,4,6),true,(98247/500000)⟩⟩, .regular ⟨.polynomial 4,[9, 217, 219, 218, 161],⟨areaIndex (2,5,7),true,(124537/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 218, 220, 1, 162],⟨areaIndex (2,6,7),true,(18963/200000)⟩⟩, .regular ⟨.polynomial 46,[9, 201, 16, 210, 152],⟨areaIndex (0,5,8),true,(68471/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 202, 2, 211, 153],⟨areaIndex (2,5,8),true,(85491/500000)⟩⟩, .regular ⟨.polynomial 47,[8, 1, 217, 14, 13, 241, 27],⟨areaIndex (0,3,8),true,(6047/31250)⟩⟩,
   .regular ⟨.polynomial 49,[213, 32, 202, 9, 31, 39, 28],⟨areaIndex (3,8,9),true,(77247/500000)⟩⟩, .regular ⟨.polynomial 35,[251, 214, 243, 234, 17, 219, 200],⟨areaIndex (1,4,8),true,(95357/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[248, 215, 244, 16, 17, 220, 201],⟨areaIndex (2,4,8),true,(151669/1000000)⟩⟩, .regular ⟨.polynomial 37,[254, 206, 235, 14, 161, 34, 196],⟨areaIndex (0,3,7),true,(141/1250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(141/1250)⟩, ⟨areaIndex (2,4,8),true,(151669/1000000)⟩, ⟨areaIndex (1,4,8),true,(95357/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(77247/500000)⟩, ⟨areaIndex (0,3,8),true,(6047/31250)⟩, ⟨areaIndex (2,5,8),true,(85491/500000)⟩,
   ⟨areaIndex (0,5,8),true,(68471/500000)⟩, ⟨areaIndex (2,6,7),true,(18963/200000)⟩, ⟨areaIndex (2,5,7),true,(124537/500000)⟩,
   ⟨areaIndex (2,4,6),true,(98247/500000)⟩, ⟨areaIndex (0,2,7),true,(32843/200000)⟩, ⟨areaIndex (3,5,7),true,(327487/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[13, 207, 222, 223, 227, 214, 173],⟨areaIndex (4,7,9),true,(23977/250000)⟩⟩, .regular ⟨.polynomial 12,[11, 1, 229],⟨areaIndex (0,2,3),true,(74003/200000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 8, 219],⟨areaIndex (0,3,5),true,(211723/500000)⟩⟩, .regular ⟨.polynomial 41,[249, 9, 215],⟨areaIndex (0,4,5),true,(161471/500000)⟩⟩,
   .regular ⟨.polynomial 42,[232, 11, 219],⟨areaIndex (2,3,6),true,(56163/200000)⟩⟩, .regular ⟨.polynomial 48,[231, 228, 4],⟨areaIndex (2,4,9),true,(70477/250000)⟩⟩,
   .regular ⟨.polynomial 15,[223, 9, 212],⟨areaIndex (3,5,9),true,(170247/500000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (0,2,5),true,(161471/500000)⟩⟩,
   .regular ⟨.polynomial 18,[26],⟨areaIndex (3,4,5),false,(278017/1000000)⟩⟩, .regular ⟨.polynomial 19,[22],⟨areaIndex (2,4,5),false,(689479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[212, 224, 252, 10, 266, 24, 249],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[212, 223, 17, 257, 21, 237, 19],⟨areaIndex (2,7,8),true,(30551/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(30551/250000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (2,4,5),false,(689479/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(278017/1000000)⟩, ⟨areaIndex (0,2,5),true,(161471/500000)⟩, ⟨areaIndex (3,5,9),true,(170247/500000)⟩,
   ⟨areaIndex (2,4,9),true,(70477/250000)⟩, ⟨areaIndex (2,3,6),true,(56163/200000)⟩, ⟨areaIndex (0,4,5),true,(161471/500000)⟩,
   ⟨areaIndex (0,3,5),true,(211723/500000)⟩, ⟨areaIndex (0,2,3),true,(74003/200000)⟩, ⟨areaIndex (4,7,9),true,(23977/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[213, 224, 18, 258, 12, 34, 23],⟨areaIndex (3,7,8),true,(71301/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[212, 241, 249, 2, 15, 14, 233],⟨areaIndex (4,7,8),true,(101177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[184, 36, 240, 242, 12, 264],⟨areaIndex (0,2,7),true,(164447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[185, 37, 241, 243, 10, 24],⟨areaIndex (2,6,7),true,(47409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[186, 38, 242, 244, 6, 7],⟨areaIndex (4,5,7),false,(58847/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[7, 229, 22, 18, 210, 209],⟨areaIndex (2,8,9),false,(641427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[211, 17, 241, 244, 10, 14, 33],⟨areaIndex (0,5,7),true,(180309/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 224, 242, 7, 32, 239, 238],⟨areaIndex (3,4,7),true,(62269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[179, 228, 7, 237, 17, 1],⟨areaIndex (0,5,8),true,(138057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 229, 7, 233, 275, 274, 183],⟨areaIndex (0,1,8),true,(112619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 230, 8, 234, 272, 14, 7],⟨areaIndex (0,2,8),true,(256461/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 231],⟨areaIndex (2,3,5),true,(361027/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(361027/500000)⟩, ⟨areaIndex (0,2,8),true,(256461/1000000)⟩, ⟨areaIndex (0,1,8),true,(112619/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(138057/1000000)⟩, ⟨areaIndex (3,4,7),true,(62269/500000)⟩, ⟨areaIndex (0,5,7),true,(180309/500000)⟩,
   ⟨areaIndex (2,8,9),false,(641427/1000000)⟩, ⟨areaIndex (4,5,7),false,(58847/125000)⟩, ⟨areaIndex (2,6,7),true,(47409/500000)⟩,
   ⟨areaIndex (0,2,7),true,(164447/1000000)⟩, ⟨areaIndex (4,7,8),true,(101177/1000000)⟩, ⟨areaIndex (3,7,8),true,(71301/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[9, 24, 252],⟨areaIndex (0,2,3),true,(370247/1000000)⟩⟩, .regular ⟨.polynomial 43,[29, 4, 242],⟨areaIndex (0,3,5),true,(424561/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 268, 233],⟨areaIndex (0,5,9),true,(273309/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 263, 255],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[256, 254, 8],⟨areaIndex (2,3,4),true,(155269/500000)⟩⟩, .regular ⟨.polynomial 45,[257, 13, 244],⟨areaIndex (2,3,6),true,(140409/500000)⟩⟩,
   .regular ⟨.polynomial 25,[247, 17, 238],⟨areaIndex (3,5,7),true,(164301/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 257, 281, 259, 201],⟨areaIndex (0,2,7),true,(164493/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 256, 2, 259, 205],⟨areaIndex (2,4,6),true,(98253/500000)⟩⟩, .regular ⟨.polynomial 4,[9, 259, 261, 260, 203],⟨areaIndex (2,5,7),true,(3892/15625)⟩⟩,
   .regular ⟨.polynomial 29,[4, 260, 262, 1, 204],⟨areaIndex (2,6,7),true,(94821/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 243, 16, 252, 194],⟨areaIndex (0,5,8),true,(138253/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(138253/1000000)⟩, ⟨areaIndex (2,6,7),true,(94821/1000000)⟩, ⟨areaIndex (2,5,7),true,(3892/15625)⟩,
   ⟨areaIndex (2,4,6),true,(98253/500000)⟩, ⟨areaIndex (0,2,7),true,(164493/1000000)⟩, ⟨areaIndex (3,5,7),true,(164301/500000)⟩,
   ⟨areaIndex (2,3,6),true,(140409/500000)⟩, ⟨areaIndex (2,3,4),true,(155269/500000)⟩, ⟨areaIndex (1,2,3),true,(303919/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(273309/500000)⟩, ⟨areaIndex (0,3,5),true,(424561/1000000)⟩, ⟨areaIndex (0,2,3),true,(370247/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 33,[12, 244, 2, 253, 195],⟨areaIndex (2,5,8),true,(170997/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 1, 259, 14, 13, 283, 27],⟨areaIndex (0,3,8),true,(97127/500000)⟩⟩,
   .regular ⟨.polynomial 49,[255, 32, 244, 9, 31, 39, 28],⟨areaIndex (3,8,9),true,(38703/250000)⟩⟩, .regular ⟨.polynomial 35,[293, 256, 285, 276, 17, 261, 242],⟨areaIndex (1,4,8),true,(47679/500000)⟩⟩,
   .regular ⟨.polynomial 36,[290, 257, 286, 16, 17, 262, 243],⟨areaIndex (2,4,8),true,(151769/1000000)⟩⟩, .regular ⟨.polynomial 37,[296, 248, 277, 14, 203, 34, 238],⟨areaIndex (0,3,7),true,(113297/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 249, 264, 265, 269, 256, 215],⟨areaIndex (4,7,9),true,(9591/100000)⟩⟩, .regular ⟨.polynomial 12,[11, 1, 271],⟨areaIndex (0,2,3),true,(37079/100000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 8, 261],⟨areaIndex (0,3,5),true,(425507/1000000)⟩⟩, .regular ⟨.polynomial 41,[291, 9, 257],⟨areaIndex (0,4,5),true,(324253/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[274, 11, 261],⟨areaIndex (2,3,6),true,(280821/1000000)⟩⟩, .regular ⟨.polynomial 48,[273, 270, 4],⟨areaIndex (2,4,9),true,(28191/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(28191/100000)⟩, ⟨areaIndex (2,3,6),true,(280821/1000000)⟩, ⟨areaIndex (0,4,5),true,(324253/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(425507/1000000)⟩, ⟨areaIndex (0,2,3),true,(37079/100000)⟩, ⟨areaIndex (4,7,9),true,(9591/100000)⟩,
   ⟨areaIndex (0,3,7),true,(113297/1000000)⟩, ⟨areaIndex (2,4,8),true,(151769/1000000)⟩, ⟨areaIndex (1,4,8),true,(47679/500000)⟩,
   ⟨areaIndex (3,8,9),true,(38703/250000)⟩, ⟨areaIndex (0,3,8),true,(97127/500000)⟩, ⟨areaIndex (2,5,8),true,(170997/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 15,[265, 9, 254],⟨areaIndex (3,5,9),true,(85203/250000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (0,2,5),true,(324253/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[26],⟨areaIndex (3,4,5),false,(138973/500000)⟩⟩, .regular ⟨.polynomial 19,[22],⟨areaIndex (2,4,5),false,(344731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[254, 266, 294, 10, 308, 24, 291],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[254, 265, 17, 299, 21, 279, 19],⟨areaIndex (2,7,8),true,(122241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[255, 266, 18, 300, 12, 34, 23],⟨areaIndex (3,7,8),true,(35777/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[254, 283, 291, 2, 15, 14, 275],⟨areaIndex (4,7,8),true,(101191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[226, 36, 282, 284, 12, 306],⟨areaIndex (0,2,7),true,(164601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[227, 37, 283, 285, 5, 6],⟨areaIndex (4,5,7),false,(14711/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[6, 270, 21, 17, 251, 250],⟨areaIndex (2,8,9),false,(80177/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[252, 16, 282, 285, 9, 13, 32],⟨areaIndex (0,5,7),true,(181197/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(181197/500000)⟩, ⟨areaIndex (2,8,9),false,(80177/125000)⟩, ⟨areaIndex (4,5,7),false,(14711/31250)⟩,
   ⟨areaIndex (0,2,7),true,(164601/1000000)⟩, ⟨areaIndex (4,7,8),true,(101191/1000000)⟩, ⟨areaIndex (3,7,8),true,(35777/250000)⟩,
   ⟨areaIndex (2,7,8),true,(122241/1000000)⟩, ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (2,4,5),false,(344731/500000)⟩,
   ⟨areaIndex (3,4,5),false,(138973/500000)⟩, ⟨areaIndex (0,2,5),true,(324253/1000000)⟩, ⟨areaIndex (3,5,9),true,(85203/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 265, 283, 6, 31, 280, 279],⟨areaIndex (3,4,7),true,(124541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[220, 269, 6, 278, 16, 1],⟨areaIndex (0,5,8),true,(34683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 270, 6, 274, 312, 12, 5],⟨areaIndex (0,2,8),true,(256843/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 271],⟨areaIndex (2,3,5),true,(722091/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 22, 292],⟨areaIndex (0,2,3),true,(185449/500000)⟩⟩, .regular ⟨.polynomial 43,[27, 3, 282],⟨areaIndex (0,3,5),true,(212993/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 308, 273],⟨areaIndex (0,5,9),true,(274197/500000)⟩⟩, .regular ⟨.polynomial 0,[295, 293, 6],⟨areaIndex (2,3,4),true,(310541/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[285, 13, 276],⟨areaIndex (3,5,7),true,(82277/250000)⟩⟩, .regular ⟨.polynomial 3,[4, 295, 319, 297, 239],⟨areaIndex (0,2,7),true,(164623/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 294, 23, 297, 243],⟨areaIndex (2,4,6),true,(49127/250000)⟩⟩, .regular ⟨.polynomial 4,[7, 297, 299, 298, 241],⟨areaIndex (2,5,7),true,(49819/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(49819/200000)⟩, ⟨areaIndex (2,4,6),true,(49127/250000)⟩, ⟨areaIndex (0,2,7),true,(164623/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(82277/250000)⟩, ⟨areaIndex (2,3,4),true,(310541/1000000)⟩, ⟨areaIndex (0,5,9),true,(274197/500000)⟩,
   ⟨areaIndex (0,3,5),true,(212993/500000)⟩, ⟨areaIndex (0,2,3),true,(185449/500000)⟩, ⟨areaIndex (2,3,5),true,(722091/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(256843/1000000)⟩, ⟨areaIndex (0,5,8),true,(34683/250000)⟩, ⟨areaIndex (3,4,7),true,(124541/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[25, 298, 300, 1, 242],⟨areaIndex (2,6,7),true,(47411/500000)⟩⟩, .regular ⟨.polynomial 46,[7, 281, 13, 290, 232],⟨areaIndex (0,5,8),true,(138817/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 0, 296, 11, 10, 320, 22],⟨areaIndex (0,3,8),true,(19457/100000)⟩⟩, .regular ⟨.polynomial 49,[292, 27, 281, 7, 26, 34, 23],⟨areaIndex (3,8,9),true,(19367/125000)⟩⟩,
   .regular ⟨.polynomial 36,[326, 293, 322, 12, 13, 298, 279],⟨areaIndex (2,4,8),true,(151813/1000000)⟩⟩, .regular ⟨.polynomial 37,[332, 284, 313, 10, 239, 28, 274],⟨areaIndex (0,3,7),true,(11351/100000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 0, 306],⟨areaIndex (0,2,3),true,(371133/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 5, 296],⟨areaIndex (0,3,5),true,(426387/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[326, 6, 292],⟨areaIndex (0,4,5),true,(324817/1000000)⟩⟩, .regular ⟨.polynomial 42,[309, 8, 296],⟨areaIndex (2,3,6),true,(140411/500000)⟩⟩,
   .regular ⟨.polynomial 15,[299, 6, 288],⟨areaIndex (3,5,9),true,(42617/125000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (0,2,5),true,(324817/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(324817/1000000)⟩, ⟨areaIndex (3,5,9),true,(42617/125000)⟩, ⟨areaIndex (2,3,6),true,(140411/500000)⟩,
   ⟨areaIndex (0,4,5),true,(324817/1000000)⟩, ⟨areaIndex (0,3,5),true,(426387/1000000)⟩, ⟨areaIndex (0,2,3),true,(371133/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(11351/100000)⟩, ⟨areaIndex (2,4,8),true,(151813/1000000)⟩, ⟨areaIndex (3,8,9),true,(19367/125000)⟩,
   ⟨areaIndex (0,3,8),true,(19457/100000)⟩, ⟨areaIndex (0,5,8),true,(138817/1000000)⟩, ⟨areaIndex (2,6,7),true,(47411/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 18,[20],⟨areaIndex (3,4,5),false,(277909/1000000)⟩⟩, .regular ⟨.polynomial 19,[17],⟨areaIndex (2,4,5),false,(689459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[287, 298, 12, 332, 16, 312, 14],⟨areaIndex (2,7,8),true,(122259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[288, 299, 13, 333, 9, 26, 18],⟨areaIndex (3,7,8),true,(143327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[287, 316, 324, 35, 48, 11, 308],⟨areaIndex (4,7,8),true,(101197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[259, 28, 315, 317, 10, 339],⟨areaIndex (0,2,7),true,(164669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[260, 29, 316, 318, 4, 5],⟨areaIndex (4,5,7),false,(470743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[284, 48, 314, 317, 7, 10, 24],⟨areaIndex (0,5,7),true,(181583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[251, 300, 4, 309, 12, 0],⟨areaIndex (0,5,8),true,(139023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[252, 301, 5, 310, 25, 7, 319],⟨areaIndex (2,4,8),false,(187803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[253, 302, 6, 311, 12, 318, 21],⟨areaIndex (2,6,8),true,(15799/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 303, 6, 307, 345, 11, 5],⟨areaIndex (0,2,8),true,(16063/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(16063/62500)⟩, ⟨areaIndex (2,6,8),true,(15799/125000)⟩, ⟨areaIndex (2,4,8),false,(187803/500000)⟩,
   ⟨areaIndex (0,5,8),true,(139023/1000000)⟩, ⟨areaIndex (0,5,7),true,(181583/500000)⟩, ⟨areaIndex (4,5,7),false,(470743/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(164669/1000000)⟩, ⟨areaIndex (4,7,8),true,(101197/1000000)⟩, ⟨areaIndex (3,7,8),true,(143327/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(122259/1000000)⟩, ⟨areaIndex (2,4,5),false,(689459/1000000)⟩, ⟨areaIndex (3,4,5),false,(277909/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 20,[9, 304],⟨areaIndex (2,3,5),true,(722109/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 19, 325],⟨areaIndex (0,2,3),true,(371179/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[23, 5, 315],⟨areaIndex (0,3,5),true,(426593/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 341, 306],⟨areaIndex (0,5,9),true,(274583/500000)⟩⟩,
   .regular ⟨.polynomial 25,[317, 12, 308],⟨areaIndex (3,5,7),true,(329327/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 327, 351, 329, 271],⟨areaIndex (0,2,7),true,(82339/500000)⟩⟩,
   .regular ⟨.polynomial 28,[34, 326, 20, 329, 275],⟨areaIndex (2,4,6),true,(196509/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 329, 331, 330, 273],⟨areaIndex (2,5,7),true,(249099/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 312, 12, 321, 263],⟨areaIndex (0,5,8),true,(139059/1000000)⟩⟩, .regular ⟨.polynomial 47,[37, 0, 327, 9, 8, 351, 19],⟨areaIndex (0,3,8),true,(38941/200000)⟩⟩,
   .regular ⟨.polynomial 49,[323, 58, 312, 38, 23, 29, 20],⟨areaIndex (3,8,9),true,(30997/200000)⟩⟩, .regular ⟨.polynomial 36,[357, 324, 353, 10, 11, 329, 310],⟨areaIndex (2,4,8),true,(18979/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(18979/125000)⟩, ⟨areaIndex (3,8,9),true,(30997/200000)⟩, ⟨areaIndex (0,3,8),true,(38941/200000)⟩,
   ⟨areaIndex (0,5,8),true,(139059/1000000)⟩, ⟨areaIndex (2,5,7),true,(249099/1000000)⟩, ⟨areaIndex (2,4,6),true,(196509/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(82339/500000)⟩, ⟨areaIndex (3,5,7),true,(329327/1000000)⟩, ⟨areaIndex (0,5,9),true,(274583/500000)⟩,
   ⟨areaIndex (0,3,5),true,(426593/1000000)⟩, ⟨areaIndex (0,2,3),true,(371179/1000000)⟩, ⟨areaIndex (2,3,5),true,(722109/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 37,[363, 315, 344, 8, 270, 25, 305],⟨areaIndex (0,3,7),true,(113601/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 0, 337],⟨areaIndex (0,2,3),true,(371279/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 5, 327],⟨areaIndex (0,3,5),true,(106691/250000)⟩⟩, .regular ⟨.polynomial 41,[357, 6, 323],⟨areaIndex (0,4,5),true,(325059/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[329, 5, 318],⟨areaIndex (3,5,9),true,(68197/200000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (0,2,5),true,(325059/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[17],⟨areaIndex (3,4,5),false,(277891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[316, 327, 10, 361, 13, 341, 11],⟨areaIndex (2,7,8),true,(61133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[317, 328, 11, 362, 7, 55, 15],⟨areaIndex (3,7,8),true,(143421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[316, 345, 353, 64, 77, 9, 337],⟨areaIndex (4,7,8),true,(101199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[288, 57, 344, 346, 8, 368],⟨areaIndex (0,2,7),true,(82349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[289, 58, 345, 347, 33, 4],⟨areaIndex (4,5,7),false,(470739/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(470739/1000000)⟩, ⟨areaIndex (0,2,7),true,(82349/500000)⟩, ⟨areaIndex (4,7,8),true,(101199/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(143421/1000000)⟩, ⟨areaIndex (2,7,8),true,(61133/500000)⟩, ⟨areaIndex (3,4,5),false,(277891/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(325059/1000000)⟩, ⟨areaIndex (3,5,9),true,(68197/200000)⟩, ⟨areaIndex (0,4,5),true,(325059/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(106691/250000)⟩, ⟨areaIndex (0,2,3),true,(371279/1000000)⟩, ⟨areaIndex (0,3,7),true,(113601/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[313, 77, 343, 346, 6, 8, 20],⟨areaIndex (0,5,7),true,(181749/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[280, 329, 4, 338, 10, 0],⟨areaIndex (0,5,8),true,(34787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 330, 4, 334, 372, 8, 3],⟨areaIndex (0,2,8),true,(257079/1000000)⟩⟩, .regular ⟨.polynomial 20,[7, 331],⟨areaIndex (2,3,5),true,(180529/250000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 15, 352],⟨areaIndex (0,2,3),true,(371299/1000000)⟩⟩, .regular ⟨.polynomial 43,[19, 3, 342],⟨areaIndex (0,3,5),true,(426853/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 368, 333],⟨areaIndex (0,5,9),true,(274749/500000)⟩⟩, .regular ⟨.polynomial 25,[344, 10, 335],⟨areaIndex (3,5,7),true,(329421/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 354, 378, 356, 298],⟨areaIndex (0,2,7),true,(82351/500000)⟩⟩, .regular ⟨.polynomial 4,[5, 355, 357, 356, 299],⟨areaIndex (2,5,7),true,(2491/10000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 338, 9, 347, 289],⟨areaIndex (0,5,8),true,(34791/250000)⟩⟩, .regular ⟨.polynomial 47,[63, 0, 353, 8, 7, 377, 45],⟨areaIndex (0,3,8),true,(194763/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(194763/1000000)⟩, ⟨areaIndex (0,5,8),true,(34791/250000)⟩, ⟨areaIndex (2,5,7),true,(2491/10000)⟩,
   ⟨areaIndex (0,2,7),true,(82351/500000)⟩, ⟨areaIndex (3,5,7),true,(329421/1000000)⟩, ⟨areaIndex (0,5,9),true,(274749/500000)⟩,
   ⟨areaIndex (0,3,5),true,(426853/1000000)⟩, ⟨areaIndex (0,2,3),true,(371299/1000000)⟩, ⟨areaIndex (2,3,5),true,(180529/250000)⟩,
   ⟨areaIndex (0,2,8),true,(257079/1000000)⟩, ⟨areaIndex (0,5,8),true,(34787/250000)⟩, ⟨areaIndex (0,5,7),true,(181749/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 49,[349, 84, 338, 64, 19, 24, 46],⟨areaIndex (3,8,9),true,(77503/500000)⟩⟩, .regular ⟨.polynomial 36,[383, 350, 379, 9, 10, 355, 336],⟨areaIndex (2,4,8),true,(151841/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[389, 341, 370, 7, 296, 21, 331],⟨areaIndex (0,3,7),true,(2841/25000)⟩⟩, .regular ⟨.polynomial 12,[6, 0, 363],⟨areaIndex (0,2,3),true,(185671/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 5, 353],⟨areaIndex (0,3,5),true,(426927/1000000)⟩⟩, .regular ⟨.polynomial 41,[383, 6, 349],⟨areaIndex (0,4,5),true,(81291/250000)⟩⟩,
   .regular ⟨.polynomial 15,[355, 5, 344],⟨areaIndex (3,5,9),true,(170503/500000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (0,2,5),true,(81291/250000)⟩⟩,
   .regular ⟨.polynomial 18,[16],⟨areaIndex (3,4,5),false,(69471/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[342, 353, 10, 387, 12, 367, 11],⟨areaIndex (2,7,8),true,(12227/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[343, 354, 11, 388, 7, 81, 14],⟨areaIndex (3,7,8),true,(143461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[342, 371, 379, 90, 103, 9, 363],⟨areaIndex (4,7,8),true,(101201/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(101201/1000000)⟩, ⟨areaIndex (3,7,8),true,(143461/1000000)⟩, ⟨areaIndex (2,7,8),true,(12227/100000)⟩,
   ⟨areaIndex (3,4,5),false,(69471/250000)⟩, ⟨areaIndex (0,2,5),true,(81291/250000)⟩, ⟨areaIndex (3,5,9),true,(170503/500000)⟩,
   ⟨areaIndex (0,4,5),true,(81291/250000)⟩, ⟨areaIndex (0,3,5),true,(426927/1000000)⟩, ⟨areaIndex (0,2,3),true,(185671/500000)⟩,
   ⟨areaIndex (0,3,7),true,(2841/25000)⟩, ⟨areaIndex (2,4,8),true,(151841/1000000)⟩, ⟨areaIndex (3,8,9),true,(77503/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[314, 83, 370, 372, 8, 394],⟨areaIndex (0,2,7),true,(164711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[315, 84, 371, 373, 59, 4],⟨areaIndex (4,5,7),false,(235369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[339, 103, 369, 372, 6, 8, 19],⟨areaIndex (0,5,7),true,(181821/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[306, 355, 4, 364, 10, 0],⟨areaIndex (0,5,8),true,(69601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 356, 4, 360, 398, 8, 3],⟨areaIndex (0,2,8),true,(25711/100000)⟩⟩, .regular ⟨.polynomial 20,[7, 357],⟨areaIndex (2,3,5),true,(18053/25000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 2, 367],⟨areaIndex (0,3,5),true,(85393/200000)⟩⟩, .regular ⟨.polynomial 22,[397, 3, 363],⟨areaIndex (0,4,5),true,(162601/500000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 394, 359],⟨areaIndex (0,5,9),true,(274821/500000)⟩⟩, .regular ⟨.polynomial 25,[370, 10, 361],⟨areaIndex (3,5,7),true,(329461/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 380, 382, 381, 324],⟨areaIndex (2,5,7),true,(249101/1000000)⟩⟩, .regular ⟨.polynomial 46,[4, 363, 8, 372, 314],⟨areaIndex (0,5,8),true,(139209/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(139209/1000000)⟩, ⟨areaIndex (2,5,7),true,(249101/1000000)⟩, ⟨areaIndex (3,5,7),true,(329461/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(274821/500000)⟩, ⟨areaIndex (0,4,5),true,(162601/500000)⟩, ⟨areaIndex (0,3,5),true,(85393/200000)⟩,
   ⟨areaIndex (2,3,5),true,(18053/25000)⟩, ⟨areaIndex (0,2,8),true,(25711/100000)⟩, ⟨areaIndex (0,5,8),true,(69601/500000)⟩,
   ⟨areaIndex (0,5,7),true,(181821/500000)⟩, ⟨areaIndex (4,5,7),false,(235369/500000)⟩, ⟨areaIndex (0,2,7),true,(164711/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 50,[4, 365, 401, 368, 356],⟨areaIndex (4,5,6),true,(23557/200000)⟩⟩, .regular ⟨.polynomial 33,[7, 365, 2, 374, 316],⟨areaIndex (2,5,8),true,(171011/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[90, 2, 380, 9, 8, 404, 72],⟨areaIndex (0,3,8),true,(48697/250000)⟩⟩, .regular ⟨.polynomial 49,[376, 111, 365, 91, 20, 25, 73],⟨areaIndex (3,8,9),true,(31003/200000)⟩⟩,
   .regular ⟨.polynomial 37,[415, 367, 396, 7, 322, 21, 357],⟨areaIndex (0,3,7),true,(14207/125000)⟩⟩, .regular ⟨.polynomial 39,[2, 5, 378],⟨areaIndex (0,3,5),true,(426997/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[408, 6, 374],⟨areaIndex (0,4,5),true,(325209/1000000)⟩⟩, .regular ⟨.polynomial 15,[380, 3, 369],⟨areaIndex (3,5,9),true,(68203/200000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (0,2,5),true,(325209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[366, 377, 9, 411, 4, 104, 11],⟨areaIndex (3,7,8),true,(71739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[359, 123, 389, 392, 1, 3, 13],⟨areaIndex (0,5,7),true,(45463/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[326, 375, 1, 384, 5, 0],⟨areaIndex (0,5,8),true,(5569/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(5569/40000)⟩, ⟨areaIndex (0,5,7),true,(45463/125000)⟩, ⟨areaIndex (3,7,8),true,(71739/500000)⟩,
   ⟨areaIndex (0,2,5),true,(325209/1000000)⟩, ⟨areaIndex (3,5,9),true,(68203/200000)⟩, ⟨areaIndex (0,4,5),true,(325209/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(426997/1000000)⟩, ⟨areaIndex (0,3,7),true,(14207/125000)⟩, ⟨areaIndex (3,8,9),true,(31003/200000)⟩,
   ⟨areaIndex (0,3,8),true,(48697/250000)⟩, ⟨areaIndex (2,5,8),true,(171011/1000000)⟩, ⟨areaIndex (4,5,6),true,(23557/200000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(5569/40000)⟩, ⟨areaIndex (0,5,9),true,(274821/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(310541/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(689459/1000000)⟩, ⟨areaIndex (2,4,6),true,(196509/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(187803/500000)⟩, ⟨areaIndex (2,4,9),true,(28191/100000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(171011/1000000)⟩, ⟨areaIndex (2,6,8),true,(15799/125000)⟩,
   ⟨areaIndex (3,5,7),true,(329461/1000000)⟩, ⟨areaIndex (3,5,9),true,(68203/200000)⟩, ⟨areaIndex (4,5,6),true,(23557/200000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhStage0
