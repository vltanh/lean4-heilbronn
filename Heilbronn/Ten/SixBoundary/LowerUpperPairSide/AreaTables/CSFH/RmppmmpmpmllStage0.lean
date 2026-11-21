module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7482/15625)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((171661/500000),(1165687/2000000)), ((128203/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((472133/1000000),(435477/500000)), ((42367/250000),(158127/250000)), ((131993/1000000),(750337/2000000)), ((24831/50000),(13858/15625)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (6,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) false,
   Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(20710470491/31250000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,9),false,(61721125883/100000000000)⟩,
   ⟨areaIndex (2,4,5),false,(276033738199/400000000000)⟩, ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(129522937/200000000)⟩,
   ⟨areaIndex (1,5,9),false,(95719627307/100000000000)⟩, ⟨areaIndex (1,4,9),false,(865822314899/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(1165687/2000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(1025964259119/2000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,8),false,(707292429187/2000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(40696611509/62500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(171661/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(598947447487/2000000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(112883448161/1000000000000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(156737185353/250000000000)⟩, ⟨areaIndex (1,3,4),true,(867871399/2000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(67901597447/250000000000)⟩,
   ⟨areaIndex (0,2,4),true,(1231596463/3125000000)⟩, ⟨areaIndex (0,2,3),true,(167083947923/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(134177685101/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (20710470491/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (276033738199/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (1165687/2000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (1025964259119/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (707292429187/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (171661/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (598947447487/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (112883448161/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (156737185353/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (867871399/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (67901597447/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 4 3 5 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 8 1 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 4 3 5 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 5 2 3 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 7 1 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,4,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (4,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((1),[(0,1,8)]), ((-1),[(1,8,9)]), ((-93/125),[])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,8)) (ps := [6, 7]) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,5,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (1,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (3,5,9) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (4,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (4,5,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 0 4 3 5 8 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 1 3 0 4 5 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 1 4 3 5 7 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 3 4 5 7 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 8 0 2 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 5 9 0 1 3 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,4,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,4,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (3,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 6 8 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (3,5,6,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 58, 23],⟨areaIndex (0,5,8),false,(326983/1000000)⟩⟩, .regular ⟨.polynomial 1,[45, 44, 19],⟨areaIndex (1,5,9),true,(298883/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[72, 51, 69, 55, 17],⟨areaIndex (1,2,5),true,(8087/62500)⟩⟩, .regular ⟨.polynomial 3,[44, 39, 42, 40, 8],⟨areaIndex (2,5,7),true,(148963/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 43, 52, 46, 14],⟨areaIndex (3,4,7),true,(98281/1000000)⟩⟩, .regular ⟨.polynomial 5,[68, 29, 64, 41, 8],⟨areaIndex (0,4,7),true,(98469/500000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 29, 64, 43, 17],⟨areaIndex (2,4,8),true,(133691/1000000)⟩⟩, .regular ⟨.polynomial 7,[56, 24, 5, 35, 8],⟨areaIndex (1,5,8),true,(52881/500000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 25, 62, 31, 7],⟨areaIndex (4,8,9),true,(105803/1000000)⟩⟩, .regular ⟨.polynomial 9,[38, 67, 28, 71, 37, 3, 20],⟨areaIndex (3,7,8),true,(33881/250000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 66, 42, 75, 59, 68, 18],⟨areaIndex (0,3,8),true,(46029/250000)⟩⟩, .regular ⟨.polynomial 11,[39, 56, 28, 61, 38, 57, 19],⟨areaIndex (3,8,9),true,(6331/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(6331/40000)⟩, ⟨areaIndex (0,3,8),true,(46029/250000)⟩, ⟨areaIndex (3,7,8),true,(33881/250000)⟩,
   ⟨areaIndex (4,8,9),true,(105803/1000000)⟩, ⟨areaIndex (1,5,8),true,(52881/500000)⟩, ⟨areaIndex (2,4,8),true,(133691/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(98469/500000)⟩, ⟨areaIndex (3,4,7),true,(98281/1000000)⟩, ⟨areaIndex (2,5,7),true,(148963/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(8087/62500)⟩, ⟨areaIndex (1,5,9),true,(298883/1000000)⟩, ⟨areaIndex (0,5,8),false,(326983/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 9, 48, 61, 51, 59, 17],⟨areaIndex (1,5,7),true,(74867/500000)⟩⟩, .regular ⟨.polynomial 13,[66, 37, 62, 49, 10, 8, 17],⟨areaIndex (1,4,7),true,(155227/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[83, 37, 63, 72, 81, 45, 27],⟨areaIndex (1,4,8),true,(94169/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 71, 43],⟨areaIndex (0,3,5),true,(92529/250000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 71, 37],⟨areaIndex (0,4,9),true,(191469/500000)⟩⟩, .regular ⟨.polynomial 17,[2, 9, 40],⟨areaIndex (1,4,5),true,(292931/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 8, 37],⟨areaIndex (3,5,7),true,(80381/250000)⟩⟩, .regular ⟨.polynomial 19,[47, 7, 36],⟨areaIndex (3,5,9),true,(13771/40000)⟩⟩,
   .regular ⟨.polynomial 20,[43, 11, 37],⟨areaIndex (4,5,9),true,(291803/1000000)⟩⟩, .regular ⟨.polynomial 21,[35],⟨areaIndex (1,8,9),true,(390353/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[75],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 23,[82],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(390353/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(291803/1000000)⟩, ⟨areaIndex (3,5,9),true,(13771/40000)⟩, ⟨areaIndex (3,5,7),true,(80381/250000)⟩,
   ⟨areaIndex (1,4,5),true,(292931/1000000)⟩, ⟨areaIndex (0,4,9),true,(191469/500000)⟩, ⟨areaIndex (0,3,5),true,(92529/250000)⟩,
   ⟨areaIndex (1,4,8),true,(94169/1000000)⟩, ⟨areaIndex (1,4,7),true,(155227/1000000)⟩, ⟨areaIndex (1,5,7),true,(74867/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[66],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[38, 52, 81, 87, 96, 79, 77],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,5, false⟩,[38, 50, 83, 85, 94, 35],⟨areaIndex (1,5,8),false,(354653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[39, 51, 84, 86, 94, 14, 15],⟨areaIndex (1,7,8),true,(57283/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[40, 52, 85, 87, 89, 59, 9],⟨areaIndex (3,8,9),true,(86137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[41, 53, 86, 88, 13, 9],⟨areaIndex (4,8,9),true,(4893/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[41, 70, 79, 4, 16, 24, 62],⟨areaIndex (4,7,8),true,(98609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,1,9, true⟩,[40, 55, 24, 17, 39, 38],⟨areaIndex (1,8,9),false,(787883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[41, 56, 25, 18, 6, 69, 29],⟨areaIndex (2,7,8),true,(26387/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 50, 77, 5, 84, 65, 64],⟨areaIndex (3,4,7),true,(133243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[40, 0, 71, 74, 105, 104, 103],⟨areaIndex (0,1,7),true,(2203/20000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(2203/20000)⟩, ⟨areaIndex (3,4,7),true,(133243/1000000)⟩, ⟨areaIndex (2,7,8),true,(26387/250000)⟩,
   ⟨areaIndex (1,8,9),false,(787883/1000000)⟩, ⟨areaIndex (4,7,8),true,(98609/1000000)⟩, ⟨areaIndex (4,8,9),true,(4893/40000)⟩,
   ⟨areaIndex (3,8,9),true,(86137/500000)⟩, ⟨areaIndex (1,7,8),true,(57283/500000)⟩, ⟨areaIndex (1,5,8),false,(354653/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[41, 1, 72, 75, 12, 20, 95],⟨areaIndex (0,5,7),true,(73021/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[42, 2, 73, 76, 14, 86, 19],⟨areaIndex (1,5,7),true,(330967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[43, 3, 74, 77, 13, 70],⟨areaIndex (3,5,7),false,(158287/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[44, 4, 75, 78, 42, 13],⟨areaIndex (4,5,7),false,(53583/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 59, 30, 68, 89, 2],⟨areaIndex (1,5,8),true,(140703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 60, 31, 69, 82, 37],⟨areaIndex (2,5,8),true,(61909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 61, 10, 65, 101, 5],⟨areaIndex (0,5,8),true,(49559/500000)⟩⟩, .regular ⟨.polynomial 25,[9, 62],⟨areaIndex (2,3,5),true,(352699/500000)⟩⟩,
   .regular ⟨.polynomial 0,[102, 1, 67],⟨areaIndex (0,4,5),true,(142559/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 100, 63],⟨areaIndex (0,5,9),true,(119521/250000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 94, 85],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 28,[32, 6, 70],⟨areaIndex (1,4,5),true,(5123/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(5123/15625)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,5,9),true,(119521/250000)⟩,
   ⟨areaIndex (0,4,5),true,(142559/500000)⟩, ⟨areaIndex (2,3,5),true,(352699/500000)⟩, ⟨areaIndex (0,5,8),true,(49559/500000)⟩,
   ⟨areaIndex (2,5,8),true,(61909/500000)⟩, ⟨areaIndex (1,5,8),true,(140703/1000000)⟩, ⟨areaIndex (4,5,7),false,(53583/100000)⟩,
   ⟨areaIndex (3,5,7),false,(158287/250000)⟩, ⟨areaIndex (1,5,7),true,(330967/1000000)⟩, ⟨areaIndex (0,5,7),true,(73021/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[87, 84, 13],⟨areaIndex (2,3,4),true,(319243/1000000)⟩⟩, .regular ⟨.polynomial 30,[42, 7, 72],⟨areaIndex (2,4,5),true,(350509/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[78, 20, 67],⟨areaIndex (3,5,9),true,(179137/500000)⟩⟩, .regular ⟨.polynomial 32,[74, 19, 70],⟨areaIndex (4,5,7),true,(284609/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[75, 21, 69],⟨areaIndex (4,5,9),true,(12333/40000)⟩⟩, .regular ⟨.polynomial 34,[103, 15, 101, 5, 62],⟨areaIndex (1,4,7),true,(87919/500000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 90, 93, 4, 59],⟨areaIndex (2,5,7),true,(9477/62500)⟩⟩, .regular ⟨.polynomial 35,[10, 72, 9, 78, 55],⟨areaIndex (0,5,8),true,(53549/500000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 75, 1, 84, 17],⟨areaIndex (2,5,8),true,(31471/250000)⟩⟩, .regular ⟨.polynomial 37,[42, 74, 35, 80, 29],⟨areaIndex (4,8,9),true,(25411/200000)⟩⟩,
   .regular ⟨.polynomial 38,[86, 41, 75, 120, 7, 116, 69],⟨areaIndex (3,8,9),true,(2869/15625)⟩⟩, .regular ⟨.polynomial 39,[14, 107, 7, 128, 22, 109, 68],⟨areaIndex (0,4,7),true,(102003/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(102003/500000)⟩, ⟨areaIndex (3,8,9),true,(2869/15625)⟩, ⟨areaIndex (4,8,9),true,(25411/200000)⟩,
   ⟨areaIndex (2,5,8),true,(31471/250000)⟩, ⟨areaIndex (0,5,8),true,(53549/500000)⟩, ⟨areaIndex (2,5,7),true,(9477/62500)⟩,
   ⟨areaIndex (1,4,7),true,(87919/500000)⟩, ⟨areaIndex (4,5,9),true,(12333/40000)⟩, ⟨areaIndex (4,5,7),true,(284609/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(179137/500000)⟩, ⟨areaIndex (2,4,5),true,(350509/1000000)⟩, ⟨areaIndex (2,3,4),true,(319243/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[41, 45, 79, 110, 88, 6, 68],⟨areaIndex (3,7,8),true,(29849/200000)⟩⟩, .regular ⟨.polynomial 41,[9, 99, 79, 12, 8, 100, 36],⟨areaIndex (4,7,9),true,(9353/100000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 10, 111, 98, 39, 27, 37],⟨areaIndex (1,4,7),true,(99857/500000)⟩⟩, .regular ⟨.polynomial 42,[127, 86, 19, 121, 39, 94, 76],⟨areaIndex (2,4,8),true,(69663/500000)⟩⟩,
   .regular ⟨.polynomial 43,[133, 82, 112, 18, 28, 13, 70],⟨areaIndex (0,3,7),true,(104317/1000000)⟩⟩, .regular ⟨.polynomial 44,[123, 9, 88],⟨areaIndex (0,4,5),true,(146549/500000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 121, 4],⟨areaIndex (0,4,9),true,(48817/125000)⟩⟩, .regular ⟨.polynomial 45,[4, 110, 5],⟨areaIndex (1,4,9),true,(96561/250000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 11, 91],⟨areaIndex (2,4,5),true,(35821/100000)⟩⟩, .regular ⟨.polynomial 18,[97, 8, 88],⟨areaIndex (3,5,7),true,(67049/200000)⟩⟩,
   .regular ⟨.polynomial 19,[98, 11, 87],⟨areaIndex (3,5,9),true,(23101/62500)⟩⟩, .regular ⟨.polynomial 20,[94, 13, 88],⟨areaIndex (4,5,9),true,(62611/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(62611/200000)⟩, ⟨areaIndex (3,5,9),true,(23101/62500)⟩, ⟨areaIndex (3,5,7),true,(67049/200000)⟩,
   ⟨areaIndex (2,4,5),true,(35821/100000)⟩, ⟨areaIndex (1,4,9),true,(96561/250000)⟩, ⟨areaIndex (0,4,9),true,(48817/125000)⟩,
   ⟨areaIndex (0,4,5),true,(146549/500000)⟩, ⟨areaIndex (0,3,7),true,(104317/1000000)⟩, ⟨areaIndex (2,4,8),true,(69663/500000)⟩,
   ⟨areaIndex (1,4,7),true,(99857/500000)⟩, ⟨areaIndex (4,7,9),true,(9353/100000)⟩, ⟨areaIndex (3,7,8),true,(29849/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[25],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (0,2,5),true,(146549/500000)⟩⟩,
   .regular ⟨.polynomial 24,[30],⟨areaIndex (3,4,5),false,(147301/500000)⟩⟩, .regular ⟨.polynomial 47,[26],⟨areaIndex (2,4,5),false,(680757/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7],⟨areaIndex (2,3,4),false,(64179/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[89, 103, 132, 12, 147, 30, 128],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[89, 101, 22, 136, 42, 15, 40],⟨areaIndex (1,7,8),true,(168881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[90, 102, 23, 137, 14, 44, 9],⟨areaIndex (3,7,8),true,(152221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[91, 103, 24, 138, 13, 8],⟨areaIndex (4,8,9),true,(31889/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[91, 120, 129, 3, 66, 17, 112],⟨areaIndex (4,7,8),true,(24841/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,1,9, true⟩,[90, 105, 41, 67, 89, 88],⟨areaIndex (1,8,9),false,(391203/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[91, 106, 42, 68, 5, 119, 28],⟨areaIndex (2,7,8),true,(106393/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(106393/1000000)⟩, ⟨areaIndex (1,8,9),false,(391203/500000)⟩, ⟨areaIndex (4,7,8),true,(24841/250000)⟩,
   ⟨areaIndex (4,8,9),true,(31889/250000)⟩, ⟨areaIndex (3,7,8),true,(152221/1000000)⟩, ⟨areaIndex (1,7,8),true,(168881/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (2,3,4),false,(64179/100000)⟩, ⟨areaIndex (2,4,5),false,(680757/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(147301/500000)⟩, ⟨areaIndex (0,2,5),true,(146549/500000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 100, 127, 5, 134, 115, 114],⟨areaIndex (3,4,7),true,(5341/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 0, 121, 124, 155, 154, 153],⟨areaIndex (0,1,7),true,(55153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 1, 122, 125, 13, 135, 38],⟨areaIndex (1,5,7),true,(88027/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 2, 123, 126, 43, 18],⟨areaIndex (2,5,7),true,(38531/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 3, 124, 127, 63, 120],⟨areaIndex (3,5,7),false,(315331/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 4, 125, 128, 13, 14],⟨areaIndex (4,5,7),false,(263077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[92, 28, 123, 126, 16, 24, 44],⟨areaIndex (0,5,7),true,(320971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 110, 11, 119, 140, 4],⟨areaIndex (1,5,8),true,(231/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 111, 12, 120, 48, 4],⟨areaIndex (2,5,8),true,(31687/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 112, 11, 116, 27, 2],⟨areaIndex (0,5,8),true,(108539/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 113],⟨areaIndex (2,3,5),true,(706243/1000000)⟩⟩, .regular ⟨.polynomial 0,[153, 1, 118],⟨areaIndex (0,4,5),true,(294539/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(294539/1000000)⟩, ⟨areaIndex (2,3,5),true,(706243/1000000)⟩, ⟨areaIndex (0,5,8),true,(108539/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(31687/250000)⟩, ⟨areaIndex (1,5,8),true,(231/1600)⟩, ⟨areaIndex (0,5,7),true,(320971/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(263077/500000)⟩, ⟨areaIndex (3,5,7),false,(315331/500000)⟩, ⟨areaIndex (2,5,7),true,(38531/250000)⟩,
   ⟨areaIndex (1,5,7),true,(88027/250000)⟩, ⟨areaIndex (0,1,7),true,(55153/500000)⟩, ⟨areaIndex (3,4,7),true,(5341/40000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[5, 151, 114],⟨areaIndex (0,5,9),true,(506971/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 145, 136],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩,
   .regular ⟨.polynomial 28,[83, 6, 121],⟨areaIndex (1,4,5),true,(41443/125000)⟩⟩, .regular ⟨.polynomial 29,[138, 135, 14],⟨areaIndex (2,3,4),true,(12781/40000)⟩⟩,
   .regular ⟨.polynomial 30,[36, 7, 123],⟨areaIndex (2,4,5),true,(179537/500000)⟩⟩, .regular ⟨.polynomial 48,[129, 21, 120],⟨areaIndex (3,5,7),true,(338221/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[125, 20, 121],⟨areaIndex (4,5,7),true,(71341/250000)⟩⟩, .regular ⟨.polynomial 33,[126, 22, 120],⟨areaIndex (4,5,9),true,(78389/250000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 140, 143, 3, 27],⟨areaIndex (2,5,7),true,(38593/250000)⟩⟩, .regular ⟨.polynomial 49,[163, 1, 38, 128, 116],⟨areaIndex (4,8,9),true,(63823/500000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 123, 9, 129, 106],⟨areaIndex (0,5,8),true,(112473/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 126, 2, 135, 18],⟨areaIndex (2,5,8),true,(126909/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(126909/1000000)⟩, ⟨areaIndex (0,5,8),true,(112473/1000000)⟩, ⟨areaIndex (4,8,9),true,(63823/500000)⟩,
   ⟨areaIndex (2,5,7),true,(38593/250000)⟩, ⟨areaIndex (4,5,9),true,(78389/250000)⟩, ⟨areaIndex (4,5,7),true,(71341/250000)⟩,
   ⟨areaIndex (3,5,7),true,(338221/1000000)⟩, ⟨areaIndex (2,4,5),true,(179537/500000)⟩, ⟨areaIndex (2,3,4),true,(12781/40000)⟩,
   ⟨areaIndex (1,4,5),true,(41443/125000)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩, ⟨areaIndex (0,5,9),true,(506971/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[12, 156, 5, 177, 17, 158, 117],⟨areaIndex (0,4,7),true,(217681/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 94, 128, 159, 137, 46, 117],⟨areaIndex (3,7,8),true,(19469/125000)⟩⟩,
   .regular ⟨.polynomial 11,[138, 42, 127, 160, 39, 95, 118],⟨areaIndex (3,8,9),true,(47647/250000)⟩⟩, .regular ⟨.polynomial 41,[8, 149, 129, 11, 7, 150, 86],⟨areaIndex (4,7,9),true,(94173/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 9, 161, 148, 39, 27, 87],⟨areaIndex (1,4,7),true,(25513/125000)⟩⟩, .regular ⟨.polynomial 42,[177, 136, 18, 171, 39, 144, 126],⟨areaIndex (2,4,8),true,(28181/200000)⟩⟩,
   .regular ⟨.polynomial 43,[183, 132, 162, 17, 28, 43, 120],⟨areaIndex (0,3,7),true,(108489/1000000)⟩⟩, .regular ⟨.polynomial 44,[173, 8, 138],⟨areaIndex (0,4,5),true,(298473/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 171, 4],⟨areaIndex (0,4,9),true,(202427/500000)⟩⟩, .regular ⟨.polynomial 45,[4, 160, 5],⟨areaIndex (1,4,9),true,(391277/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 10, 141],⟨areaIndex (2,4,5),true,(180407/500000)⟩⟩, .regular ⟨.polynomial 18,[147, 9, 138],⟨areaIndex (3,5,7),true,(42719/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(42719/125000)⟩, ⟨areaIndex (2,4,5),true,(180407/500000)⟩, ⟨areaIndex (1,4,9),true,(391277/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(202427/500000)⟩, ⟨areaIndex (0,4,5),true,(298473/1000000)⟩, ⟨areaIndex (0,3,7),true,(108489/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(28181/200000)⟩, ⟨areaIndex (1,4,7),true,(25513/125000)⟩, ⟨areaIndex (4,7,9),true,(94173/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(47647/250000)⟩, ⟨areaIndex (3,7,8),true,(19469/125000)⟩, ⟨areaIndex (0,4,7),true,(217681/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[148, 9, 137],⟨areaIndex (3,5,9),true,(94147/250000)⟩⟩, .regular ⟨.polynomial 20,[144, 15, 138],⟨areaIndex (4,5,9),true,(156823/500000)⟩⟩,
   .regular ⟨.polynomial 22,[24],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (0,2,5),true,(298473/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[5],⟨areaIndex (2,3,4),false,(319593/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[137, 151, 180, 10, 195, 27, 176],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[137, 149, 19, 184, 40, 13, 39],⟨areaIndex (1,7,8),true,(43677/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[138, 150, 20, 185, 12, 42, 7],⟨areaIndex (3,7,8),true,(156267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[139, 151, 21, 186, 11, 6],⟨areaIndex (4,8,9),true,(65129/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[139, 168, 177, 3, 114, 15, 160],⟨areaIndex (4,7,8),true,(12447/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,1,9, true⟩,[138, 153, 38, 115, 137, 136],⟨areaIndex (1,8,9),false,(78183/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[139, 154, 39, 116, 5, 167, 26],⟨areaIndex (2,7,8),true,(21377/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(21377/200000)⟩, ⟨areaIndex (1,8,9),false,(78183/100000)⟩, ⟨areaIndex (4,7,8),true,(12447/125000)⟩,
   ⟨areaIndex (4,8,9),true,(65129/500000)⟩, ⟨areaIndex (3,7,8),true,(156267/1000000)⟩, ⟨areaIndex (1,7,8),true,(43677/250000)⟩,
   ⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (2,3,4),false,(319593/500000)⟩, ⟨areaIndex (0,2,5),true,(298473/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(75893/250000)⟩, ⟨areaIndex (4,5,9),true,(156823/500000)⟩, ⟨areaIndex (3,5,9),true,(94147/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 148, 175, 5, 182, 163, 162],⟨areaIndex (3,4,7),true,(66777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 0, 169, 172, 203, 202, 201],⟨areaIndex (0,1,7),true,(13797/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 1, 170, 173, 11, 183, 35],⟨areaIndex (1,5,7),true,(88673/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 2, 171, 174, 40, 16],⟨areaIndex (2,5,7),true,(77627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 3, 172, 175, 111, 168],⟨areaIndex (3,5,7),false,(629537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[139, 25, 170, 173, 13, 21, 40],⟨areaIndex (0,5,7),true,(329889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 157, 10, 166, 187, 3],⟨areaIndex (1,5,8),true,(29003/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 158, 11, 167, 44, 3],⟨areaIndex (2,5,8),true,(63633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[140, 157, 11, 163, 24, 43],⟨areaIndex (0,5,8),true,(4521/40000)⟩⟩, .regular ⟨.polynomial 25,[9, 160],⟨areaIndex (2,3,5),true,(141347/200000)⟩⟩,
   .regular ⟨.polynomial 0,[200, 1, 165],⟨areaIndex (0,4,5),true,(11961/40000)⟩⟩, .regular ⟨.polynomial 26,[5, 198, 161],⟨areaIndex (0,5,9),true,(515889/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(515889/1000000)⟩, ⟨areaIndex (0,4,5),true,(11961/40000)⟩, ⟨areaIndex (2,3,5),true,(141347/200000)⟩,
   ⟨areaIndex (0,5,8),true,(4521/40000)⟩, ⟨areaIndex (2,5,8),true,(63633/500000)⟩, ⟨areaIndex (1,5,8),true,(29003/200000)⟩,
   ⟨areaIndex (0,5,7),true,(329889/1000000)⟩, ⟨areaIndex (3,5,7),false,(629537/1000000)⟩, ⟨areaIndex (2,5,7),true,(77627/500000)⟩,
   ⟨areaIndex (1,5,7),true,(88673/250000)⟩, ⟨areaIndex (0,1,7),true,(13797/125000)⟩, ⟨areaIndex (3,4,7),true,(66777/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[18, 192, 183],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 28,[130, 6, 168],⟨areaIndex (1,4,5),true,(41523/125000)⟩⟩,
   .regular ⟨.polynomial 29,[185, 182, 13],⟨areaIndex (2,3,4),true,(159777/500000)⟩⟩, .regular ⟨.polynomial 30,[33, 7, 170],⟨areaIndex (2,4,5),true,(361171/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[176, 20, 167],⟨areaIndex (3,5,7),true,(342267/1000000)⟩⟩, .regular ⟨.polynomial 32,[172, 19, 168],⟨areaIndex (4,5,7),true,(35697/125000)⟩⟩,
   .regular ⟨.polynomial 33,[173, 21, 167],⟨areaIndex (4,5,9),true,(158129/500000)⟩⟩, .regular ⟨.polynomial 3,[9, 187, 190, 3, 26],⟨areaIndex (2,5,7),true,(155377/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[210, 1, 35, 175, 163],⟨areaIndex (4,8,9),true,(32683/250000)⟩⟩, .regular ⟨.polynomial 35,[10, 170, 9, 176, 153],⟨areaIndex (0,5,8),true,(57177/500000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 173, 2, 182, 17],⟨areaIndex (2,5,8),true,(127357/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 203, 5, 224, 17, 205, 164],⟨areaIndex (0,4,7),true,(222047/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(222047/1000000)⟩, ⟨areaIndex (2,5,8),true,(127357/1000000)⟩, ⟨areaIndex (0,5,8),true,(57177/500000)⟩,
   ⟨areaIndex (4,8,9),true,(32683/250000)⟩, ⟨areaIndex (2,5,7),true,(155377/1000000)⟩, ⟨areaIndex (4,5,9),true,(158129/500000)⟩,
   ⟨areaIndex (4,5,7),true,(35697/125000)⟩, ⟨areaIndex (3,5,7),true,(342267/1000000)⟩, ⟨areaIndex (2,4,5),true,(361171/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(159777/500000)⟩, ⟨areaIndex (1,4,5),true,(41523/125000)⟩, ⟨areaIndex (1,2,3),true,(303879/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[7, 141, 175, 206, 184, 43, 164],⟨areaIndex (3,7,8),true,(78553/500000)⟩⟩, .regular ⟨.polynomial 11,[185, 39, 174, 207, 36, 142, 165],⟨areaIndex (3,8,9),true,(192517/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 196, 176, 11, 7, 197, 133],⟨areaIndex (4,7,9),true,(3779/40000)⟩⟩, .regular ⟨.polynomial 13,[14, 9, 208, 195, 36, 26, 134],⟨areaIndex (1,4,7),true,(204663/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[224, 183, 18, 218, 36, 191, 173],⟨areaIndex (2,4,8),true,(5661/40000)⟩⟩, .regular ⟨.polynomial 43,[230, 179, 209, 17, 27, 40, 167],⟨areaIndex (0,3,7),true,(55093/500000)⟩⟩,
   .regular ⟨.polynomial 44,[220, 8, 185],⟨areaIndex (0,4,5),true,(150177/500000)⟩⟩, .regular ⟨.polynomial 16,[7, 218, 4],⟨areaIndex (0,4,9),true,(204761/500000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 207, 5],⟨areaIndex (1,4,9),true,(196069/500000)⟩⟩, .regular ⟨.polynomial 46,[4, 10, 188],⟨areaIndex (2,4,5),true,(180941/500000)⟩⟩,
   .regular ⟨.polynomial 18,[194, 9, 185],⟨areaIndex (3,5,7),true,(171553/500000)⟩⟩, .regular ⟨.polynomial 19,[195, 9, 184],⟨areaIndex (3,5,9),true,(378517/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(378517/1000000)⟩, ⟨areaIndex (3,5,7),true,(171553/500000)⟩, ⟨areaIndex (2,4,5),true,(180941/500000)⟩,
   ⟨areaIndex (1,4,9),true,(196069/500000)⟩, ⟨areaIndex (0,4,9),true,(204761/500000)⟩, ⟨areaIndex (0,4,5),true,(150177/500000)⟩,
   ⟨areaIndex (0,3,7),true,(55093/500000)⟩, ⟨areaIndex (2,4,8),true,(5661/40000)⟩, ⟨areaIndex (1,4,7),true,(204663/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(3779/40000)⟩, ⟨areaIndex (3,8,9),true,(192517/1000000)⟩, ⟨areaIndex (3,7,8),true,(78553/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[191, 15, 185],⟨areaIndex (4,5,9),true,(79183/250000)⟩⟩, .regular ⟨.polynomial 22,[24],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (0,2,5),true,(150177/500000)⟩⟩, .regular ⟨.polynomial 47,[5],⟨areaIndex (2,3,4),false,(319059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[184, 198, 227, 10, 242, 27, 223],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[184, 196, 19, 231, 39, 13, 38],⟨areaIndex (1,7,8),true,(175687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[185, 197, 20, 232, 12, 41, 7],⟨areaIndex (3,7,8),true,(157621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[186, 198, 21, 233, 11, 6],⟨areaIndex (4,8,9),true,(8229/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[186, 215, 224, 3, 161, 15, 207],⟨areaIndex (4,7,8),true,(99659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,1,9, true⟩,[185, 200, 38, 162, 184, 183],⟨areaIndex (1,8,9),false,(78173/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[186, 201, 39, 163, 5, 214, 26],⟨areaIndex (2,7,8),true,(107053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 195, 222, 5, 229, 210, 209],⟨areaIndex (3,4,7),true,(3339/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(3339/25000)⟩, ⟨areaIndex (2,7,8),true,(107053/1000000)⟩, ⟨areaIndex (1,8,9),false,(78173/100000)⟩,
   ⟨areaIndex (4,7,8),true,(99659/1000000)⟩, ⟨areaIndex (4,8,9),true,(8229/62500)⟩, ⟨areaIndex (3,7,8),true,(157621/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(175687/1000000)⟩, ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (2,3,4),false,(319059/500000)⟩,
   ⟨areaIndex (0,2,5),true,(150177/500000)⟩, ⟨areaIndex (1,2,5),true,(303879/1000000)⟩, ⟨areaIndex (4,5,9),true,(79183/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 0, 216, 219, 250, 249, 248],⟨areaIndex (0,1,7),true,(22081/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 1, 217, 220, 11, 230, 35],⟨areaIndex (1,5,7),true,(22193/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 2, 218, 221, 40, 16],⟨areaIndex (2,5,7),true,(155741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 3, 219, 222, 158, 215],⟨areaIndex (3,5,7),false,(39317/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[186, 25, 217, 220, 13, 21, 40],⟨areaIndex (0,5,7),true,(33283/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 204, 10, 213, 234, 3],⟨areaIndex (1,5,8),true,(145181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 205, 11, 214, 44, 3],⟨areaIndex (2,5,8),true,(25501/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[187, 204, 11, 210, 24, 43],⟨areaIndex (0,5,8),true,(114541/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 207],⟨areaIndex (2,3,5),true,(706903/1000000)⟩⟩, .regular ⟨.polynomial 0,[247, 1, 212],⟨areaIndex (0,4,5),true,(300541/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 245, 208],⟨areaIndex (0,5,9),true,(51883/100000)⟩⟩, .regular ⟨.polynomial 27,[18, 239, 230],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,5,9),true,(51883/100000)⟩, ⟨areaIndex (0,4,5),true,(300541/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(706903/1000000)⟩, ⟨areaIndex (0,5,8),true,(114541/1000000)⟩, ⟨areaIndex (2,5,8),true,(25501/200000)⟩,
   ⟨areaIndex (1,5,8),true,(145181/1000000)⟩, ⟨areaIndex (0,5,7),true,(33283/100000)⟩, ⟨areaIndex (3,5,7),false,(39317/62500)⟩,
   ⟨areaIndex (2,5,7),true,(155741/1000000)⟩, ⟨areaIndex (1,5,7),true,(22193/62500)⟩, ⟨areaIndex (0,1,7),true,(22081/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[177, 6, 215],⟨areaIndex (1,4,5),true,(6647/20000)⟩⟩, .regular ⟨.polynomial 29,[232, 229, 13],⟨areaIndex (2,3,4),true,(7989/25000)⟩⟩,
   .regular ⟨.polynomial 30,[33, 7, 217],⟨areaIndex (2,4,5),true,(36203/100000)⟩⟩, .regular ⟨.polynomial 48,[223, 20, 214],⟨areaIndex (3,5,7),true,(343621/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[219, 19, 215],⟨areaIndex (4,5,7),true,(285659/1000000)⟩⟩, .regular ⟨.polynomial 33,[220, 21, 214],⟨areaIndex (4,5,9),true,(9927/31250)⟩⟩,
   .regular ⟨.polynomial 3,[9, 234, 237, 3, 26],⟨areaIndex (2,5,7),true,(155787/1000000)⟩⟩, .regular ⟨.polynomial 49,[257, 1, 35, 222, 210],⟨areaIndex (4,8,9),true,(131833/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 217, 9, 223, 200],⟨areaIndex (0,5,8),true,(5749/50000)⟩⟩, .regular ⟨.polynomial 36,[12, 220, 2, 229, 17],⟨areaIndex (2,5,8),true,(127537/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 250, 5, 271, 17, 252, 211],⟨areaIndex (0,4,7),true,(223493/1000000)⟩⟩, .regular ⟨.polynomial 11,[231, 38, 220, 253, 35, 188, 211],⟨areaIndex (3,8,9),true,(96483/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(96483/500000)⟩, ⟨areaIndex (0,4,7),true,(223493/1000000)⟩, ⟨areaIndex (2,5,8),true,(127537/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(5749/50000)⟩, ⟨areaIndex (4,8,9),true,(131833/1000000)⟩, ⟨areaIndex (2,5,7),true,(155787/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(9927/31250)⟩, ⟨areaIndex (4,5,7),true,(285659/1000000)⟩, ⟨areaIndex (3,5,7),true,(343621/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(36203/100000)⟩, ⟨areaIndex (2,3,4),true,(7989/25000)⟩, ⟨areaIndex (1,4,5),true,(6647/20000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 41,[7, 242, 222, 10, 6, 243, 179],⟨areaIndex (4,7,9),true,(23657/250000)⟩⟩, .regular ⟨.polynomial 13,[13, 8, 254, 241, 35, 25, 180],⟨areaIndex (1,4,7),true,(819/4000)⟩⟩,
   .regular ⟨.polynomial 42,[270, 229, 17, 264, 35, 237, 219],⟨areaIndex (2,4,8),true,(70871/500000)⟩⟩, .regular ⟨.polynomial 43,[276, 225, 255, 16, 26, 39, 213],⟨areaIndex (0,3,7),true,(55353/500000)⟩⟩,
   .regular ⟨.polynomial 44,[266, 7, 231],⟨areaIndex (0,4,5),true,(15049/50000)⟩⟩, .regular ⟨.polynomial 16,[6, 264, 4],⟨areaIndex (0,4,9),true,(411121/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 253, 5],⟨areaIndex (1,4,9),true,(196189/500000)⟩⟩, .regular ⟨.polynomial 46,[4, 9, 234],⟨areaIndex (2,4,5),true,(362279/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[240, 8, 229],⟨areaIndex (3,5,9),true,(189483/500000)⟩⟩, .regular ⟨.polynomial 20,[236, 13, 230],⟨areaIndex (4,5,9),true,(317833/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[22],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(15049/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(15049/50000)⟩, ⟨areaIndex (1,2,5),true,(60783/200000)⟩, ⟨areaIndex (4,5,9),true,(317833/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(189483/500000)⟩, ⟨areaIndex (2,4,5),true,(362279/1000000)⟩, ⟨areaIndex (1,4,9),true,(196189/500000)⟩,
   ⟨areaIndex (0,4,9),true,(411121/1000000)⟩, ⟨areaIndex (0,4,5),true,(15049/50000)⟩, ⟨areaIndex (0,3,7),true,(55353/500000)⟩,
   ⟨areaIndex (2,4,8),true,(70871/500000)⟩, ⟨areaIndex (1,4,7),true,(819/4000)⟩, ⟨areaIndex (4,7,9),true,(23657/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[4],⟨areaIndex (2,3,4),false,(637721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[229, 243, 272, 9, 287, 25, 268],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[229, 241, 17, 276, 37, 12, 36],⟨areaIndex (1,7,8),true,(17591/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[230, 242, 18, 277, 11, 39, 23],⟨areaIndex (3,7,8),true,(79027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[231, 243, 19, 278, 10, 6],⟨areaIndex (4,8,9),true,(66077/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[231, 260, 269, 3, 206, 14, 252],⟨areaIndex (4,7,8),true,(12461/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,1,9, true⟩,[230, 245, 36, 207, 229, 228],⟨areaIndex (1,8,9),false,(97713/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[231, 246, 37, 208, 5, 259, 24],⟨areaIndex (2,7,8),true,(1339/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 240, 267, 5, 274, 255, 254],⟨areaIndex (3,4,7),true,(133561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 0, 261, 264, 295, 294, 293],⟨areaIndex (0,1,7),true,(6901/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 1, 262, 265, 11, 275, 33],⟨areaIndex (1,5,7),true,(35517/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 2, 263, 266, 38, 15],⟨areaIndex (2,5,7),true,(1949/12500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(1949/12500)⟩, ⟨areaIndex (1,5,7),true,(35517/100000)⟩, ⟨areaIndex (0,1,7),true,(6901/62500)⟩,
   ⟨areaIndex (3,4,7),true,(133561/1000000)⟩, ⟨areaIndex (2,7,8),true,(1339/12500)⟩, ⟨areaIndex (1,8,9),false,(97713/125000)⟩,
   ⟨areaIndex (4,7,8),true,(12461/125000)⟩, ⟨areaIndex (4,8,9),true,(66077/500000)⟩, ⟨areaIndex (3,7,8),true,(79027/500000)⟩,
   ⟨areaIndex (1,7,8),true,(17591/100000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (2,3,4),false,(637721/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 3, 264, 267, 203, 260],⟨areaIndex (3,5,7),false,(628899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[231, 24, 262, 265, 13, 20, 38],⟨areaIndex (0,5,7),true,(66761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 249, 10, 258, 279, 3],⟨areaIndex (1,5,8),true,(145233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 250, 11, 259, 42, 3],⟨areaIndex (2,5,8),true,(15949/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[232, 249, 11, 255, 23, 41],⟨areaIndex (0,5,8),true,(115041/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 252],⟨areaIndex (2,3,5),true,(70697/100000)⟩⟩,
   .regular ⟨.polynomial 0,[292, 1, 257],⟨areaIndex (0,4,5),true,(301041/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 290, 253],⟨areaIndex (0,5,9),true,(103961/200000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 284, 275],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 28,[222, 6, 260],⟨areaIndex (1,4,5),true,(166201/500000)⟩⟩,
   .regular ⟨.polynomial 29,[277, 274, 13],⟨areaIndex (2,3,4),true,(319561/1000000)⟩⟩, .regular ⟨.polynomial 30,[32, 7, 262],⟨areaIndex (2,4,5),true,(181167/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(181167/500000)⟩, ⟨areaIndex (2,3,4),true,(319561/1000000)⟩, ⟨areaIndex (1,4,5),true,(166201/500000)⟩,
   ⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,5,9),true,(103961/200000)⟩, ⟨areaIndex (0,4,5),true,(301041/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(70697/100000)⟩, ⟨areaIndex (0,5,8),true,(115041/1000000)⟩, ⟨areaIndex (2,5,8),true,(15949/125000)⟩,
   ⟨areaIndex (1,5,8),true,(145233/1000000)⟩, ⟨areaIndex (0,5,7),true,(66761/200000)⟩, ⟨areaIndex (3,5,7),false,(628899/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[268, 20, 259],⟨areaIndex (3,5,7),true,(172027/500000)⟩⟩, .regular ⟨.polynomial 32,[264, 19, 260],⟨areaIndex (4,5,7),true,(35711/125000)⟩⟩,
   .regular ⟨.polynomial 33,[265, 21, 259],⟨areaIndex (4,5,9),true,(159077/500000)⟩⟩, .regular ⟨.polynomial 3,[9, 279, 282, 3, 26],⟨areaIndex (2,5,7),true,(77969/500000)⟩⟩,
   .regular ⟨.polynomial 49,[302, 1, 34, 267, 255],⟨areaIndex (4,8,9),true,(33053/250000)⟩⟩, .regular ⟨.polynomial 35,[10, 262, 9, 268, 245],⟨areaIndex (0,5,8),true,(115187/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 265, 2, 274, 17],⟨areaIndex (2,5,8),true,(31901/250000)⟩⟩, .regular ⟨.polynomial 39,[12, 295, 5, 316, 17, 297, 256],⟨areaIndex (0,4,7),true,(55993/250000)⟩⟩,
   .regular ⟨.polynomial 11,[276, 37, 265, 298, 35, 233, 256],⟨areaIndex (3,8,9),true,(193077/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 287, 267, 10, 6, 288, 224],⟨areaIndex (4,7,9),true,(94681/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 8, 299, 286, 35, 25, 225],⟨areaIndex (1,4,7),true,(102383/500000)⟩⟩, .regular ⟨.polynomial 42,[315, 274, 17, 309, 35, 282, 264],⟨areaIndex (2,4,8),true,(28363/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(28363/200000)⟩, ⟨areaIndex (1,4,7),true,(102383/500000)⟩, ⟨areaIndex (4,7,9),true,(94681/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(193077/1000000)⟩, ⟨areaIndex (0,4,7),true,(55993/250000)⟩, ⟨areaIndex (2,5,8),true,(31901/250000)⟩,
   ⟨areaIndex (0,5,8),true,(115187/1000000)⟩, ⟨areaIndex (4,8,9),true,(33053/250000)⟩, ⟨areaIndex (2,5,7),true,(77969/500000)⟩,
   ⟨areaIndex (4,5,9),true,(159077/500000)⟩, ⟨areaIndex (4,5,7),true,(35711/125000)⟩, ⟨areaIndex (3,5,7),true,(172027/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 43,[321, 270, 300, 16, 26, 39, 258],⟨areaIndex (0,3,7),true,(110857/1000000)⟩⟩, .regular ⟨.polynomial 44,[311, 7, 276],⟨areaIndex (0,4,5),true,(301187/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 309, 4],⟨areaIndex (0,4,9),true,(411653/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 298, 5],⟨areaIndex (1,4,9),true,(392447/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 9, 279],⟨areaIndex (2,4,5),true,(362419/1000000)⟩⟩, .regular ⟨.polynomial 19,[285, 8, 274],⟨areaIndex (3,5,9),true,(379077/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[281, 13, 275],⟨areaIndex (4,5,9),true,(79553/250000)⟩⟩, .regular ⟨.polynomial 22,[22],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(301187/1000000)⟩⟩, .regular ⟨.polynomial 47,[22],⟨areaIndex (2,4,5),false,(680439/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[5],⟨areaIndex (2,3,4),false,(637581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[275, 289, 318, 10, 333, 26, 314],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (2,3,4),false,(637581/1000000)⟩, ⟨areaIndex (2,4,5),false,(680439/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(301187/1000000)⟩, ⟨areaIndex (1,2,5),true,(303919/1000000)⟩, ⟨areaIndex (4,5,9),true,(79553/250000)⟩,
   ⟨areaIndex (3,5,9),true,(379077/1000000)⟩, ⟨areaIndex (2,4,5),true,(362419/1000000)⟩, ⟨areaIndex (1,4,9),true,(392447/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(411653/1000000)⟩, ⟨areaIndex (0,4,5),true,(301187/1000000)⟩, ⟨areaIndex (0,3,7),true,(110857/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[275, 287, 18, 322, 11, 39, 23],⟨areaIndex (3,7,8),true,(158231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[276, 288, 19, 323, 10, 6],⟨areaIndex (4,8,9),true,(132319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[276, 305, 314, 2, 251, 14, 297],⟨areaIndex (4,7,8),true,(49849/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[275, 290, 36, 252, 3, 303, 23],⟨areaIndex (2,7,8),true,(21429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 43, 304, 307, 338, 337, 336],⟨areaIndex (0,1,7),true,(5521/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 44, 305, 308, 9, 318, 31],⟨areaIndex (1,5,7),true,(355191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 45, 306, 309, 36, 13],⟨areaIndex (2,5,7),true,(31197/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 46, 307, 310, 246, 303],⟨areaIndex (3,5,7),false,(314419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[274, 22, 305, 308, 11, 18, 36],⟨areaIndex (0,5,7),true,(334127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 292, 8, 301, 322, 3],⟨areaIndex (1,5,8),true,(581/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 293, 9, 302, 40, 3],⟨areaIndex (2,5,8),true,(127623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[275, 292, 9, 298, 21, 39],⟨areaIndex (0,5,8),true,(115207/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(115207/1000000)⟩, ⟨areaIndex (2,5,8),true,(127623/1000000)⟩, ⟨areaIndex (1,5,8),true,(581/4000)⟩,
   ⟨areaIndex (0,5,7),true,(334127/1000000)⟩, ⟨areaIndex (3,5,7),false,(314419/500000)⟩, ⟨areaIndex (2,5,7),true,(31197/200000)⟩,
   ⟨areaIndex (1,5,7),true,(355191/1000000)⟩, ⟨areaIndex (0,1,7),true,(5521/50000)⟩, ⟨areaIndex (2,7,8),true,(21429/200000)⟩,
   ⟨areaIndex (4,7,8),true,(49849/500000)⟩, ⟨areaIndex (4,8,9),true,(132319/1000000)⟩, ⟨areaIndex (3,7,8),true,(158231/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 25,[8, 295],⟨areaIndex (2,3,5),true,(141399/200000)⟩⟩, .regular ⟨.polynomial 0,[335, 1, 300],⟨areaIndex (0,4,5),true,(301207/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 333, 296],⟨areaIndex (0,5,9),true,(520127/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 327, 318],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 28,[265, 6, 303],⟨areaIndex (1,4,5),true,(332419/1000000)⟩⟩, .regular ⟨.polynomial 30,[29, 6, 304],⟨areaIndex (2,4,5),true,(181219/500000)⟩⟩,
   .regular ⟨.polynomial 48,[310, 17, 301],⟨areaIndex (3,5,7),true,(344231/1000000)⟩⟩, .regular ⟨.polynomial 32,[306, 16, 302],⟨areaIndex (4,5,7),true,(142849/500000)⟩⟩,
   .regular ⟨.polynomial 33,[307, 18, 301],⟨areaIndex (4,5,9),true,(318319/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 321, 324, 3, 22],⟨areaIndex (2,5,7),true,(155991/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[344, 1, 31, 309, 297],⟨areaIndex (4,8,9),true,(66169/500000)⟩⟩, .regular ⟨.polynomial 35,[9, 304, 8, 310, 287],⟨areaIndex (0,5,8),true,(23051/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(23051/200000)⟩, ⟨areaIndex (4,8,9),true,(66169/500000)⟩, ⟨areaIndex (2,5,7),true,(155991/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(318319/1000000)⟩, ⟨areaIndex (4,5,7),true,(142849/500000)⟩, ⟨areaIndex (3,5,7),true,(344231/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(181219/500000)⟩, ⟨areaIndex (1,4,5),true,(332419/1000000)⟩, ⟨areaIndex (1,2,3),true,(3799/12500)⟩,
   ⟨areaIndex (0,5,9),true,(520127/1000000)⟩, ⟨areaIndex (0,4,5),true,(301207/1000000)⟩, ⟨areaIndex (2,3,5),true,(141399/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[11, 307, 2, 316, 16],⟨areaIndex (2,5,8),true,(31907/250000)⟩⟩, .regular ⟨.polynomial 39,[11, 337, 5, 358, 16, 339, 298],⟨areaIndex (0,4,7),true,(224131/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[318, 34, 307, 340, 32, 275, 298],⟨areaIndex (3,8,9),true,(96553/500000)⟩⟩, .regular ⟨.polynomial 41,[7, 329, 309, 52, 6, 330, 266],⟨areaIndex (4,7,9),true,(94699/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 8, 341, 328, 32, 67, 267],⟨areaIndex (1,4,7),true,(20477/100000)⟩⟩, .regular ⟨.polynomial 42,[357, 316, 16, 351, 32, 324, 306],⟨areaIndex (2,4,8),true,(141839/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[363, 312, 342, 15, 25, 36, 300],⟨areaIndex (0,3,7),true,(55451/500000)⟩⟩, .regular ⟨.polynomial 44,[353, 7, 318],⟨areaIndex (0,4,5),true,(60251/200000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 351, 4],⟨areaIndex (0,4,9),true,(41183/100000)⟩⟩, .regular ⟨.polynomial 45,[4, 340, 5],⟨areaIndex (1,4,9),true,(392469/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 9, 321],⟨areaIndex (2,4,5),true,(362467/1000000)⟩⟩, .regular ⟨.polynomial 19,[327, 8, 316],⟨areaIndex (3,5,9),true,(189553/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(189553/500000)⟩, ⟨areaIndex (2,4,5),true,(362467/1000000)⟩, ⟨areaIndex (1,4,9),true,(392469/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(41183/100000)⟩, ⟨areaIndex (0,4,5),true,(60251/200000)⟩, ⟨areaIndex (0,3,7),true,(55451/500000)⟩,
   ⟨areaIndex (2,4,8),true,(141839/1000000)⟩, ⟨areaIndex (1,4,7),true,(20477/100000)⟩, ⟨areaIndex (4,7,9),true,(94699/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(96553/500000)⟩, ⟨areaIndex (0,4,7),true,(224131/1000000)⟩, ⟨areaIndex (2,5,8),true,(31907/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 20,[323, 13, 317],⟨areaIndex (4,5,9),true,(159169/500000)⟩⟩, .regular ⟨.polynomial 22,[21],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(60251/200000)⟩⟩, .regular ⟨.polynomial 47,[4],⟨areaIndex (2,3,4),false,(637533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[315, 327, 16, 362, 9, 79, 21],⟨areaIndex (3,7,8),true,(158293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[316, 328, 17, 363, 8, 4],⟨areaIndex (4,8,9),true,(66187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[316, 345, 354, 42, 291, 12, 337],⟨areaIndex (4,7,8),true,(99701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[315, 330, 33, 292, 43, 343, 21],⟨areaIndex (2,7,8),true,(107153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 83, 344, 347, 378, 377, 376],⟨areaIndex (0,1,7),true,(110421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 84, 345, 348, 7, 358, 28],⟨areaIndex (1,5,7),true,(355199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 85, 346, 349, 33, 11],⟨areaIndex (2,5,7),true,(156007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 86, 347, 350, 286, 343],⟨areaIndex (3,5,7),false,(628817/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(628817/1000000)⟩, ⟨areaIndex (2,5,7),true,(156007/1000000)⟩, ⟨areaIndex (1,5,7),true,(355199/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(110421/1000000)⟩, ⟨areaIndex (2,7,8),true,(107153/1000000)⟩, ⟨areaIndex (4,7,8),true,(99701/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(66187/500000)⟩, ⟨areaIndex (3,7,8),true,(158293/1000000)⟩, ⟨areaIndex (2,3,4),false,(637533/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(60251/200000)⟩, ⟨areaIndex (1,2,5),true,(3799/12500)⟩, ⟨areaIndex (4,5,9),true,(159169/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[314, 20, 345, 348, 9, 16, 33],⟨areaIndex (0,5,7),true,(167117/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 332, 8, 341, 362, 3],⟨areaIndex (1,5,8),true,(18157/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 333, 9, 342, 37, 3],⟨areaIndex (2,5,8),true,(25527/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[315, 332, 9, 338, 19, 36],⟨areaIndex (0,5,8),true,(57631/500000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 335],⟨areaIndex (2,3,5),true,(707003/1000000)⟩⟩, .regular ⟨.polynomial 0,[375, 1, 340],⟨areaIndex (0,4,5),true,(150631/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 373, 336],⟨areaIndex (0,5,9),true,(260117/500000)⟩⟩, .regular ⟨.polynomial 30,[25, 4, 342],⟨areaIndex (2,4,5),true,(181237/500000)⟩⟩,
   .regular ⟨.polynomial 48,[348, 15, 339],⟨areaIndex (3,5,7),true,(344293/1000000)⟩⟩, .regular ⟨.polynomial 32,[344, 14, 340],⟨areaIndex (4,5,7),true,(285701/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[345, 16, 339],⟨areaIndex (4,5,9),true,(159187/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 359, 362, 3, 19],⟨areaIndex (2,5,7),true,(156009/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(156009/1000000)⟩, ⟨areaIndex (4,5,9),true,(159187/500000)⟩, ⟨areaIndex (4,5,7),true,(285701/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(344293/1000000)⟩, ⟨areaIndex (2,4,5),true,(181237/500000)⟩, ⟨areaIndex (0,5,9),true,(260117/500000)⟩,
   ⟨areaIndex (0,4,5),true,(150631/500000)⟩, ⟨areaIndex (2,3,5),true,(707003/1000000)⟩, ⟨areaIndex (0,5,8),true,(57631/500000)⟩,
   ⟨areaIndex (2,5,8),true,(25527/200000)⟩, ⟨areaIndex (1,5,8),true,(18157/125000)⟩, ⟨areaIndex (0,5,7),true,(167117/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 49,[382, 1, 27, 347, 335],⟨areaIndex (4,8,9),true,(6619/50000)⟩⟩, .regular ⟨.polynomial 35,[7, 342, 6, 348, 325],⟨areaIndex (0,5,8),true,(57639/500000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 345, 2, 354, 14],⟨areaIndex (2,5,8),true,(31909/250000)⟩⟩, .regular ⟨.polynomial 39,[9, 375, 5, 396, 14, 377, 336],⟨areaIndex (0,4,7),true,(224183/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[356, 30, 345, 378, 28, 313, 336],⟨areaIndex (3,8,9),true,(96557/500000)⟩⟩, .regular ⟨.polynomial 41,[7, 367, 347, 90, 6, 368, 304],⟨areaIndex (4,7,9),true,(18941/200000)⟩⟩,
   .regular ⟨.polynomial 13,[50, 8, 379, 366, 28, 105, 305],⟨areaIndex (1,4,7),true,(51193/250000)⟩⟩, .regular ⟨.polynomial 42,[395, 354, 14, 389, 28, 362, 344],⟨areaIndex (2,4,8),true,(141847/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[401, 350, 380, 13, 23, 32, 338],⟨areaIndex (0,3,7),true,(110917/1000000)⟩⟩, .regular ⟨.polynomial 44,[391, 7, 356],⟨areaIndex (0,4,5),true,(150639/500000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 389, 4],⟨areaIndex (0,4,9),true,(25743/62500)⟩⟩, .regular ⟨.polynomial 45,[4, 378, 5],⟨areaIndex (1,4,9),true,(392477/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(392477/1000000)⟩, ⟨areaIndex (0,4,9),true,(25743/62500)⟩, ⟨areaIndex (0,4,5),true,(150639/500000)⟩,
   ⟨areaIndex (0,3,7),true,(110917/1000000)⟩, ⟨areaIndex (2,4,8),true,(141847/1000000)⟩, ⟨areaIndex (1,4,7),true,(51193/250000)⟩,
   ⟨areaIndex (4,7,9),true,(18941/200000)⟩, ⟨areaIndex (3,8,9),true,(96557/500000)⟩, ⟨areaIndex (0,4,7),true,(224183/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(31909/250000)⟩, ⟨areaIndex (0,5,8),true,(57639/500000)⟩, ⟨areaIndex (4,8,9),true,(6619/50000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 46,[4, 9, 359],⟨areaIndex (2,4,5),true,(362483/1000000)⟩⟩, .regular ⟨.polynomial 19,[365, 8, 354],⟨areaIndex (3,5,9),true,(189557/500000)⟩⟩,
   .regular ⟨.polynomial 20,[361, 13, 355],⟨areaIndex (4,5,9),true,(15919/50000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (0,2,5),true,(150639/500000)⟩⟩,
   .regular ⟨.polynomial 47,[3],⟨areaIndex (2,3,4),false,(637517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[352, 364, 15, 399, 32, 10, 31],⟨areaIndex (1,7,8),true,(22/125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[353, 365, 16, 400, 9, 117, 21],⟨areaIndex (3,7,8),true,(79157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[354, 366, 17, 401, 8, 4],⟨areaIndex (4,8,9),true,(16549/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[354, 383, 392, 80, 329, 12, 375],⟨areaIndex (4,7,8),true,(49851/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,1,9, true⟩,[353, 368, 31, 330, 352, 351],⟨areaIndex (1,8,9),false,(195423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[354, 369, 32, 331, 82, 382, 22],⟨areaIndex (2,7,8),true,(26789/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 363, 390, 5, 397, 378, 377],⟨areaIndex (3,4,7),true,(66781/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(66781/500000)⟩, ⟨areaIndex (2,7,8),true,(26789/250000)⟩, ⟨areaIndex (1,8,9),false,(195423/250000)⟩,
   ⟨areaIndex (4,7,8),true,(49851/500000)⟩, ⟨areaIndex (4,8,9),true,(16549/125000)⟩, ⟨areaIndex (3,7,8),true,(79157/500000)⟩,
   ⟨areaIndex (1,7,8),true,(22/125)⟩, ⟨areaIndex (2,3,4),false,(637517/1000000)⟩, ⟨areaIndex (0,2,5),true,(150639/500000)⟩,
   ⟨areaIndex (4,5,9),true,(15919/50000)⟩, ⟨areaIndex (3,5,9),true,(189557/500000)⟩, ⟨areaIndex (2,4,5),true,(362483/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 0, 384, 387, 418, 417, 416],⟨areaIndex (0,1,7),true,(55211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 1, 385, 388, 324, 381],⟨areaIndex (3,5,7),false,(62881/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[352, 20, 383, 386, 10, 16, 31],⟨areaIndex (0,5,7),true,(334269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[1, 370, 8, 379, 391, 386, 385],⟨areaIndex (2,6,8),true,(120509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[352, 369, 8, 375, 18, 33],⟨areaIndex (0,5,8),true,(1441/12500)⟩⟩, .regular ⟨.polynomial 25,[6, 372],⟨areaIndex (2,3,5),true,(353503/500000)⟩⟩,
   .regular ⟨.polynomial 0,[412, 1, 377],⟨areaIndex (0,4,5),true,(1883/6250)⟩⟩, .regular ⟨.polynomial 26,[4, 410, 373],⟨areaIndex (0,5,9),true,(520269/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[395, 392, 8],⟨areaIndex (2,3,4),true,(159781/500000)⟩⟩, .regular ⟨.polynomial 48,[385, 14, 376],⟨areaIndex (3,5,7),true,(172157/500000)⟩⟩,
   .regular ⟨.polynomial 32,[381, 13, 377],⟨areaIndex (4,5,7),true,(142851/500000)⟩⟩, .regular ⟨.polynomial 33,[382, 15, 376],⟨areaIndex (4,5,9),true,(39799/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(39799/125000)⟩, ⟨areaIndex (4,5,7),true,(142851/500000)⟩, ⟨areaIndex (3,5,7),true,(172157/500000)⟩,
   ⟨areaIndex (2,3,4),true,(159781/500000)⟩, ⟨areaIndex (0,5,9),true,(520269/1000000)⟩, ⟨areaIndex (0,4,5),true,(1883/6250)⟩,
   ⟨areaIndex (2,3,5),true,(353503/500000)⟩, ⟨areaIndex (0,5,8),true,(1441/12500)⟩, ⟨areaIndex (2,6,8),true,(120509/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(334269/1000000)⟩, ⟨areaIndex (3,5,7),false,(62881/100000)⟩, ⟨areaIndex (0,1,7),true,(55211/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 35,[5, 377, 4, 383, 360],⟨areaIndex (0,5,8),true,(23057/200000)⟩⟩, .regular ⟨.polynomial 11,[389, 25, 378, 411, 23, 346, 369],⟨areaIndex (3,8,9),true,(193117/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 400, 380, 5, 2, 401, 337],⟨areaIndex (4,7,9),true,(94707/1000000)⟩⟩, .regular ⟨.polynomial 43,[432, 381, 411, 7, 14, 25, 369],⟨areaIndex (0,3,7),true,(110921/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 384, 396, 12, 10, 386, 102],⟨areaIndex (3,6,8),true,(78389/500000)⟩⟩, .regular ⟨.polynomial 45,[34, 408, 2],⟨areaIndex (1,4,9),true,(392479/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[394, 1, 386],⟨areaIndex (3,5,6),true,(171389/500000)⟩⟩, .regular ⟨.polynomial 19,[395, 5, 384],⟨areaIndex (3,5,9),true,(379117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[379, 391, 7, 426, 4, 20, 10],⟨areaIndex (3,7,8),true,(158321/1000000)⟩⟩, .regular ⟨.polynomial 48,[397, 0, 388],⟨areaIndex (3,5,7),true,(344321/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[398, 4, 387, 420, 2, 355, 378],⟨areaIndex (3,8,9),true,(96559/500000)⟩⟩, .regular ⟨.polynomial 19,[399, 0, 388],⟨areaIndex (3,5,9),true,(189559/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(189559/500000)⟩, ⟨areaIndex (3,8,9),true,(96559/500000)⟩, ⟨areaIndex (3,5,7),true,(344321/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(158321/1000000)⟩, ⟨areaIndex (3,5,9),true,(379117/1000000)⟩, ⟨areaIndex (3,5,6),true,(171389/500000)⟩,
   ⟨areaIndex (1,4,9),true,(392479/1000000)⟩, ⟨areaIndex (3,6,8),true,(78389/500000)⟩, ⟨areaIndex (0,3,7),true,(110921/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(94707/1000000)⟩, ⟨areaIndex (3,8,9),true,(193117/1000000)⟩, ⟨areaIndex (0,5,8),true,(23057/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(120509/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(171389/500000)⟩, ⟨areaIndex (3,5,7),true,(344321/1000000)⟩, ⟨areaIndex (3,5,9),true,(189559/500000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllStage0
