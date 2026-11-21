module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmpmpmH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmhStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7482/15625)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((171661/500000),(164473/200000)), ((128203/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((472133/1000000),(34839/40000)), ((169457/1000000),(632531/1000000)), ((750337/2000000),(77293/125000)), ((457831/1000000),(447367/500000)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
  [⟨areaIndex (2,8,9),false,(539394595003/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(410748387601/500000000000)⟩, ⟨areaIndex (2,4,9),false,(61721125883/100000000000)⟩,
   ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(129522937/200000000)⟩, ⟨areaIndex (1,8,9),false,(1535730375479/2000000000000)⟩,
   ⟨areaIndex (1,5,9),false,(95719627307/100000000000)⟩, ⟨areaIndex (1,4,5),false,(164473/200000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(144758772801/200000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(40696611509/62500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(171661/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(78493883341/500000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(156737185353/250000000000)⟩,
   ⟨areaIndex (1,3,4),true,(216689699/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(4226369513/25000000000)⟩,
   ⟨areaIndex (0,2,8),true,(161120582079/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(1231596463/3125000000)⟩, ⟨areaIndex (0,2,3),true,(167083947923/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(134177685101/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (539394595003/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (61721125883/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (1535730375479/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (164473/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (171661/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (78493883341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (4226369513/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (161120582079/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 0 4 3 5 8 9

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 5 2 3 4 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 2 4 0 5 7 9

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 3 5 0 2 4 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 4 7 1 2 3 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 8 0 1 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 5 9 2 3 4 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,5,7,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,3,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,5,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (3,5,8,9)

def clause13 : Clause := [(relation13.index facts false).getD []]

def terms14 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,4,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,5,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (1,2,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,3,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (3,5,7) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,5,9) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 8 0 2 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 4 8 0 3 5 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 9 0 1 3 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (4,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (4,5,7) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 3 4 5 7 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 4 3 5 8 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 0 8 2 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[39, 38, 19],⟨areaIndex (1,4,5),true,(342987/1000000)⟩⟩, .regular ⟨.polynomial 1,[62, 42, 59, 45, 13],⟨areaIndex (1,2,5),true,(8087/62500)⟩⟩,
   .regular ⟨.polynomial 2,[37, 33, 36, 34, 6],⟨areaIndex (2,5,7),true,(148963/1000000)⟩⟩, .regular ⟨.polynomial 3,[26, 51, 17, 56, 25, 52, 12],⟨areaIndex (3,8,9),true,(46709/500000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 2, 35, 45, 38, 3, 8],⟨areaIndex (1,5,7),true,(157867/1000000)⟩⟩, .regular ⟨.polynomial 5,[20, 60, 50, 37, 51, 36, 7],⟨areaIndex (0,5,7),true,(153153/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 29, 55, 41, 60, 34, 17],⟨areaIndex (2,4,8),true,(33/250)⟩⟩, .regular ⟨.polynomial 7,[51, 27, 48, 38, 5, 34, 10],⟨areaIndex (1,4,7),true,(77257/500000)⟩⟩,
   .regular ⟨.polynomial 8,[68, 27, 49, 57, 66, 34, 19],⟨areaIndex (1,4,8),true,(94169/1000000)⟩⟩, .regular ⟨.polynomial 9,[45, 24, 40, 31, 43, 27, 10],⟨areaIndex (3,4,7),true,(18951/200000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 55, 25],⟨areaIndex (0,5,9),true,(339153/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 42, 1],⟨areaIndex (2,3,4),true,(56151/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(56151/200000)⟩, ⟨areaIndex (0,5,9),true,(339153/1000000)⟩, ⟨areaIndex (3,4,7),true,(18951/200000)⟩,
   ⟨areaIndex (1,4,8),true,(94169/1000000)⟩, ⟨areaIndex (1,4,7),true,(77257/500000)⟩, ⟨areaIndex (2,4,8),true,(33/250)⟩,
   ⟨areaIndex (0,5,7),true,(153153/1000000)⟩, ⟨areaIndex (1,5,7),true,(157867/1000000)⟩, ⟨areaIndex (3,8,9),true,(46709/500000)⟩,
   ⟨areaIndex (2,5,7),true,(148963/1000000)⟩, ⟨areaIndex (1,2,5),true,(8087/62500)⟩, ⟨areaIndex (1,4,5),true,(342987/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 41, 27],⟨areaIndex (2,5,9),true,(334963/1000000)⟩⟩, .regular ⟨.polynomial 13,[36, 9, 27],⟨areaIndex (3,5,9),true,(139709/500000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (4,5,9),false,(665037/1000000)⟩⟩, .regular ⟨.polynomial 15,[65],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 16,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 16,[52],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 17,[6],⟨areaIndex (2,4,5),false,(143849/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[29, 40, 64, 71, 80, 63, 62],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[29, 39, 67, 69, 77, 12, 15],⟨areaIndex (1,7,8),true,(54619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[30, 40, 68, 70, 73, 11, 45],⟨areaIndex (3,7,8),true,(29281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[31, 41, 69, 71, 73, 47, 8],⟨areaIndex (3,8,9),true,(140851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[31, 57, 63, 3, 14, 16, 49],⟨areaIndex (4,7,8),true,(49191/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49191/500000)⟩, ⟨areaIndex (3,8,9),true,(140851/1000000)⟩, ⟨areaIndex (3,7,8),true,(29281/250000)⟩,
   ⟨areaIndex (1,7,8),true,(54619/500000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (2,4,5),false,(143849/200000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),false,(665037/1000000)⟩, ⟨areaIndex (3,5,9),true,(139709/500000)⟩, ⟨areaIndex (2,5,9),true,(334963/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[31, 43, 62, 15, 4, 55, 21],⟨areaIndex (2,7,8),true,(101893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[30, 38, 62, 4, 67, 51, 50],⟨areaIndex (3,4,7),true,(5399/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[30, 0, 57, 60, 87, 86, 85],⟨areaIndex (0,1,7),true,(2203/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[31, 1, 58, 61, 10, 55],⟨areaIndex (3,5,7),false,(158287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[32, 2, 59, 62, 9, 10],⟨areaIndex (4,5,7),false,(69577/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[31, 46, 58, 60, 13, 79, 18],⟨areaIndex (0,5,7),true,(288063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[30, 43, 59, 5, 18, 56, 55],⟨areaIndex (3,4,7),true,(125371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 47, 9, 54, 66, 28],⟨areaIndex (2,5,8),true,(61909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 48, 8, 51, 82, 2],⟨areaIndex (0,5,8),true,(18949/200000)⟩⟩, .regular ⟨.polynomial 18,[8, 49],⟨areaIndex (2,3,5),true,(701743/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[83, 1, 53],⟨areaIndex (0,4,5),true,(56149/200000)⟩⟩, .regular ⟨.polynomial 20,[5, 80, 50],⟨areaIndex (0,5,9),true,(474063/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(474063/1000000)⟩, ⟨areaIndex (0,4,5),true,(56149/200000)⟩, ⟨areaIndex (2,3,5),true,(701743/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(18949/200000)⟩, ⟨areaIndex (2,5,8),true,(61909/500000)⟩, ⟨areaIndex (3,4,7),true,(125371/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(288063/1000000)⟩, ⟨areaIndex (4,5,7),false,(69577/125000)⟩, ⟨areaIndex (3,5,7),false,(158287/250000)⟩,
   ⟨areaIndex (0,1,7),true,(2203/20000)⟩, ⟨areaIndex (3,4,7),true,(5399/50000)⟩, ⟨areaIndex (2,7,8),true,(101893/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[16, 76, 70],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 22,[71, 68, 6],⟨areaIndex (2,3,4),true,(311371/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[31, 6, 57],⟨areaIndex (2,4,5),true,(174409/500000)⟩⟩, .regular ⟨.polynomial 24,[62, 17, 55],⟨areaIndex (3,5,7),true,(75781/250000)⟩⟩,
   .regular ⟨.polynomial 25,[63, 17, 54],⟨areaIndex (3,5,9),true,(326851/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 72, 75, 2, 45],⟨areaIndex (2,5,7),true,(9429/62500)⟩⟩,
   .regular ⟨.polynomial 26,[7, 56, 6, 61, 27],⟨areaIndex (0,5,8),true,(105553/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 59, 1, 66, 15],⟨areaIndex (2,5,8),true,(25047/200000)⟩⟩,
   .regular ⟨.polynomial 28,[100, 63, 10, 93, 28, 70, 55],⟨areaIndex (2,4,8),true,(6947/50000)⟩⟩, .regular ⟨.polynomial 29,[4, 94, 9, 71, 96, 64, 56],⟨areaIndex (4,8,9),true,(114109/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[106, 61, 86, 10, 19, 5, 52],⟨areaIndex (0,3,7),true,(10031/100000)⟩⟩, .regular ⟨.polynomial 31,[0, 92, 68],⟨areaIndex (0,3,9),true,(28631/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(28631/100000)⟩, ⟨areaIndex (0,3,7),true,(10031/100000)⟩, ⟨areaIndex (4,8,9),true,(114109/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(6947/50000)⟩, ⟨areaIndex (2,5,8),true,(25047/200000)⟩, ⟨areaIndex (0,5,8),true,(105553/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(9429/62500)⟩, ⟨areaIndex (3,5,9),true,(326851/1000000)⟩, ⟨areaIndex (3,5,7),true,(75781/250000)⟩,
   ⟨areaIndex (2,4,5),true,(174409/500000)⟩, ⟨areaIndex (2,3,4),true,(311371/1000000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[97, 5, 67],⟨areaIndex (0,4,5),true,(291553/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 5, 68],⟨areaIndex (2,4,5),true,(14287/40000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 79, 65],⟨areaIndex (2,5,9),true,(10527/31250)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (4,5,9),false,(20723/31250)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (0,2,5),true,(291553/1000000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(25713/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[64, 75, 99, 7, 115, 17, 97],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[64, 74, 12, 104, 8, 24, 15],⟨areaIndex (3,7,8),true,(16253/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[65, 75, 13, 105, 8, 81, 15],⟨areaIndex (3,8,9),true,(29577/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[64, 76, 95, 48, 2, 88, 15],⟨areaIndex (2,7,8),true,(25601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 27, 89, 92, 119, 118, 117],⟨areaIndex (0,1,7),true,(55139/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 28, 90, 93, 25, 9],⟨areaIndex (2,5,7),true,(153197/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(153197/1000000)⟩, ⟨areaIndex (0,1,7),true,(55139/500000)⟩, ⟨areaIndex (2,7,8),true,(25601/250000)⟩,
   ⟨areaIndex (3,8,9),true,(29577/200000)⟩, ⟨areaIndex (3,7,8),true,(16253/125000)⟩, ⟨areaIndex (1,2,7),true,(29393/250000)⟩,
   ⟨areaIndex (2,3,4),false,(25713/40000)⟩, ⟨areaIndex (0,2,5),true,(291553/1000000)⟩, ⟨areaIndex (4,5,9),false,(20723/31250)⟩,
   ⟨areaIndex (2,5,9),true,(10527/31250)⟩, ⟨areaIndex (2,4,5),true,(14287/40000)⟩, ⟨areaIndex (0,4,5),true,(291553/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 29, 91, 94, 43, 88],⟨areaIndex (3,5,7),false,(631107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[63, 78, 90, 92, 8, 12, 25],⟨areaIndex (0,5,7),true,(319053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[62, 75, 91, 4, 24, 88, 87],⟨areaIndex (3,4,7),true,(2613/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 79, 7, 86, 29, 3],⟨areaIndex (2,5,8),true,(3937/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 78, 18, 83, 15, 28],⟨areaIndex (0,5,8),true,(26843/250000)⟩⟩, .regular ⟨.polynomial 18,[7, 81],⟨areaIndex (2,3,5),true,(351127/500000)⟩⟩,
   .regular ⟨.polynomial 19,[115, 1, 85],⟨areaIndex (0,4,5),true,(73343/250000)⟩⟩, .regular ⟨.polynomial 20,[5, 112, 82],⟨areaIndex (0,5,9),true,(505053/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 108, 102],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 22,[103, 100, 6],⟨areaIndex (2,3,4),true,(6333/20000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 6, 89],⟨areaIndex (2,4,5),true,(89481/250000)⟩⟩, .regular ⟨.polynomial 24,[94, 15, 87],⟨areaIndex (3,5,7),true,(39503/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(39503/125000)⟩, ⟨areaIndex (2,4,5),true,(89481/250000)⟩, ⟨areaIndex (2,3,4),true,(6333/20000)⟩,
   ⟨areaIndex (1,2,3),true,(75893/250000)⟩, ⟨areaIndex (0,5,9),true,(505053/1000000)⟩, ⟨areaIndex (0,4,5),true,(73343/250000)⟩,
   ⟨areaIndex (2,3,5),true,(351127/500000)⟩, ⟨areaIndex (0,5,8),true,(26843/250000)⟩, ⟨areaIndex (2,5,8),true,(3937/31250)⟩,
   ⟨areaIndex (3,4,7),true,(2613/20000)⟩, ⟨areaIndex (0,5,7),true,(319053/1000000)⟩, ⟨areaIndex (3,5,7),false,(631107/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[95, 15, 86],⟨areaIndex (3,5,9),true,(66777/200000)⟩⟩, .regular ⟨.polynomial 2,[7, 104, 107, 2, 19],⟨areaIndex (2,5,7),true,(7669/50000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 88, 6, 93, 22],⟨areaIndex (0,5,8),true,(111973/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 91, 1, 98, 14],⟨areaIndex (2,5,8),true,(63043/500000)⟩⟩,
   .regular ⟨.polynomial 28,[132, 95, 10, 125, 23, 102, 87],⟨areaIndex (2,4,8),true,(877/6250)⟩⟩, .regular ⟨.polynomial 29,[4, 126, 9, 103, 29, 96, 88],⟨areaIndex (4,8,9),true,(118899/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[138, 93, 118, 10, 19, 5, 84],⟨areaIndex (0,3,7),true,(4167/40000)⟩⟩, .regular ⟨.polynomial 31,[0, 124, 100],⟨areaIndex (0,3,9),true,(11607/40000)⟩⟩,
   .regular ⟨.polynomial 32,[129, 5, 99],⟨areaIndex (0,4,5),true,(297973/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 5, 100],⟨areaIndex (2,4,5),true,(179703/500000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 111, 97],⟨areaIndex (2,5,9),true,(16969/50000)⟩⟩, .regular ⟨.polynomial 34,[102, 5, 97],⟨areaIndex (4,5,9),true,(304899/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(304899/1000000)⟩, ⟨areaIndex (2,5,9),true,(16969/50000)⟩, ⟨areaIndex (2,4,5),true,(179703/500000)⟩,
   ⟨areaIndex (0,4,5),true,(297973/1000000)⟩, ⟨areaIndex (0,3,9),true,(11607/40000)⟩, ⟨areaIndex (0,3,7),true,(4167/40000)⟩,
   ⟨areaIndex (4,8,9),true,(118899/1000000)⟩, ⟨areaIndex (2,4,8),true,(877/6250)⟩, ⟨areaIndex (2,5,8),true,(63043/500000)⟩,
   ⟨areaIndex (0,5,8),true,(111973/1000000)⟩, ⟨areaIndex (2,5,7),true,(7669/50000)⟩, ⟨areaIndex (3,5,9),true,(66777/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[1],⟨areaIndex (4,5,9),false,(33031/50000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (0,2,5),true,(297973/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[16],⟨areaIndex (2,4,5),false,(13667/20000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,4),false,(320297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[98, 109, 133, 9, 149, 19, 131],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[98, 108, 14, 138, 10, 26, 17],⟨areaIndex (3,7,8),true,(135491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[99, 109, 15, 139, 10, 115, 17],⟨areaIndex (3,8,9),true,(74643/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[99, 125, 131, 2, 82, 14, 117],⟨areaIndex (4,7,8),true,(99497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[99, 111, 130, 83, 3, 123, 18],⟨areaIndex (2,7,8),true,(102727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 30, 124, 127, 154, 153, 152],⟨areaIndex (0,1,7),true,(55169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 31, 125, 128, 28, 12],⟨areaIndex (2,5,7),true,(154129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 32, 126, 129, 78, 123],⟨areaIndex (3,5,7),false,(630147/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(630147/1000000)⟩, ⟨areaIndex (2,5,7),true,(154129/1000000)⟩, ⟨areaIndex (0,1,7),true,(55169/500000)⟩,
   ⟨areaIndex (2,7,8),true,(102727/1000000)⟩, ⟨areaIndex (4,7,8),true,(99497/1000000)⟩, ⟨areaIndex (3,8,9),true,(74643/500000)⟩,
   ⟨areaIndex (3,7,8),true,(135491/1000000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (2,3,4),false,(320297/500000)⟩,
   ⟨areaIndex (2,4,5),false,(13667/20000)⟩, ⟨areaIndex (0,2,5),true,(297973/1000000)⟩, ⟨areaIndex (4,5,9),false,(33031/50000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[98, 113, 125, 127, 10, 15, 28],⟨areaIndex (0,5,7),true,(13167/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[97, 110, 126, 4, 27, 123, 122],⟨areaIndex (3,4,7),true,(3289/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 114, 8, 121, 32, 3],⟨areaIndex (2,5,8),true,(31597/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[14, 113, 21, 118, 18, 31],⟨areaIndex (0,5,8),true,(113047/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 116],⟨areaIndex (2,3,5),true,(702577/1000000)⟩⟩, .regular ⟨.polynomial 19,[150, 1, 120],⟨areaIndex (0,4,5),true,(299047/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 147, 117],⟨areaIndex (0,5,9),true,(20607/40000)⟩⟩, .regular ⟨.polynomial 21,[14, 143, 137],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[138, 135, 6],⟨areaIndex (2,3,4),true,(7939/25000)⟩⟩, .regular ⟨.polynomial 23,[28, 6, 124],⟨areaIndex (2,4,5),true,(89927/250000)⟩⟩,
   .regular ⟨.polynomial 24,[129, 16, 122],⟨areaIndex (3,5,7),true,(321491/1000000)⟩⟩, .regular ⟨.polynomial 25,[130, 16, 121],⟨areaIndex (3,5,9),true,(167643/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(167643/500000)⟩, ⟨areaIndex (3,5,7),true,(321491/1000000)⟩, ⟨areaIndex (2,4,5),true,(89927/250000)⟩,
   ⟨areaIndex (2,3,4),true,(7939/25000)⟩, ⟨areaIndex (1,2,3),true,(303879/1000000)⟩, ⟨areaIndex (0,5,9),true,(20607/40000)⟩,
   ⟨areaIndex (0,4,5),true,(299047/1000000)⟩, ⟨areaIndex (2,3,5),true,(702577/1000000)⟩, ⟨areaIndex (0,5,8),true,(113047/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(31597/250000)⟩, ⟨areaIndex (3,4,7),true,(3289/25000)⟩, ⟨areaIndex (0,5,7),true,(13167/40000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[127, 16, 124],⟨areaIndex (4,5,7),true,(285497/1000000)⟩⟩, .regular ⟨.polynomial 2,[8, 140, 143, 3, 21],⟨areaIndex (2,5,7),true,(7711/50000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 124, 7, 129, 25],⟨areaIndex (0,5,8),true,(114623/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 127, 1, 134, 15],⟨areaIndex (2,5,8),true,(2529/20000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 145, 127, 7, 28, 146, 95],⟨areaIndex (4,7,9),true,(46549/500000)⟩⟩, .regular ⟨.polynomial 37,[136, 143, 127, 8, 5, 36, 26],⟨areaIndex (3,8,9),true,(37509/250000)⟩⟩,
   .regular ⟨.polynomial 28,[170, 133, 13, 163, 28, 140, 125],⟨areaIndex (2,4,8),true,(141033/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 164, 12, 141, 35, 134, 126],⟨areaIndex (4,8,9),true,(4821/40000)⟩⟩,
   .regular ⟨.polynomial 30,[176, 131, 156, 13, 22, 8, 122],⟨areaIndex (0,3,7),true,(105341/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 162, 138],⟨areaIndex (0,3,9),true,(291341/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[167, 7, 137],⟨areaIndex (0,4,5),true,(300623/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 7, 138],⟨areaIndex (2,4,5),true,(360483/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(360483/1000000)⟩, ⟨areaIndex (0,4,5),true,(300623/1000000)⟩, ⟨areaIndex (0,3,9),true,(291341/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(105341/1000000)⟩, ⟨areaIndex (4,8,9),true,(4821/40000)⟩, ⟨areaIndex (2,4,8),true,(141033/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(37509/250000)⟩, ⟨areaIndex (4,7,9),true,(46549/500000)⟩, ⟨areaIndex (2,5,8),true,(2529/20000)⟩,
   ⟨areaIndex (0,5,8),true,(114623/1000000)⟩, ⟨areaIndex (2,5,7),true,(7711/50000)⟩, ⟨areaIndex (4,5,7),true,(285497/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[151, 149, 7],⟨areaIndex (2,4,9),true,(139549/500000)⟩⟩, .regular ⟨.polynomial 12,[11, 150, 136],⟨areaIndex (2,5,9),true,(17011/50000)⟩⟩,
   .regular ⟨.polynomial 13,[145, 8, 136],⟨areaIndex (3,5,9),true,(84009/250000)⟩⟩, .regular ⟨.polynomial 34,[142, 7, 137],⟨areaIndex (4,5,9),true,(12261/40000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (4,5,9),false,(32989/50000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (0,2,5),true,(300623/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[21],⟨areaIndex (2,4,5),false,(17061/25000)⟩⟩, .regular ⟨.polynomial 17,[7],⟨areaIndex (2,3,4),false,(639517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[138, 149, 173, 11, 189, 24, 171],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[138, 148, 18, 178, 12, 31, 22],⟨areaIndex (3,7,8),true,(68633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[138, 164, 170, 1, 121, 15, 156],⟨areaIndex (4,7,8),true,(99593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[138, 150, 169, 122, 2, 162, 21],⟨areaIndex (2,7,8),true,(102827/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(102827/1000000)⟩, ⟨areaIndex (4,7,8),true,(99593/1000000)⟩, ⟨areaIndex (3,7,8),true,(68633/500000)⟩,
   ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (2,3,4),false,(639517/1000000)⟩, ⟨areaIndex (2,4,5),false,(17061/25000)⟩,
   ⟨areaIndex (0,2,5),true,(300623/1000000)⟩, ⟨areaIndex (4,5,9),false,(32989/50000)⟩, ⟨areaIndex (4,5,9),true,(12261/40000)⟩,
   ⟨areaIndex (3,5,9),true,(84009/250000)⟩, ⟨areaIndex (2,5,9),true,(17011/50000)⟩, ⟨areaIndex (2,4,9),true,(139549/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 34, 163, 166, 193, 192, 191],⟨areaIndex (0,1,7),true,(110367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 35, 164, 167, 32, 13],⟨areaIndex (2,5,7),true,(4831/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 36, 165, 168, 117, 162],⟨areaIndex (3,5,7),false,(7871/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[137, 22, 164, 166, 9, 16, 32],⟨areaIndex (0,5,7),true,(332951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[136, 149, 165, 4, 31, 162, 161],⟨areaIndex (3,4,7),true,(131717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 153, 7, 160, 36, 3],⟨areaIndex (2,5,8),true,(63299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[13, 152, 22, 157, 19, 35],⟨areaIndex (0,5,8),true,(114991/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 155],⟨areaIndex (2,3,5),true,(702677/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[189, 1, 159],⟨areaIndex (0,4,5),true,(300991/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 186, 156],⟨areaIndex (0,5,9),true,(518951/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 182, 176],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 22,[177, 174, 6],⟨areaIndex (2,3,4),true,(317717/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(317717/1000000)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,5,9),true,(518951/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(300991/1000000)⟩, ⟨areaIndex (2,3,5),true,(702677/1000000)⟩, ⟨areaIndex (0,5,8),true,(114991/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(63299/500000)⟩, ⟨areaIndex (3,4,7),true,(131717/1000000)⟩, ⟨areaIndex (0,5,7),true,(332951/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(7871/12500)⟩, ⟨areaIndex (2,5,7),true,(4831/31250)⟩, ⟨areaIndex (0,1,7),true,(110367/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[29, 6, 163],⟨areaIndex (2,4,5),true,(360631/1000000)⟩⟩, .regular ⟨.polynomial 24,[168, 15, 161],⟨areaIndex (3,5,7),true,(161633/500000)⟩⟩,
   .regular ⟨.polynomial 35,[165, 15, 162],⟨areaIndex (4,5,7),true,(285593/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 178, 181, 2, 19],⟨areaIndex (2,5,7),true,(38657/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 162, 6, 167, 23],⟨areaIndex (0,5,8),true,(4623/40000)⟩⟩, .regular ⟨.polynomial 27,[9, 165, 1, 172, 14],⟨areaIndex (2,5,8),true,(63309/500000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 183, 165, 6, 26, 184, 133],⟨areaIndex (4,7,9),true,(9329/100000)⟩⟩, .regular ⟨.polynomial 37,[174, 30, 165, 7, 28, 36, 24],⟨areaIndex (3,8,9),true,(18847/125000)⟩⟩,
   .regular ⟨.polynomial 28,[208, 171, 12, 201, 26, 178, 163],⟨areaIndex (2,4,8),true,(35331/250000)⟩⟩, .regular ⟨.polynomial 29,[30, 202, 11, 179, 35, 172, 164],⟨areaIndex (4,8,9),true,(121127/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[214, 169, 194, 12, 21, 31, 160],⟨areaIndex (0,3,7),true,(26451/250000)⟩⟩, .regular ⟨.polynomial 31,[0, 200, 176],⟨areaIndex (0,3,9),true,(72951/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(72951/250000)⟩, ⟨areaIndex (0,3,7),true,(26451/250000)⟩, ⟨areaIndex (4,8,9),true,(121127/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(35331/250000)⟩, ⟨areaIndex (3,8,9),true,(18847/125000)⟩, ⟨areaIndex (4,7,9),true,(9329/100000)⟩,
   ⟨areaIndex (2,5,8),true,(63309/500000)⟩, ⟨areaIndex (0,5,8),true,(4623/40000)⟩, ⟨areaIndex (2,5,7),true,(38657/250000)⟩,
   ⟨areaIndex (4,5,7),true,(285593/1000000)⟩, ⟨areaIndex (3,5,7),true,(161633/500000)⟩, ⟨areaIndex (2,4,5),true,(360631/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[205, 7, 175],⟨areaIndex (0,4,5),true,(12063/40000)⟩⟩, .regular ⟨.polynomial 33,[4, 7, 176],⟨areaIndex (2,4,5),true,(180471/500000)⟩⟩,
   .regular ⟨.polynomial 38,[189, 187, 7],⟨areaIndex (2,4,9),true,(27929/100000)⟩⟩, .regular ⟨.polynomial 12,[11, 188, 174],⟨areaIndex (2,5,9),true,(85157/250000)⟩⟩,
   .regular ⟨.polynomial 13,[183, 8, 174],⟨areaIndex (3,5,9),true,(42097/125000)⟩⟩, .regular ⟨.polynomial 34,[180, 7, 175],⟨areaIndex (4,5,9),true,(307127/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (4,5,9),false,(164843/250000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (0,2,5),true,(12063/40000)⟩⟩,
   .regular ⟨.polynomial 17,[20],⟨areaIndex (2,4,5),false,(682283/1000000)⟩⟩, .regular ⟨.polynomial 17,[7],⟨areaIndex (2,3,4),false,(319529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[176, 187, 211, 11, 227, 23, 209],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[176, 186, 18, 216, 12, 30, 21],⟨areaIndex (3,7,8),true,(137883/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(137883/1000000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (2,3,4),false,(319529/500000)⟩,
   ⟨areaIndex (2,4,5),false,(682283/1000000)⟩, ⟨areaIndex (0,2,5),true,(12063/40000)⟩, ⟨areaIndex (4,5,9),false,(164843/250000)⟩,
   ⟨areaIndex (4,5,9),true,(307127/1000000)⟩, ⟨areaIndex (3,5,9),true,(42097/125000)⟩, ⟨areaIndex (2,5,9),true,(85157/250000)⟩,
   ⟨areaIndex (2,4,9),true,(27929/100000)⟩, ⟨areaIndex (2,4,5),true,(180471/500000)⟩, ⟨areaIndex (0,4,5),true,(12063/40000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[176, 202, 208, 1, 159, 15, 194],⟨areaIndex (4,7,8),true,(6227/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[176, 188, 207, 160, 2, 200, 21],⟨areaIndex (2,7,8),true,(823/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 33, 201, 204, 231, 230, 229],⟨areaIndex (0,1,7),true,(5519/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 34, 202, 205, 31, 13],⟨areaIndex (2,5,7),true,(4837/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 35, 203, 206, 155, 200],⟨areaIndex (3,5,7),false,(629481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[175, 22, 202, 204, 9, 16, 31],⟨areaIndex (0,5,7),true,(41791/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[174, 187, 203, 4, 30, 200, 199],⟨areaIndex (3,4,7),true,(4117/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 191, 7, 198, 35, 3],⟨areaIndex (2,5,8),true,(126681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[13, 190, 22, 195, 19, 34],⟨areaIndex (0,5,8),true,(115729/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 193],⟨areaIndex (2,3,5),true,(28109/40000)⟩⟩,
   .regular ⟨.polynomial 19,[227, 1, 197],⟨areaIndex (0,4,5),true,(301729/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 224, 194],⟨areaIndex (0,5,9),true,(65041/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(65041/125000)⟩, ⟨areaIndex (0,4,5),true,(301729/1000000)⟩, ⟨areaIndex (2,3,5),true,(28109/40000)⟩,
   ⟨areaIndex (0,5,8),true,(115729/1000000)⟩, ⟨areaIndex (2,5,8),true,(126681/1000000)⟩, ⟨areaIndex (3,4,7),true,(4117/31250)⟩,
   ⟨areaIndex (0,5,7),true,(41791/125000)⟩, ⟨areaIndex (3,5,7),false,(629481/1000000)⟩, ⟨areaIndex (2,5,7),true,(4837/31250)⟩,
   ⟨areaIndex (0,1,7),true,(5519/50000)⟩, ⟨areaIndex (2,7,8),true,(823/8000)⟩, ⟨areaIndex (4,7,8),true,(6227/62500)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 21,[13, 220, 214],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 22,[215, 212, 6],⟨areaIndex (2,3,4),true,(19859/62500)⟩⟩,
   .regular ⟨.polynomial 23,[29, 6, 201],⟨areaIndex (2,4,5),true,(72201/200000)⟩⟩, .regular ⟨.polynomial 24,[206, 15, 199],⟨areaIndex (3,5,7),true,(323883/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[203, 15, 200],⟨areaIndex (4,5,7),true,(4463/15625)⟩⟩, .regular ⟨.polynomial 2,[7, 216, 219, 2, 19],⟨areaIndex (2,5,7),true,(154801/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 200, 6, 205, 23],⟨areaIndex (0,5,8),true,(23189/200000)⟩⟩, .regular ⟨.polynomial 27,[9, 203, 1, 210, 14],⟨areaIndex (2,5,8),true,(126691/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 221, 203, 6, 26, 222, 171],⟨areaIndex (4,7,9),true,(93359/1000000)⟩⟩, .regular ⟨.polynomial 37,[212, 30, 203, 7, 28, 36, 24],⟨areaIndex (3,8,9),true,(151137/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[246, 209, 12, 239, 26, 216, 201],⟨areaIndex (2,4,8),true,(141429/1000000)⟩⟩, .regular ⟨.polynomial 29,[30, 240, 11, 217, 35, 210, 202],⟨areaIndex (4,8,9),true,(121399/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(121399/1000000)⟩, ⟨areaIndex (2,4,8),true,(141429/1000000)⟩, ⟨areaIndex (3,8,9),true,(151137/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93359/1000000)⟩, ⟨areaIndex (2,5,8),true,(126691/1000000)⟩, ⟨areaIndex (0,5,8),true,(23189/200000)⟩,
   ⟨areaIndex (2,5,7),true,(154801/1000000)⟩, ⟨areaIndex (4,5,7),true,(4463/15625)⟩, ⟨areaIndex (3,5,7),true,(323883/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(72201/200000)⟩, ⟨areaIndex (2,3,4),true,(19859/62500)⟩, ⟨areaIndex (1,2,3),true,(303919/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[252, 207, 232, 12, 21, 31, 198],⟨areaIndex (0,3,7),true,(26507/250000)⟩⟩, .regular ⟨.polynomial 31,[0, 238, 214],⟨areaIndex (0,3,9),true,(73007/250000)⟩⟩,
   .regular ⟨.polynomial 32,[243, 7, 213],⟨areaIndex (0,4,5),true,(60389/200000)⟩⟩, .regular ⟨.polynomial 33,[4, 7, 214],⟨areaIndex (2,4,5),true,(2257/6250)⟩⟩,
   .regular ⟨.polynomial 38,[227, 225, 7],⟨areaIndex (2,4,9),true,(279359/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 226, 212],⟨areaIndex (2,5,9),true,(340801/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[221, 8, 212],⟨areaIndex (3,5,9),true,(337137/1000000)⟩⟩, .regular ⟨.polynomial 34,[218, 7, 213],⟨areaIndex (4,5,9),true,(307399/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (4,5,9),false,(659199/1000000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (0,2,5),true,(60389/200000)⟩⟩,
   .regular ⟨.polynomial 17,[20],⟨areaIndex (2,4,5),false,(42641/62500)⟩⟩, .regular ⟨.polynomial 17,[7],⟨areaIndex (2,3,4),false,(3993/6250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(3993/6250)⟩, ⟨areaIndex (2,4,5),false,(42641/62500)⟩, ⟨areaIndex (0,2,5),true,(60389/200000)⟩,
   ⟨areaIndex (4,5,9),false,(659199/1000000)⟩, ⟨areaIndex (4,5,9),true,(307399/1000000)⟩, ⟨areaIndex (3,5,9),true,(337137/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(340801/1000000)⟩, ⟨areaIndex (2,4,9),true,(279359/1000000)⟩, ⟨areaIndex (2,4,5),true,(2257/6250)⟩,
   ⟨areaIndex (0,4,5),true,(60389/200000)⟩, ⟨areaIndex (0,3,9),true,(73007/250000)⟩, ⟨areaIndex (0,3,7),true,(26507/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[214, 225, 249, 11, 265, 23, 247],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[214, 224, 18, 254, 12, 30, 21],⟨areaIndex (3,7,8),true,(138139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[214, 240, 246, 1, 197, 15, 232],⟨areaIndex (4,7,8),true,(49823/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[214, 226, 245, 198, 2, 238, 21],⟨areaIndex (2,7,8),true,(51447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 33, 239, 242, 269, 268, 267],⟨areaIndex (0,1,7),true,(22077/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 34, 240, 243, 31, 13],⟨areaIndex (2,5,7),true,(7743/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 35, 241, 244, 193, 238],⟨areaIndex (3,5,7),false,(157351/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[213, 22, 240, 242, 9, 16, 31],⟨areaIndex (0,5,7),true,(6697/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[212, 225, 241, 4, 30, 238, 237],⟨areaIndex (3,4,7),true,(131749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 229, 7, 236, 35, 3],⟨areaIndex (2,5,8),true,(25343/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[13, 228, 22, 233, 19, 34],⟨areaIndex (0,5,8),true,(58003/500000)⟩⟩, .regular ⟨.polynomial 18,[7, 231],⟨areaIndex (2,3,5),true,(87843/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(87843/125000)⟩, ⟨areaIndex (0,5,8),true,(58003/500000)⟩, ⟨areaIndex (2,5,8),true,(25343/200000)⟩,
   ⟨areaIndex (3,4,7),true,(131749/1000000)⟩, ⟨areaIndex (0,5,7),true,(6697/20000)⟩, ⟨areaIndex (3,5,7),false,(157351/250000)⟩,
   ⟨areaIndex (2,5,7),true,(7743/50000)⟩, ⟨areaIndex (0,1,7),true,(22077/200000)⟩, ⟨areaIndex (2,7,8),true,(51447/500000)⟩,
   ⟨areaIndex (4,7,8),true,(49823/500000)⟩, ⟨areaIndex (3,7,8),true,(138139/1000000)⟩, ⟨areaIndex (1,2,7),true,(737/6250)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 19,[265, 1, 235],⟨areaIndex (0,4,5),true,(151003/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 262, 232],⟨areaIndex (0,5,9),true,(10417/20000)⟩⟩,
   .regular ⟨.polynomial 22,[252, 249, 5],⟨areaIndex (2,3,4),true,(317749/1000000)⟩⟩, .regular ⟨.polynomial 23,[28, 5, 238],⟨areaIndex (2,4,5),true,(45143/125000)⟩⟩,
   .regular ⟨.polynomial 24,[243, 14, 236],⟨areaIndex (3,5,7),true,(324139/1000000)⟩⟩, .regular ⟨.polynomial 35,[240, 14, 237],⟨areaIndex (4,5,7),true,(142823/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 253, 256, 2, 18],⟨areaIndex (2,5,7),true,(154867/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 237, 5, 242, 22],⟨areaIndex (0,5,8),true,(14511/125000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 240, 1, 247, 13],⟨areaIndex (2,5,8),true,(126719/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 258, 240, 6, 25, 259, 208],⟨areaIndex (4,7,9),true,(93389/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[249, 29, 240, 7, 27, 35, 23],⟨areaIndex (3,8,9),true,(1891/12500)⟩⟩, .regular ⟨.polynomial 28,[283, 246, 11, 276, 25, 253, 238],⟨areaIndex (2,4,8),true,(14147/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(14147/100000)⟩, ⟨areaIndex (3,8,9),true,(1891/12500)⟩, ⟨areaIndex (4,7,9),true,(93389/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(126719/1000000)⟩, ⟨areaIndex (0,5,8),true,(14511/125000)⟩, ⟨areaIndex (2,5,7),true,(154867/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(142823/500000)⟩, ⟨areaIndex (3,5,7),true,(324139/1000000)⟩, ⟨areaIndex (2,4,5),true,(45143/125000)⟩,
   ⟨areaIndex (2,3,4),true,(317749/1000000)⟩, ⟨areaIndex (0,5,9),true,(10417/20000)⟩, ⟨areaIndex (0,4,5),true,(151003/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 29,[29, 277, 10, 254, 34, 247, 239],⟨areaIndex (4,8,9),true,(30379/250000)⟩⟩, .regular ⟨.polynomial 30,[289, 244, 269, 11, 20, 30, 235],⟨areaIndex (0,3,7),true,(53061/500000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 275, 251],⟨areaIndex (0,3,9),true,(146061/500000)⟩⟩, .regular ⟨.polynomial 32,[280, 7, 250],⟨areaIndex (0,4,5),true,(37761/125000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 7, 251],⟨areaIndex (2,4,5),true,(361189/1000000)⟩⟩, .regular ⟨.polynomial 38,[264, 262, 7],⟨areaIndex (2,4,9),true,(279389/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 263, 249],⟨areaIndex (2,5,9),true,(340867/1000000)⟩⟩, .regular ⟨.polynomial 13,[258, 8, 249],⟨areaIndex (3,5,9),true,(1054/3125)⟩⟩,
   .regular ⟨.polynomial 34,[255, 7, 250],⟨areaIndex (4,5,9),true,(76879/250000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (4,5,9),false,(659133/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (0,2,5),true,(37761/125000)⟩⟩, .regular ⟨.polynomial 17,[20],⟨areaIndex (2,4,5),false,(682251/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(682251/1000000)⟩, ⟨areaIndex (0,2,5),true,(37761/125000)⟩, ⟨areaIndex (4,5,9),false,(659133/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(76879/250000)⟩, ⟨areaIndex (3,5,9),true,(1054/3125)⟩, ⟨areaIndex (2,5,9),true,(340867/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(279389/1000000)⟩, ⟨areaIndex (2,4,5),true,(361189/1000000)⟩, ⟨areaIndex (0,4,5),true,(37761/125000)⟩,
   ⟨areaIndex (0,3,9),true,(146061/500000)⟩, ⟨areaIndex (0,3,7),true,(53061/500000)⟩, ⟨areaIndex (4,8,9),true,(30379/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 17,[7],⟨areaIndex (2,3,4),false,(638811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[250, 260, 17, 290, 11, 28, 20],⟨areaIndex (3,7,8),true,(27649/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[250, 276, 282, 37, 233, 14, 268],⟨areaIndex (4,7,8),true,(99651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[250, 262, 281, 234, 38, 274, 20],⟨areaIndex (2,7,8),true,(51451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 31, 275, 278, 305, 304, 303],⟨areaIndex (0,1,7),true,(55193/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 32, 276, 279, 29, 12],⟨areaIndex (2,5,7),true,(15489/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 33, 277, 280, 229, 274],⟨areaIndex (3,5,7),false,(314687/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[249, 21, 276, 278, 8, 15, 29],⟨areaIndex (0,5,7),true,(6701/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[248, 261, 277, 4, 29, 274, 273],⟨areaIndex (3,4,7),true,(527/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 265, 7, 272, 33, 3],⟨areaIndex (2,5,8),true,(126729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 264, 21, 269, 18, 32],⟨areaIndex (0,5,8),true,(116111/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 267],⟨areaIndex (2,3,5),true,(21961/31250)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(21961/31250)⟩, ⟨areaIndex (0,5,8),true,(116111/1000000)⟩, ⟨areaIndex (2,5,8),true,(126729/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(527/4000)⟩, ⟨areaIndex (0,5,7),true,(6701/20000)⟩, ⟨areaIndex (3,5,7),false,(314687/500000)⟩,
   ⟨areaIndex (2,5,7),true,(15489/100000)⟩, ⟨areaIndex (0,1,7),true,(55193/500000)⟩, ⟨areaIndex (2,7,8),true,(51451/500000)⟩,
   ⟨areaIndex (4,7,8),true,(99651/1000000)⟩, ⟨areaIndex (3,7,8),true,(27649/200000)⟩, ⟨areaIndex (2,3,4),false,(638811/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 19,[301, 1, 271],⟨areaIndex (0,4,5),true,(302111/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 298, 268],⟨areaIndex (0,5,9),true,(10421/20000)⟩⟩,
   .regular ⟨.polynomial 22,[288, 285, 5],⟨areaIndex (2,3,4),true,(1271/4000)⟩⟩, .regular ⟨.polynomial 23,[27, 5, 274],⟨areaIndex (2,4,5),true,(361199/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[279, 14, 272],⟨areaIndex (3,5,7),true,(64849/200000)⟩⟩, .regular ⟨.polynomial 35,[276, 14, 273],⟨areaIndex (4,5,7),true,(285651/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 289, 292, 2, 17],⟨areaIndex (2,5,7),true,(154893/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 273, 5, 278, 21],⟨areaIndex (0,5,8),true,(116143/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 276, 1, 283, 13],⟨areaIndex (2,5,8),true,(12673/100000)⟩⟩, .regular ⟨.polynomial 36,[3, 294, 276, 6, 24, 295, 244],⟨areaIndex (4,7,9),true,(93401/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[285, 28, 276, 7, 26, 34, 22],⟨areaIndex (3,8,9),true,(30267/200000)⟩⟩, .regular ⟨.polynomial 28,[319, 282, 11, 312, 24, 289, 274],⟨areaIndex (2,4,8),true,(70743/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(70743/500000)⟩, ⟨areaIndex (3,8,9),true,(30267/200000)⟩, ⟨areaIndex (4,7,9),true,(93401/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(12673/100000)⟩, ⟨areaIndex (0,5,8),true,(116143/1000000)⟩, ⟨areaIndex (2,5,7),true,(154893/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(285651/1000000)⟩, ⟨areaIndex (3,5,7),true,(64849/200000)⟩, ⟨areaIndex (2,4,5),true,(361199/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(1271/4000)⟩, ⟨areaIndex (0,5,9),true,(10421/20000)⟩, ⟨areaIndex (0,4,5),true,(302111/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[28, 313, 10, 290, 33, 283, 275],⟨areaIndex (4,8,9),true,(60781/500000)⟩⟩, .regular ⟨.polynomial 30,[325, 280, 305, 11, 20, 29, 271],⟨areaIndex (0,3,7),true,(106159/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 311, 287],⟨areaIndex (0,3,9),true,(292159/1000000)⟩⟩, .regular ⟨.polynomial 32,[316, 7, 286],⟨areaIndex (0,4,5),true,(302143/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 7, 287],⟨areaIndex (2,4,5),true,(5644/15625)⟩⟩, .regular ⟨.polynomial 38,[300, 298, 7],⟨areaIndex (2,4,9),true,(279401/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 299, 285],⟨areaIndex (2,5,9),true,(340893/1000000)⟩⟩, .regular ⟨.polynomial 13,[294, 8, 285],⟨areaIndex (3,5,9),true,(67467/200000)⟩⟩,
   .regular ⟨.polynomial 34,[291, 7, 286],⟨areaIndex (4,5,9),true,(153781/500000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (4,5,9),false,(659107/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (0,2,5),true,(302143/1000000)⟩⟩, .regular ⟨.polynomial 17,[20],⟨areaIndex (2,4,5),false,(2729/4000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(2729/4000)⟩, ⟨areaIndex (0,2,5),true,(302143/1000000)⟩, ⟨areaIndex (4,5,9),false,(659107/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(153781/500000)⟩, ⟨areaIndex (3,5,9),true,(67467/200000)⟩, ⟨areaIndex (2,5,9),true,(340893/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(279401/1000000)⟩, ⟨areaIndex (2,4,5),true,(5644/15625)⟩, ⟨areaIndex (0,4,5),true,(302143/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(292159/1000000)⟩, ⟨areaIndex (0,3,7),true,(106159/1000000)⟩, ⟨areaIndex (4,8,9),true,(60781/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 17,[7],⟨areaIndex (2,3,4),false,(9981/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[286, 296, 17, 326, 333, 22, 25],⟨areaIndex (2,3,8),true,(23083/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[287, 297, 18, 327, 12, 29, 21],⟨areaIndex (3,7,8),true,(138287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[287, 313, 319, 74, 270, 15, 305],⟨areaIndex (4,7,8),true,(49827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[287, 299, 318, 271, 75, 311, 21],⟨areaIndex (2,7,8),true,(20581/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 32, 312, 315, 342, 341, 340],⟨areaIndex (0,1,7),true,(110387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 33, 313, 316, 30, 13],⟨areaIndex (2,5,7),true,(77451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 34, 314, 317, 266, 311],⟨areaIndex (3,5,7),false,(314681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[286, 22, 313, 315, 9, 16, 30],⟨areaIndex (0,5,7),true,(335127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 301, 6, 308, 33, 2],⟨areaIndex (2,5,8),true,(63367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 300, 21, 305, 18, 32],⟨areaIndex (0,5,8),true,(14519/125000)⟩⟩, .regular ⟨.polynomial 18,[6, 303],⟨areaIndex (2,3,5),true,(140551/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(140551/200000)⟩, ⟨areaIndex (0,5,8),true,(14519/125000)⟩, ⟨areaIndex (2,5,8),true,(63367/500000)⟩,
   ⟨areaIndex (0,5,7),true,(335127/1000000)⟩, ⟨areaIndex (3,5,7),false,(314681/500000)⟩, ⟨areaIndex (2,5,7),true,(77451/500000)⟩,
   ⟨areaIndex (0,1,7),true,(110387/1000000)⟩, ⟨areaIndex (2,7,8),true,(20581/200000)⟩, ⟨areaIndex (4,7,8),true,(49827/500000)⟩,
   ⟨areaIndex (3,7,8),true,(138287/1000000)⟩, ⟨areaIndex (2,3,8),true,(23083/62500)⟩, ⟨areaIndex (2,3,4),false,(9981/15625)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 19,[337, 1, 307],⟨areaIndex (0,4,5),true,(37769/125000)⟩⟩, .regular ⟨.polynomial 20,[4, 334, 304],⟨areaIndex (0,5,9),true,(521127/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[26, 4, 309],⟨areaIndex (2,4,5),true,(18061/50000)⟩⟩, .regular ⟨.polynomial 24,[314, 12, 307],⟨areaIndex (3,5,7),true,(324287/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[311, 12, 308],⟨areaIndex (4,5,7),true,(142827/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 324, 327, 2, 16],⟨areaIndex (2,5,7),true,(154903/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 308, 4, 313, 20],⟨areaIndex (0,5,8),true,(29041/250000)⟩⟩, .regular ⟨.polynomial 27,[7, 311, 1, 318, 11],⟨areaIndex (2,5,8),true,(25347/200000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 329, 311, 41, 23, 330, 279],⟨areaIndex (4,7,9),true,(46703/500000)⟩⟩, .regular ⟨.polynomial 37,[320, 27, 311, 42, 25, 33, 21],⟨areaIndex (3,8,9),true,(37839/250000)⟩⟩,
   .regular ⟨.polynomial 28,[354, 317, 10, 347, 23, 324, 309],⟨areaIndex (2,4,8),true,(35373/250000)⟩⟩, .regular ⟨.polynomial 29,[27, 348, 9, 325, 32, 318, 310],⟨areaIndex (4,8,9),true,(6079/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(6079/50000)⟩, ⟨areaIndex (2,4,8),true,(35373/250000)⟩, ⟨areaIndex (3,8,9),true,(37839/250000)⟩,
   ⟨areaIndex (4,7,9),true,(46703/500000)⟩, ⟨areaIndex (2,5,8),true,(25347/200000)⟩, ⟨areaIndex (0,5,8),true,(29041/250000)⟩,
   ⟨areaIndex (2,5,7),true,(154903/1000000)⟩, ⟨areaIndex (4,5,7),true,(142827/500000)⟩, ⟨areaIndex (3,5,7),true,(324287/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(18061/50000)⟩, ⟨areaIndex (0,5,9),true,(521127/1000000)⟩, ⟨areaIndex (0,4,5),true,(37769/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 30,[360, 315, 340, 10, 18, 28, 306],⟨areaIndex (0,3,7),true,(106173/1000000)⟩⟩, .regular ⟨.polynomial 32,[350, 6, 320],⟨areaIndex (0,4,5),true,(75541/250000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 6, 321],⟨areaIndex (2,4,5),true,(361227/1000000)⟩⟩, .regular ⟨.polynomial 38,[334, 332, 6],⟨areaIndex (2,4,9),true,(139703/500000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 333, 319],⟨areaIndex (2,5,9),true,(340903/1000000)⟩⟩, .regular ⟨.polynomial 13,[328, 7, 319],⟨areaIndex (3,5,9),true,(84339/250000)⟩⟩,
   .regular ⟨.polynomial 34,[325, 6, 320],⟨areaIndex (4,5,9),true,(15379/50000)⟩⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (4,5,9),false,(659097/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (0,2,5),true,(75541/250000)⟩⟩, .regular ⟨.polynomial 16,[21],⟨areaIndex (3,4,5),false,(59449/200000)⟩⟩,
   .regular ⟨.polynomial 17,[7],⟨areaIndex (2,3,4),false,(638773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[320, 330, 16, 360, 10, 62, 19],⟨areaIndex (3,7,8),true,(138303/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(138303/1000000)⟩, ⟨areaIndex (2,3,4),false,(638773/1000000)⟩, ⟨areaIndex (3,4,5),false,(59449/200000)⟩,
   ⟨areaIndex (0,2,5),true,(75541/250000)⟩, ⟨areaIndex (4,5,9),false,(659097/1000000)⟩, ⟨areaIndex (4,5,9),true,(15379/50000)⟩,
   ⟨areaIndex (3,5,9),true,(84339/250000)⟩, ⟨areaIndex (2,5,9),true,(340903/1000000)⟩, ⟨areaIndex (2,4,9),true,(139703/500000)⟩,
   ⟨areaIndex (2,4,5),true,(361227/1000000)⟩, ⟨areaIndex (0,4,5),true,(75541/250000)⟩, ⟨areaIndex (0,3,7),true,(106173/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[319, 331, 350, 303, 107, 343, 18],⟨areaIndex (2,7,8),true,(51453/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[2, 64, 344, 347, 369, 368],⟨areaIndex (0,2,7),true,(106031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[3, 65, 345, 348, 38, 4],⟨areaIndex (4,5,7),false,(526867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[317, 18, 344, 346, 6, 13, 25],⟨areaIndex (0,5,7),true,(83789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 332, 36, 335, 371, 7, 2],⟨areaIndex (0,2,8),true,(96989/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[9, 331, 17, 336, 15, 27],⟨areaIndex (0,5,8),true,(14521/125000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 334],⟨areaIndex (2,3,5),true,(175689/250000)⟩⟩, .regular ⟨.polynomial 19,[368, 1, 338],⟨areaIndex (0,4,5),true,(37771/125000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 365, 335],⟨areaIndex (0,5,9),true,(130289/250000)⟩⟩, .regular ⟨.polynomial 39,[8, 350, 334],⟨areaIndex (2,8,9),true,(144453/500000)⟩⟩,
   .regular ⟨.polynomial 24,[345, 10, 338],⟨areaIndex (3,5,7),true,(324303/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 337, 2, 342, 15],⟨areaIndex (0,5,8),true,(29043/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(29043/250000)⟩, ⟨areaIndex (3,5,7),true,(324303/1000000)⟩, ⟨areaIndex (2,8,9),true,(144453/500000)⟩,
   ⟨areaIndex (0,5,9),true,(130289/250000)⟩, ⟨areaIndex (0,4,5),true,(37771/125000)⟩, ⟨areaIndex (2,3,5),true,(175689/250000)⟩,
   ⟨areaIndex (0,5,8),true,(14521/125000)⟩, ⟨areaIndex (0,2,8),true,(96989/500000)⟩, ⟨areaIndex (0,5,7),true,(83789/250000)⟩,
   ⟨areaIndex (4,5,7),false,(526867/1000000)⟩, ⟨areaIndex (0,2,7),true,(106031/1000000)⟩, ⟨areaIndex (2,7,8),true,(51453/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 40,[69, 0, 352, 7, 5, 373, 48],⟨areaIndex (0,3,8),true,(88171/500000)⟩⟩, .regular ⟨.polynomial 36,[32, 358, 340, 70, 18, 359, 308],⟨areaIndex (4,7,9),true,(2919/31250)⟩⟩,
   .regular ⟨.polynomial 37,[349, 22, 340, 71, 20, 27, 50],⟨areaIndex (3,8,9),true,(37841/250000)⟩⟩, .regular ⟨.polynomial 38,[358, 356, 1],⟨areaIndex (2,4,9),true,(17463/62500)⟩⟩,
   .regular ⟨.polynomial 13,[351, 1, 342],⟨areaIndex (3,5,9),true,(84341/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(84341/250000)⟩, ⟨areaIndex (2,4,9),true,(17463/62500)⟩, ⟨areaIndex (3,8,9),true,(37841/250000)⟩,
   ⟨areaIndex (4,7,9),true,(2919/31250)⟩, ⟨areaIndex (0,3,8),true,(88171/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(88171/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(1271/4000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(23083/62500)⟩,
   ⟨areaIndex (2,4,5),false,(2729/4000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(17463/62500)⟩,
   ⟨areaIndex (2,8,9),true,(144453/500000)⟩, ⟨areaIndex (3,5,7),true,(324303/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(84341/250000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmhStage0
