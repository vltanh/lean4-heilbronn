module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(487453/1000000)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((66847/200000),(418459/500000)), ((63241/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((464863/1000000),(881851/1000000)), ((40469/250000),(646801/1000000)), ((122907/1000000),(631951/1000000)), ((456119/1000000),(89557/100000)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(410748387601/500000000000)⟩, ⟨areaIndex (2,4,9),false,(155654565023/250000000000)⟩, ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(327928297/500000000)⟩, ⟨areaIndex (1,8,9),false,(399424823447/500000000000)⟩, ⟨areaIndex (1,4,9),false,(43345575499/50000000000)⟩,
   ⟨areaIndex (1,4,5),false,(418459/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(368301248883/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(328143971417/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(66847/200000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(310903291361/500000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(194421391237/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(167083947923/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(6654424501/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (155654565023/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (327928297/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (399424823447/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (43345575499/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (418459/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (368301248883/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (328143971417/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (66847/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (310903291361/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (194421391237/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (6654424501/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 8 1 2 3 5

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 5 2 3 4 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 0 5 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 7 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 5 0 2 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 4 7 1 2 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 8 0 1 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,5,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,7,8,9)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (1,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,4,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,5,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (0,8,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (1,2,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (3,5,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (4,5,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 4 8 0 2 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hbox hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 32, 27],⟨areaIndex (3,5,7),false,(48313/62500)⟩⟩, .regular ⟨.polynomial 1,[58, 40, 55, 42, 13],⟨areaIndex (1,2,5),true,(127649/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 32, 34, 33, 5],⟨areaIndex (2,5,7),true,(72901/500000)⟩⟩, .regular ⟨.polynomial 3,[44, 28, 42, 37, 5],⟨areaIndex (1,3,4),true,(41591/200000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 19, 1, 24, 3],⟨areaIndex (2,5,8),true,(20207/200000)⟩⟩, .regular ⟨.polynomial 5,[46, 50, 38, 57, 3, 53, 12],⟨areaIndex (0,2,8),true,(6461/62500)⟩⟩,
   .regular ⟨.polynomial 6,[30, 4, 36, 45, 38, 43, 9],⟨areaIndex (1,5,7),true,(72917/500000)⟩⟩, .regular ⟨.polynomial 7,[21, 57, 50, 38, 51, 37, 8],⟨areaIndex (0,5,7),true,(149679/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 58, 50, 38, 51, 37, 9],⟨areaIndex (0,7,8),true,(56823/500000)⟩⟩, .regular ⟨.polynomial 9,[59, 29, 55, 42, 3, 34, 20],⟨areaIndex (2,4,8),true,(62671/500000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 28, 49, 40, 8, 34, 12],⟨areaIndex (1,4,7),true,(76923/500000)⟩⟩, .regular ⟨.polynomial 11,[67, 28, 50, 57, 65, 34, 22],⟨areaIndex (1,4,8),true,(749/8000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(749/8000)⟩, ⟨areaIndex (1,4,7),true,(76923/500000)⟩, ⟨areaIndex (2,4,8),true,(62671/500000)⟩,
   ⟨areaIndex (0,7,8),true,(56823/500000)⟩, ⟨areaIndex (0,5,7),true,(149679/1000000)⟩, ⟨areaIndex (1,5,7),true,(72917/500000)⟩,
   ⟨areaIndex (0,2,8),true,(6461/62500)⟩, ⟨areaIndex (2,5,8),true,(20207/200000)⟩, ⟨areaIndex (1,3,4),true,(41591/200000)⟩,
   ⟨areaIndex (2,5,7),true,(72901/500000)⟩, ⟨areaIndex (1,2,5),true,(127649/1000000)⟩, ⟨areaIndex (3,5,7),false,(48313/62500)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4, 55, 26],⟨areaIndex (0,5,9),true,(335679/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 56, 26],⟨areaIndex (0,8,9),true,(149823/500000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 50, 31],⟨areaIndex (1,4,5),true,(2237/8000)⟩⟩, .regular ⟨.polynomial 15,[43],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 16,[57],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 17,[64],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 18,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 18,[52],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[30, 39, 63, 69, 77, 61, 60],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[30, 38, 66, 67, 74, 10, 14],⟨areaIndex (1,7,8),true,(13419/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[31, 39, 67, 68, 73, 56, 55],⟨areaIndex (2,3,8),true,(338361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[32, 40, 68, 69, 72, 47, 44],⟨areaIndex (3,7,8),true,(116483/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(116483/1000000)⟩, ⟨areaIndex (2,3,8),true,(338361/1000000)⟩, ⟨areaIndex (1,7,8),true,(13419/125000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (1,4,5),true,(2237/8000)⟩, ⟨areaIndex (0,8,9),true,(149823/500000)⟩, ⟨areaIndex (0,5,9),true,(335679/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[32, 56, 62, 3, 12, 14, 47],⟨areaIndex (4,7,8),true,(97417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[31, 42, 61, 13, 4, 55, 22],⟨areaIndex (2,7,8),true,(25337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[30, 39, 61, 4, 22, 49, 48],⟨areaIndex (3,4,7),true,(53191/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[30, 0, 57, 59, 84, 83, 82],⟨areaIndex (0,1,7),true,(5489/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[31, 1, 58, 60, 11, 67, 13],⟨areaIndex (1,5,7),true,(163849/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[32, 2, 59, 61, 10, 54],⟨areaIndex (3,5,7),false,(636589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[33, 3, 60, 62, 14, 10],⟨areaIndex (4,5,7),false,(559917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[12, 51, 26, 8, 82, 13],⟨areaIndex (0,2,8),true,(70653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 49, 27, 22, 33, 32],⟨areaIndex (2,8,9),false,(137533/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[34, 49, 59, 63, 15, 80, 20],⟨areaIndex (0,5,7),true,(143733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[35, 50, 60, 64, 2, 80, 20],⟨areaIndex (0,7,8),true,(131081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 48, 61, 9, 69, 58, 57],⟨areaIndex (3,4,7),true,(59077/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(59077/500000)⟩, ⟨areaIndex (0,7,8),true,(131081/1000000)⟩, ⟨areaIndex (0,5,7),true,(143733/500000)⟩,
   ⟨areaIndex (2,8,9),false,(137533/200000)⟩, ⟨areaIndex (0,2,8),true,(70653/500000)⟩, ⟨areaIndex (4,5,7),false,(559917/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(636589/1000000)⟩, ⟨areaIndex (1,5,7),true,(163849/500000)⟩, ⟨areaIndex (0,1,7),true,(5489/50000)⟩,
   ⟨areaIndex (3,4,7),true,(53191/500000)⟩, ⟨areaIndex (2,7,8),true,(25337/250000)⟩, ⟨areaIndex (4,7,8),true,(97417/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 51, 12, 56, 92, 90, 8],⟨areaIndex (0,1,8),true,(106883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 52, 13, 57, 76, 8],⟨areaIndex (1,5,8),true,(69357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 53, 14, 58, 71, 35],⟨areaIndex (2,5,8),true,(122687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 54, 14, 56, 86, 5],⟨areaIndex (0,5,8),true,(94087/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 55],⟨areaIndex (2,3,5),true,(350599/500000)⟩⟩, .regular ⟨.polynomial 20,[87, 1, 58],⟨areaIndex (0,4,5),true,(280087/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 85, 56],⟨areaIndex (0,5,9),true,(236733/500000)⟩⟩, .regular ⟨.polynomial 22,[8, 86, 56],⟨areaIndex (0,8,9),true,(317081/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[23, 82, 76],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 24,[33, 7, 62],⟨areaIndex (1,4,5),true,(325339/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[78, 76, 10],⟨areaIndex (2,3,4),true,(152077/500000)⟩⟩, .regular ⟨.polynomial 26,[37, 8, 64],⟨areaIndex (2,4,5),true,(341029/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(341029/1000000)⟩, ⟨areaIndex (2,3,4),true,(152077/500000)⟩, ⟨areaIndex (1,4,5),true,(325339/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(317081/1000000)⟩, ⟨areaIndex (0,5,9),true,(236733/500000)⟩,
   ⟨areaIndex (0,4,5),true,(280087/1000000)⟩, ⟨areaIndex (2,3,5),true,(350599/500000)⟩, ⟨areaIndex (0,5,8),true,(94087/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(122687/1000000)⟩, ⟨areaIndex (1,5,8),true,(69357/500000)⟩, ⟨areaIndex (0,1,8),true,(106883/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[68, 24, 63],⟨areaIndex (3,5,7),true,(302483/1000000)⟩⟩, .regular ⟨.polynomial 28,[66, 24, 64],⟨areaIndex (4,5,7),true,(283417/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 80, 82, 2, 53],⟨areaIndex (2,5,7),true,(147787/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 66, 17, 68, 20],⟨areaIndex (0,5,8),true,(23567/250000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 67, 1, 72, 22],⟨areaIndex (2,5,8),true,(124029/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 3, 92, 83, 36, 17, 34],⟨areaIndex (1,4,7),true,(3883/20000)⟩⟩,
   .regular ⟨.polynomial 30,[105, 71, 13, 100, 36, 77, 65],⟨areaIndex (2,4,8),true,(69441/500000)⟩⟩, .regular ⟨.polynomial 31,[101, 3, 72],⟨areaIndex (0,4,5),true,(70067/250000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 3, 73],⟨areaIndex (2,4,5),true,(355911/1000000)⟩⟩, .regular ⟨.polynomial 16,[12],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (0,2,5),true,(70067/250000)⟩⟩, .regular ⟨.polynomial 18,[18],⟨areaIndex (3,4,5),false,(149401/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(149401/500000)⟩, ⟨areaIndex (0,2,5),true,(70067/250000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩,
   ⟨areaIndex (2,4,5),true,(355911/1000000)⟩, ⟨areaIndex (0,4,5),true,(70067/250000)⟩, ⟨areaIndex (2,4,8),true,(69441/500000)⟩,
   ⟨areaIndex (1,4,7),true,(3883/20000)⟩, ⟨areaIndex (2,5,8),true,(124029/1000000)⟩, ⟨areaIndex (0,5,8),true,(23567/250000)⟩,
   ⟨areaIndex (2,5,7),true,(147787/1000000)⟩, ⟨areaIndex (4,5,7),true,(283417/1000000)⟩, ⟨areaIndex (3,5,7),true,(302483/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[13],⟨areaIndex (2,4,5),false,(347923/500000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (2,3,4),false,(644089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[72, 81, 105, 111, 119, 17, 102],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[72, 80, 11, 109, 112, 27, 14],⟨areaIndex (3,7,8),true,(122667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[72, 96, 102, 1, 52, 9, 87],⟨areaIndex (4,7,8),true,(3101/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[71, 82, 27, 53, 2, 95, 14],⟨areaIndex (2,7,8),true,(101859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[71, 82, 101, 12, 29, 112, 22],⟨areaIndex (0,7,8),true,(144673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 31, 97, 99, 124, 123, 122],⟨areaIndex (0,1,7),true,(110087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 32, 98, 100, 10, 107, 22],⟨areaIndex (1,5,7),true,(350817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 33, 99, 101, 28, 12],⟨areaIndex (2,5,7),true,(30527/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 34, 100, 102, 51, 95],⟨areaIndex (3,5,7),false,(631649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 35, 101, 103, 10, 11],⟨areaIndex (4,5,7),false,(134511/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(134511/250000)⟩, ⟨areaIndex (3,5,7),false,(631649/1000000)⟩, ⟨areaIndex (2,5,7),true,(30527/200000)⟩,
   ⟨areaIndex (1,5,7),true,(350817/1000000)⟩, ⟨areaIndex (0,1,7),true,(110087/1000000)⟩, ⟨areaIndex (0,7,8),true,(144673/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(101859/1000000)⟩, ⟨areaIndex (4,7,8),true,(3101/31250)⟩, ⟨areaIndex (3,7,8),true,(122667/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (2,3,4),false,(644089/1000000)⟩, ⟨areaIndex (2,4,5),false,(347923/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 89, 19, 17, 73, 72],⟨areaIndex (2,8,9),false,(21133/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[74, 89, 99, 103, 14, 17, 30],⟨areaIndex (0,5,7),true,(2473/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 87, 100, 8, 27, 97, 96],⟨areaIndex (3,4,7),true,(61019/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 90, 11, 95, 131, 129, 7],⟨areaIndex (0,1,8),true,(107037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 91, 12, 96, 115, 7],⟨areaIndex (1,5,8),true,(71601/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 92, 13, 97, 36, 7],⟨areaIndex (2,5,8),true,(7857/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 93, 13, 95, 22, 4],⟨areaIndex (0,5,8),true,(163/1600)⟩⟩, .regular ⟨.polynomial 19,[13, 94],⟨areaIndex (2,3,5),true,(701709/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[126, 1, 97],⟨areaIndex (0,4,5),true,(2303/8000)⟩⟩, .regular ⟨.polynomial 21,[7, 124, 95],⟨areaIndex (0,5,9),true,(3961/8000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 125, 95],⟨areaIndex (0,8,9),true,(330673/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 121, 115],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(75893/250000)⟩, ⟨areaIndex (0,8,9),true,(330673/1000000)⟩, ⟨areaIndex (0,5,9),true,(3961/8000)⟩,
   ⟨areaIndex (0,4,5),true,(2303/8000)⟩, ⟨areaIndex (2,3,5),true,(701709/1000000)⟩, ⟨areaIndex (0,5,8),true,(163/1600)⟩,
   ⟨areaIndex (2,5,8),true,(7857/62500)⟩, ⟨areaIndex (1,5,8),true,(71601/500000)⟩, ⟨areaIndex (0,1,8),true,(107037/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(61019/500000)⟩, ⟨areaIndex (0,5,7),true,(2473/8000)⟩, ⟨areaIndex (2,8,9),false,(21133/31250)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[72, 7, 101],⟨areaIndex (1,4,5),true,(329827/1000000)⟩⟩, .regular ⟨.polynomial 25,[117, 115, 10],⟨areaIndex (2,3,4),true,(154019/500000)⟩⟩,
   .regular ⟨.polynomial 26,[31, 8, 103],⟨areaIndex (2,4,5),true,(178797/500000)⟩⟩, .regular ⟨.polynomial 27,[107, 23, 102],⟨areaIndex (3,5,7),true,(308667/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[105, 23, 103],⟨areaIndex (4,5,7),true,(17827/62500)⟩⟩, .regular ⟨.polynomial 2,[9, 119, 121, 2, 27],⟨areaIndex (2,5,7),true,(19119/125000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 105, 16, 107, 18],⟨areaIndex (0,5,8),true,(10319/100000)⟩⟩, .regular ⟨.polynomial 4,[11, 106, 1, 111, 20],⟨areaIndex (2,5,8),true,(62917/500000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 3, 131, 122, 34, 17, 73],⟨areaIndex (1,4,7),true,(4993/25000)⟩⟩, .regular ⟨.polynomial 30,[144, 110, 13, 139, 34, 116, 104],⟨areaIndex (2,4,8),true,(13907/100000)⟩⟩,
   .regular ⟨.polynomial 31,[140, 3, 111],⟨areaIndex (0,4,5),true,(28919/100000)⟩⟩, .regular ⟨.polynomial 32,[1, 3, 112],⟨areaIndex (2,4,5),true,(22369/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(22369/62500)⟩, ⟨areaIndex (0,4,5),true,(28919/100000)⟩, ⟨areaIndex (2,4,8),true,(13907/100000)⟩,
   ⟨areaIndex (1,4,7),true,(4993/25000)⟩, ⟨areaIndex (2,5,8),true,(62917/500000)⟩, ⟨areaIndex (0,5,8),true,(10319/100000)⟩,
   ⟨areaIndex (2,5,7),true,(19119/125000)⟩, ⟨areaIndex (4,5,7),true,(17827/62500)⟩, ⟨areaIndex (3,5,7),true,(308667/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(178797/500000)⟩, ⟨areaIndex (2,3,4),true,(154019/500000)⟩, ⟨areaIndex (1,4,5),true,(329827/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[12],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (0,2,5),true,(28919/100000)⟩⟩,
   .regular ⟨.polynomial 18,[18],⟨areaIndex (3,4,5),false,(298291/1000000)⟩⟩, .regular ⟨.polynomial 33,[13],⟨areaIndex (2,4,5),false,(345981/500000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (2,3,4),false,(40131/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[111, 120, 144, 150, 158, 17, 141],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[111, 119, 11, 148, 151, 27, 14],⟨areaIndex (3,7,8),true,(124297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[111, 135, 141, 1, 91, 9, 126],⟨areaIndex (4,7,8),true,(99257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[110, 121, 27, 92, 2, 134, 14],⟨areaIndex (2,7,8),true,(102471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[110, 121, 140, 12, 29, 151, 22],⟨areaIndex (0,7,8),true,(149261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 31, 136, 138, 163, 162, 161],⟨areaIndex (0,1,7),true,(5507/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 32, 137, 139, 10, 146, 22],⟨areaIndex (1,5,7),true,(353467/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(353467/1000000)⟩, ⟨areaIndex (0,1,7),true,(5507/50000)⟩, ⟨areaIndex (0,7,8),true,(149261/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(102471/1000000)⟩, ⟨areaIndex (4,7,8),true,(99257/1000000)⟩, ⟨areaIndex (3,7,8),true,(124297/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (2,3,4),false,(40131/62500)⟩, ⟨areaIndex (2,4,5),false,(345981/500000)⟩,
   ⟨areaIndex (3,4,5),false,(298291/1000000)⟩, ⟨areaIndex (0,2,5),true,(28919/100000)⟩, ⟨areaIndex (1,2,5),true,(75893/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 33, 138, 140, 28, 12],⟨areaIndex (2,5,7),true,(2398/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 34, 139, 141, 90, 134],⟨areaIndex (3,5,7),false,(315397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 35, 140, 142, 10, 11],⟨areaIndex (4,5,7),false,(534721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 128, 19, 17, 112, 111],⟨areaIndex (2,8,9),false,(674921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[113, 128, 138, 142, 14, 17, 30],⟨areaIndex (0,5,7),true,(6399/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 126, 139, 8, 27, 136, 135],⟨areaIndex (3,4,7),true,(12263/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 129, 11, 134, 170, 168, 7],⟨areaIndex (0,1,8),true,(107063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 130, 12, 135, 154, 7],⟨areaIndex (1,5,8),true,(143787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 131, 13, 136, 36, 7],⟨areaIndex (2,5,8),true,(63041/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 132, 13, 134, 22, 4],⟨areaIndex (0,5,8),true,(105943/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 133],⟨areaIndex (2,3,5),true,(702321/1000000)⟩⟩, .regular ⟨.polynomial 20,[165, 1, 136],⟨areaIndex (0,4,5),true,(291943/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(291943/1000000)⟩, ⟨areaIndex (2,3,5),true,(702321/1000000)⟩, ⟨areaIndex (0,5,8),true,(105943/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(63041/500000)⟩, ⟨areaIndex (1,5,8),true,(143787/1000000)⟩, ⟨areaIndex (0,1,8),true,(107063/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(12263/100000)⟩, ⟨areaIndex (0,5,7),true,(6399/20000)⟩, ⟨areaIndex (2,8,9),false,(674921/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(534721/1000000)⟩, ⟨areaIndex (3,5,7),false,(315397/500000)⟩, ⟨areaIndex (2,5,7),true,(2398/15625)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[7, 163, 134],⟨areaIndex (0,5,9),true,(10119/20000)⟩⟩, .regular ⟨.polynomial 22,[15, 164, 134],⟨areaIndex (0,8,9),true,(335261/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 160, 154],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 24,[111, 7, 140],⟨areaIndex (1,4,5),true,(82603/250000)⟩⟩,
   .regular ⟨.polynomial 25,[156, 154, 10],⟨areaIndex (2,3,4),true,(30863/100000)⟩⟩, .regular ⟨.polynomial 26,[31, 8, 142],⟨areaIndex (2,4,5),true,(44769/125000)⟩⟩,
   .regular ⟨.polynomial 27,[146, 23, 141],⟨areaIndex (3,5,7),true,(310297/1000000)⟩⟩, .regular ⟨.polynomial 28,[144, 23, 142],⟨areaIndex (4,5,7),true,(285257/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 158, 160, 2, 27],⟨areaIndex (2,5,7),true,(38399/250000)⟩⟩, .regular ⟨.polynomial 29,[9, 144, 16, 146, 18],⟨areaIndex (0,5,8),true,(106421/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 145, 1, 150, 20],⟨areaIndex (2,5,8),true,(12619/100000)⟩⟩, .regular ⟨.polynomial 10,[8, 3, 170, 161, 34, 17, 112],⟨areaIndex (1,4,7),true,(200373/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(200373/1000000)⟩, ⟨areaIndex (2,5,8),true,(12619/100000)⟩, ⟨areaIndex (0,5,8),true,(106421/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(38399/250000)⟩, ⟨areaIndex (4,5,7),true,(285257/1000000)⟩, ⟨areaIndex (3,5,7),true,(310297/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(44769/125000)⟩, ⟨areaIndex (2,3,4),true,(30863/100000)⟩, ⟨areaIndex (1,4,5),true,(82603/250000)⟩,
   ⟨areaIndex (1,2,3),true,(303879/1000000)⟩, ⟨areaIndex (0,8,9),true,(335261/1000000)⟩, ⟨areaIndex (0,5,9),true,(10119/20000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[183, 149, 13, 178, 34, 155, 143],⟨areaIndex (2,4,8),true,(70039/500000)⟩⟩, .regular ⟨.polynomial 31,[179, 3, 150],⟨areaIndex (0,4,5),true,(292421/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 3, 151],⟨areaIndex (2,4,5),true,(89817/250000)⟩⟩, .regular ⟨.polynomial 16,[12],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (0,2,5),true,(292421/1000000)⟩⟩, .regular ⟨.polynomial 18,[18],⟨areaIndex (3,4,5),false,(297679/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13],⟨areaIndex (2,4,5),false,(69137/100000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (2,3,4),false,(160183/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[150, 159, 183, 189, 197, 17, 180],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[150, 158, 11, 187, 190, 27, 14],⟨areaIndex (3,7,8),true,(24943/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[150, 174, 180, 1, 130, 9, 165],⟨areaIndex (4,7,8),true,(1553/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[149, 160, 27, 131, 2, 173, 14],⟨areaIndex (2,7,8),true,(102547/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(102547/1000000)⟩, ⟨areaIndex (4,7,8),true,(1553/15625)⟩, ⟨areaIndex (3,7,8),true,(24943/200000)⟩,
   ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (2,3,4),false,(160183/250000)⟩, ⟨areaIndex (2,4,5),false,(69137/100000)⟩,
   ⟨areaIndex (3,4,5),false,(297679/1000000)⟩, ⟨areaIndex (0,2,5),true,(292421/1000000)⟩, ⟨areaIndex (1,2,5),true,(303879/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(89817/250000)⟩, ⟨areaIndex (0,4,5),true,(292421/1000000)⟩, ⟨areaIndex (2,4,8),true,(70039/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[149, 160, 179, 12, 29, 190, 22],⟨areaIndex (0,7,8),true,(150503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 31, 175, 177, 202, 201, 200],⟨areaIndex (0,1,7),true,(3443/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 32, 176, 178, 10, 185, 22],⟨areaIndex (1,5,7),true,(88469/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 33, 177, 179, 28, 12],⟨areaIndex (2,5,7),true,(30817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 34, 178, 180, 129, 173],⟨areaIndex (3,5,7),false,(315103/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 35, 179, 181, 10, 11],⟨areaIndex (4,5,7),false,(266939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 167, 19, 17, 151, 150],⟨areaIndex (2,8,9),false,(337347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[152, 167, 177, 181, 14, 17, 30],⟨areaIndex (0,5,7),true,(64863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 165, 178, 8, 27, 175, 174],⟨areaIndex (3,4,7),true,(61361/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 168, 11, 173, 209, 207, 7],⟨areaIndex (0,1,8),true,(53541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 169, 12, 174, 193, 7],⟨areaIndex (1,5,8),true,(71991/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 170, 13, 175, 36, 7],⟨areaIndex (2,5,8),true,(6319/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(6319/50000)⟩, ⟨areaIndex (1,5,8),true,(71991/500000)⟩, ⟨areaIndex (0,1,8),true,(53541/500000)⟩,
   ⟨areaIndex (3,4,7),true,(61361/500000)⟩, ⟨areaIndex (0,5,7),true,(64863/200000)⟩, ⟨areaIndex (2,8,9),false,(337347/500000)⟩,
   ⟨areaIndex (4,5,7),false,(266939/500000)⟩, ⟨areaIndex (3,5,7),false,(315103/500000)⟩, ⟨areaIndex (2,5,7),true,(30817/200000)⟩,
   ⟨areaIndex (1,5,7),true,(88469/250000)⟩, ⟨areaIndex (0,1,7),true,(3443/31250)⟩, ⟨areaIndex (0,7,8),true,(150503/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 171, 13, 173, 22, 4],⟨areaIndex (0,5,8),true,(107433/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 172],⟨areaIndex (2,3,5),true,(702397/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[204, 1, 175],⟨areaIndex (0,4,5),true,(293433/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 202, 173],⟨areaIndex (0,5,9),true,(102063/200000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 203, 173],⟨areaIndex (0,8,9),true,(336503/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 199, 193],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩,
   .regular ⟨.polynomial 24,[150, 7, 179],⟨areaIndex (1,4,5),true,(330607/1000000)⟩⟩, .regular ⟨.polynomial 25,[195, 193, 10],⟨areaIndex (2,3,4),true,(154361/500000)⟩⟩,
   .regular ⟨.polynomial 26,[31, 8, 181],⟨areaIndex (2,4,5),true,(179729/500000)⟩⟩, .regular ⟨.polynomial 27,[185, 23, 180],⟨areaIndex (3,5,7),true,(62143/200000)⟩⟩,
   .regular ⟨.polynomial 28,[183, 23, 181],⟨areaIndex (4,5,7),true,(17837/62500)⟩⟩, .regular ⟨.polynomial 2,[9, 197, 199, 2, 27],⟨areaIndex (2,5,7),true,(38531/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(38531/250000)⟩, ⟨areaIndex (4,5,7),true,(17837/62500)⟩, ⟨areaIndex (3,5,7),true,(62143/200000)⟩,
   ⟨areaIndex (2,4,5),true,(179729/500000)⟩, ⟨areaIndex (2,3,4),true,(154361/500000)⟩, ⟨areaIndex (1,4,5),true,(330607/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,8,9),true,(336503/1000000)⟩, ⟨areaIndex (0,5,9),true,(102063/200000)⟩,
   ⟨areaIndex (0,4,5),true,(293433/1000000)⟩, ⟨areaIndex (2,3,5),true,(702397/1000000)⟩, ⟨areaIndex (0,5,8),true,(107433/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 29,[9, 183, 16, 185, 18],⟨areaIndex (0,5,8),true,(107609/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 184, 1, 189, 20],⟨areaIndex (2,5,8),true,(126397/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 3, 209, 200, 34, 17, 151],⟨areaIndex (1,4,7),true,(100251/500000)⟩⟩, .regular ⟨.polynomial 30,[222, 188, 13, 217, 34, 194, 182],⟨areaIndex (2,4,8),true,(140427/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[218, 3, 189],⟨areaIndex (0,4,5),true,(293609/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 3, 190],⟨areaIndex (2,4,5),true,(22489/62500)⟩⟩,
   .regular ⟨.polynomial 16,[12],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (0,2,5),true,(293609/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[18],⟨areaIndex (3,4,5),false,(297603/1000000)⟩⟩, .regular ⟨.polynomial 33,[13],⟨areaIndex (2,4,5),false,(345639/500000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (2,3,4),false,(40011/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[189, 198, 222, 228, 236, 17, 219],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (2,3,4),false,(40011/62500)⟩, ⟨areaIndex (2,4,5),false,(345639/500000)⟩,
   ⟨areaIndex (3,4,5),false,(297603/1000000)⟩, ⟨areaIndex (0,2,5),true,(293609/1000000)⟩, ⟨areaIndex (1,2,5),true,(60783/200000)⟩,
   ⟨areaIndex (2,4,5),true,(22489/62500)⟩, ⟨areaIndex (0,4,5),true,(293609/1000000)⟩, ⟨areaIndex (2,4,8),true,(140427/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(100251/500000)⟩, ⟨areaIndex (2,5,8),true,(126397/1000000)⟩, ⟨areaIndex (0,5,8),true,(107609/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[189, 197, 11, 226, 229, 27, 14],⟨areaIndex (3,7,8),true,(124829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[189, 213, 219, 1, 169, 9, 204],⟨areaIndex (4,7,8),true,(99439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[188, 199, 27, 170, 2, 212, 14],⟨areaIndex (2,7,8),true,(51303/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[188, 199, 218, 12, 29, 229, 22],⟨areaIndex (0,7,8),true,(37707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 31, 214, 216, 241, 240, 239],⟨areaIndex (0,1,7),true,(110191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 32, 215, 217, 10, 224, 22],⟨areaIndex (1,5,7),true,(353973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 33, 216, 218, 28, 12],⟨areaIndex (2,5,7),true,(154311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 34, 217, 219, 168, 212],⟨areaIndex (3,5,7),false,(314983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 35, 218, 220, 10, 11],⟨areaIndex (4,5,7),false,(106733/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 206, 19, 17, 190, 189],⟨areaIndex (2,8,9),false,(337307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[191, 206, 216, 220, 14, 17, 30],⟨areaIndex (0,5,7),true,(162989/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 204, 217, 8, 27, 214, 213],⟨areaIndex (3,4,7),true,(61369/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(61369/500000)⟩, ⟨areaIndex (0,5,7),true,(162989/500000)⟩, ⟨areaIndex (2,8,9),false,(337307/500000)⟩,
   ⟨areaIndex (4,5,7),false,(106733/200000)⟩, ⟨areaIndex (3,5,7),false,(314983/500000)⟩, ⟨areaIndex (2,5,7),true,(154311/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(353973/1000000)⟩, ⟨areaIndex (0,1,7),true,(110191/1000000)⟩, ⟨areaIndex (0,7,8),true,(37707/250000)⟩,
   ⟨areaIndex (2,7,8),true,(51303/500000)⟩, ⟨areaIndex (4,7,8),true,(99439/1000000)⟩, ⟨areaIndex (3,7,8),true,(124829/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 207, 11, 212, 248, 246, 7],⟨areaIndex (0,1,8),true,(107089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 208, 12, 213, 232, 7],⟨areaIndex (1,5,8),true,(144051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 209, 13, 214, 36, 7],⟨areaIndex (2,5,8),true,(126473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 210, 13, 212, 22, 4],⟨areaIndex (0,5,8),true,(107973/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 211],⟨areaIndex (2,3,5),true,(87807/125000)⟩⟩, .regular ⟨.polynomial 20,[243, 1, 214],⟨areaIndex (0,4,5),true,(293973/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 241, 212],⟨areaIndex (0,5,9),true,(255989/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 242, 212],⟨areaIndex (0,8,9),true,(84207/250000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 238, 232],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 24,[189, 7, 218],⟨areaIndex (1,4,5),true,(82669/250000)⟩⟩,
   .regular ⟨.polynomial 25,[234, 232, 10],⟨areaIndex (2,3,4),true,(154369/500000)⟩⟩, .regular ⟨.polynomial 26,[31, 8, 220],⟨areaIndex (2,4,5),true,(3599/10000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(3599/10000)⟩, ⟨areaIndex (2,3,4),true,(154369/500000)⟩, ⟨areaIndex (1,4,5),true,(82669/250000)⟩,
   ⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,8,9),true,(84207/250000)⟩, ⟨areaIndex (0,5,9),true,(255989/500000)⟩,
   ⟨areaIndex (0,4,5),true,(293973/1000000)⟩, ⟨areaIndex (2,3,5),true,(87807/125000)⟩, ⟨areaIndex (0,5,8),true,(107973/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(126473/1000000)⟩, ⟨areaIndex (1,5,8),true,(144051/1000000)⟩, ⟨areaIndex (0,1,8),true,(107089/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 27,[224, 23, 219],⟨areaIndex (3,5,7),true,(310829/1000000)⟩⟩, .regular ⟨.polynomial 28,[222, 23, 220],⟨areaIndex (4,5,7),true,(285439/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 236, 238, 2, 27],⟨areaIndex (2,5,7),true,(154331/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 222, 16, 224, 18],⟨areaIndex (0,5,8),true,(27009/250000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 223, 1, 228, 20],⟨areaIndex (2,5,8),true,(31621/250000)⟩⟩, .regular ⟨.polynomial 10,[8, 3, 248, 239, 34, 17, 190],⟨areaIndex (1,4,7),true,(200529/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[261, 227, 13, 256, 34, 233, 221],⟨areaIndex (2,4,8),true,(140559/1000000)⟩⟩, .regular ⟨.polynomial 31,[257, 3, 228],⟨areaIndex (0,4,5),true,(73509/250000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 3, 229],⟨areaIndex (2,4,5),true,(360043/1000000)⟩⟩, .regular ⟨.polynomial 16,[12],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (0,2,5),true,(73509/250000)⟩⟩, .regular ⟨.polynomial 18,[18],⟨areaIndex (3,4,5),false,(37193/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(37193/125000)⟩, ⟨areaIndex (0,2,5),true,(73509/250000)⟩, ⟨areaIndex (1,2,5),true,(303919/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(360043/1000000)⟩, ⟨areaIndex (0,4,5),true,(73509/250000)⟩, ⟨areaIndex (2,4,8),true,(140559/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(200529/1000000)⟩, ⟨areaIndex (2,5,8),true,(31621/250000)⟩, ⟨areaIndex (0,5,8),true,(27009/250000)⟩,
   ⟨areaIndex (2,5,7),true,(154331/1000000)⟩, ⟨areaIndex (4,5,7),true,(285439/1000000)⟩, ⟨areaIndex (3,5,7),true,(310829/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[13],⟨areaIndex (2,4,5),false,(345631/500000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (2,3,4),false,(639957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[228, 237, 261, 267, 275, 17, 258],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[228, 236, 11, 265, 268, 27, 14],⟨areaIndex (3,7,8),true,(124863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[228, 252, 258, 1, 208, 9, 243],⟨areaIndex (4,7,8),true,(1554/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[227, 238, 27, 209, 2, 251, 14],⟨areaIndex (2,7,8),true,(10263/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[227, 238, 257, 12, 29, 268, 22],⟨areaIndex (0,7,8),true,(2358/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 31, 253, 255, 280, 279, 278],⟨areaIndex (0,1,7),true,(110197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 32, 254, 256, 10, 263, 22],⟨areaIndex (1,5,7),true,(354003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 33, 255, 257, 28, 12],⟨areaIndex (2,5,7),true,(38601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 34, 256, 258, 207, 251],⟨areaIndex (3,5,7),false,(629871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 35, 257, 259, 10, 11],⟨areaIndex (4,5,7),false,(533591/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(533591/1000000)⟩, ⟨areaIndex (3,5,7),false,(629871/1000000)⟩, ⟨areaIndex (2,5,7),true,(38601/250000)⟩,
   ⟨areaIndex (1,5,7),true,(354003/1000000)⟩, ⟨areaIndex (0,1,7),true,(110197/1000000)⟩, ⟨areaIndex (0,7,8),true,(2358/15625)⟩,
   ⟨areaIndex (2,7,8),true,(10263/100000)⟩, ⟨areaIndex (4,7,8),true,(1554/15625)⟩, ⟨areaIndex (3,7,8),true,(124863/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (2,3,4),false,(639957/1000000)⟩, ⟨areaIndex (2,4,5),false,(345631/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 245, 19, 17, 229, 228],⟨areaIndex (2,8,9),false,(337293/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[230, 245, 255, 259, 14, 17, 30],⟨areaIndex (0,5,7),true,(326589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 243, 256, 8, 27, 253, 252],⟨areaIndex (3,4,7),true,(61371/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 246, 11, 251, 287, 285, 7],⟨areaIndex (0,1,8),true,(26773/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 247, 12, 252, 271, 7],⟨areaIndex (1,5,8),true,(144077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 248, 13, 253, 36, 7],⟨areaIndex (2,5,8),true,(63257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 249, 13, 251, 22, 4],⟨areaIndex (0,5,8),true,(108169/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 250],⟨areaIndex (2,3,5),true,(8781/12500)⟩⟩,
   .regular ⟨.polynomial 20,[282, 1, 253],⟨areaIndex (0,4,5),true,(294169/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 280, 251],⟨areaIndex (0,5,9),true,(512589/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 281, 251],⟨areaIndex (0,8,9),true,(21057/62500)⟩⟩, .regular ⟨.polynomial 23,[20, 277, 271],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(3799/12500)⟩, ⟨areaIndex (0,8,9),true,(21057/62500)⟩, ⟨areaIndex (0,5,9),true,(512589/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(294169/1000000)⟩, ⟨areaIndex (2,3,5),true,(8781/12500)⟩, ⟨areaIndex (0,5,8),true,(108169/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(63257/500000)⟩, ⟨areaIndex (1,5,8),true,(144077/1000000)⟩, ⟨areaIndex (0,1,8),true,(26773/250000)⟩,
   ⟨areaIndex (3,4,7),true,(61371/500000)⟩, ⟨areaIndex (0,5,7),true,(326589/1000000)⟩, ⟨areaIndex (2,8,9),false,(337293/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 24,[228, 7, 257],⟨areaIndex (1,4,5),true,(165351/500000)⟩⟩, .regular ⟨.polynomial 25,[273, 271, 10],⟨areaIndex (2,3,4),true,(154371/500000)⟩⟩,
   .regular ⟨.polynomial 26,[31, 8, 259],⟨areaIndex (2,4,5),true,(360073/1000000)⟩⟩, .regular ⟨.polynomial 27,[263, 23, 258],⟨areaIndex (3,5,7),true,(310863/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[261, 23, 259],⟨areaIndex (4,5,7),true,(17841/62500)⟩⟩, .regular ⟨.polynomial 2,[9, 275, 277, 2, 27],⟨areaIndex (2,5,7),true,(38603/250000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 261, 16, 263, 18],⟨areaIndex (0,5,8),true,(3381/31250)⟩⟩, .regular ⟨.polynomial 4,[11, 262, 1, 267, 20],⟨areaIndex (2,5,8),true,(126519/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 3, 287, 278, 34, 17, 229],⟨areaIndex (1,4,7),true,(200537/1000000)⟩⟩, .regular ⟨.polynomial 30,[300, 266, 13, 295, 34, 272, 260],⟨areaIndex (2,4,8),true,(140607/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[296, 3, 267],⟨areaIndex (0,4,5),true,(18387/62500)⟩⟩, .regular ⟨.polynomial 32,[1, 3, 268],⟨areaIndex (2,4,5),true,(180063/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(180063/500000)⟩, ⟨areaIndex (0,4,5),true,(18387/62500)⟩, ⟨areaIndex (2,4,8),true,(140607/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(200537/1000000)⟩, ⟨areaIndex (2,5,8),true,(126519/1000000)⟩, ⟨areaIndex (0,5,8),true,(3381/31250)⟩,
   ⟨areaIndex (2,5,7),true,(38603/250000)⟩, ⟨areaIndex (4,5,7),true,(17841/62500)⟩, ⟨areaIndex (3,5,7),true,(310863/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(360073/1000000)⟩, ⟨areaIndex (2,3,4),true,(154371/500000)⟩, ⟨areaIndex (1,4,5),true,(165351/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 16,[12],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (0,2,5),true,(18387/62500)⟩⟩,
   .regular ⟨.polynomial 18,[18],⟨areaIndex (3,4,5),false,(3719/12500)⟩⟩, .regular ⟨.polynomial 33,[13],⟨areaIndex (2,4,5),false,(345629/500000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (2,3,4),false,(319937/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[266, 274, 10, 303, 306, 26, 13],⟨areaIndex (3,7,8),true,(62437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[266, 290, 296, 39, 246, 8, 281],⟨areaIndex (4,7,8),true,(99463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[265, 276, 26, 247, 40, 289, 13],⟨areaIndex (2,7,8),true,(102639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[265, 276, 295, 11, 28, 306, 21],⟨areaIndex (0,7,8),true,(75467/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 30, 291, 293, 318, 317, 316],⟨areaIndex (0,1,7),true,(110199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 31, 292, 294, 9, 301, 21],⟨areaIndex (1,5,7),true,(177007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 32, 293, 295, 27, 11],⟨areaIndex (2,5,7),true,(3861/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(3861/25000)⟩, ⟨areaIndex (1,5,7),true,(177007/500000)⟩, ⟨areaIndex (0,1,7),true,(110199/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(75467/500000)⟩, ⟨areaIndex (2,7,8),true,(102639/1000000)⟩, ⟨areaIndex (4,7,8),true,(99463/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(62437/500000)⟩, ⟨areaIndex (2,3,4),false,(319937/500000)⟩, ⟨areaIndex (2,4,5),false,(345629/500000)⟩,
   ⟨areaIndex (3,4,5),false,(3719/12500)⟩, ⟨areaIndex (0,2,5),true,(18387/62500)⟩, ⟨areaIndex (1,2,5),true,(3799/12500)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 33, 294, 296, 245, 289],⟨areaIndex (3,5,7),false,(125967/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 34, 295, 297, 9, 10],⟨areaIndex (4,5,7),false,(133391/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[10, 283, 18, 16, 267, 266],⟨areaIndex (2,8,9),false,(26983/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[268, 283, 293, 297, 13, 16, 29],⟨areaIndex (0,5,7),true,(326813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 281, 294, 8, 26, 291, 290],⟨areaIndex (3,4,7),true,(122743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 284, 11, 289, 325, 323, 7],⟨areaIndex (0,1,8),true,(53547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 285, 12, 290, 309, 7],⟨areaIndex (1,5,8),true,(144087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 286, 13, 291, 35, 7],⟨areaIndex (2,5,8),true,(12653/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 287, 13, 289, 21, 4],⟨areaIndex (0,5,8),true,(1353/12500)⟩⟩, .regular ⟨.polynomial 19,[13, 288],⟨areaIndex (2,3,5),true,(702489/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[320, 1, 291],⟨areaIndex (0,4,5),true,(1839/6250)⟩⟩, .regular ⟨.polynomial 21,[7, 318, 289],⟨areaIndex (0,5,9),true,(512813/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(512813/1000000)⟩, ⟨areaIndex (0,4,5),true,(1839/6250)⟩, ⟨areaIndex (2,3,5),true,(702489/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(1353/12500)⟩, ⟨areaIndex (2,5,8),true,(12653/100000)⟩, ⟨areaIndex (1,5,8),true,(144087/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(53547/500000)⟩, ⟨areaIndex (3,4,7),true,(122743/1000000)⟩, ⟨areaIndex (0,5,7),true,(326813/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(26983/40000)⟩, ⟨areaIndex (4,5,7),false,(133391/250000)⟩, ⟨areaIndex (3,5,7),false,(125967/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 22,[15, 319, 289],⟨areaIndex (0,8,9),true,(168467/500000)⟩⟩, .regular ⟨.polynomial 24,[265, 6, 294],⟨areaIndex (1,4,5),true,(41339/125000)⟩⟩,
   .regular ⟨.polynomial 25,[310, 308, 9],⟨areaIndex (2,3,4),true,(308743/1000000)⟩⟩, .regular ⟨.polynomial 26,[29, 7, 296],⟨areaIndex (2,4,5),true,(360137/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[300, 22, 295],⟨areaIndex (3,5,7),true,(155437/500000)⟩⟩, .regular ⟨.polynomial 28,[298, 22, 296],⟨areaIndex (4,5,7),true,(285463/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 312, 314, 2, 25],⟨areaIndex (2,5,7),true,(154443/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 298, 15, 300, 17],⟨areaIndex (0,5,8),true,(108249/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 299, 1, 304, 19],⟨areaIndex (2,5,8),true,(31633/250000)⟩⟩, .regular ⟨.polynomial 10,[45, 3, 324, 315, 32, 16, 266],⟨areaIndex (1,4,7),true,(10027/50000)⟩⟩,
   .regular ⟨.polynomial 30,[337, 303, 12, 332, 32, 309, 297],⟨areaIndex (2,4,8),true,(8789/62500)⟩⟩, .regular ⟨.polynomial 31,[333, 3, 304],⟨areaIndex (0,4,5),true,(294249/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(294249/1000000)⟩, ⟨areaIndex (2,4,8),true,(8789/62500)⟩, ⟨areaIndex (1,4,7),true,(10027/50000)⟩,
   ⟨areaIndex (2,5,8),true,(31633/250000)⟩, ⟨areaIndex (0,5,8),true,(108249/1000000)⟩, ⟨areaIndex (2,5,7),true,(154443/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(285463/1000000)⟩, ⟨areaIndex (3,5,7),true,(155437/500000)⟩, ⟨areaIndex (2,4,5),true,(360137/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(308743/1000000)⟩, ⟨areaIndex (1,4,5),true,(41339/125000)⟩, ⟨areaIndex (0,8,9),true,(168467/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[1, 3, 305],⟨areaIndex (2,4,5),true,(90039/250000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (0,2,5),true,(294249/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[16],⟨areaIndex (3,4,5),false,(297511/1000000)⟩⟩, .regular ⟨.polynomial 33,[12],⟨areaIndex (2,4,5),false,(691257/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(159961/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[302, 310, 9, 339, 342, 24, 12],⟨areaIndex (3,7,8),true,(62439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[302, 326, 332, 75, 282, 7, 317],⟨areaIndex (4,7,8),true,(19893/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[301, 312, 24, 283, 76, 325, 12],⟨areaIndex (2,7,8),true,(51321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[301, 312, 331, 10, 26, 342, 19],⟨areaIndex (0,7,8),true,(7547/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 28, 327, 329, 44, 336, 19],⟨areaIndex (1,5,7),true,(177009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 29, 328, 330, 24, 9],⟨areaIndex (2,5,7),true,(154453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 30, 329, 331, 280, 324],⟨areaIndex (3,5,7),false,(314911/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(314911/500000)⟩, ⟨areaIndex (2,5,7),true,(154453/1000000)⟩, ⟨areaIndex (1,5,7),true,(177009/500000)⟩,
   ⟨areaIndex (0,7,8),true,(7547/50000)⟩, ⟨areaIndex (2,7,8),true,(51321/500000)⟩, ⟨areaIndex (4,7,8),true,(19893/200000)⟩,
   ⟨areaIndex (3,7,8),true,(62439/500000)⟩, ⟨areaIndex (2,3,4),false,(159961/250000)⟩, ⟨areaIndex (2,4,5),false,(691257/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(297511/1000000)⟩, ⟨areaIndex (0,2,5),true,(294249/1000000)⟩, ⟨areaIndex (2,4,5),true,(90039/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 31, 330, 332, 8, 9],⟨areaIndex (4,5,7),false,(106711/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[302, 317, 327, 331, 11, 13, 25],⟨areaIndex (0,5,7),true,(65379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 317, 8, 322, 341, 4],⟨areaIndex (1,5,8),true,(144091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 318, 9, 323, 29, 4],⟨areaIndex (2,5,8),true,(15817/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 319, 9, 321, 16, 2],⟨areaIndex (0,5,8),true,(54133/500000)⟩⟩, .regular ⟨.polynomial 19,[9, 320],⟨areaIndex (2,3,5),true,(175623/250000)⟩⟩,
   .regular ⟨.polynomial 20,[352, 1, 323],⟨areaIndex (0,4,5),true,(147133/500000)⟩⟩, .regular ⟨.polynomial 21,[5, 350, 321],⟨areaIndex (0,5,9),true,(102579/200000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 351, 321],⟨areaIndex (0,8,9),true,(16847/50000)⟩⟩, .regular ⟨.polynomial 26,[22, 5, 326],⟨areaIndex (2,4,5),true,(2251/6250)⟩⟩,
   .regular ⟨.polynomial 27,[330, 16, 325],⟨areaIndex (3,5,7),true,(155439/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 341, 343, 1, 18],⟨areaIndex (2,5,7),true,(77227/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(77227/500000)⟩, ⟨areaIndex (3,5,7),true,(155439/500000)⟩, ⟨areaIndex (2,4,5),true,(2251/6250)⟩,
   ⟨areaIndex (0,8,9),true,(16847/50000)⟩, ⟨areaIndex (0,5,9),true,(102579/200000)⟩, ⟨areaIndex (0,4,5),true,(147133/500000)⟩,
   ⟨areaIndex (2,3,5),true,(175623/250000)⟩, ⟨areaIndex (0,5,8),true,(54133/500000)⟩, ⟨areaIndex (2,5,8),true,(15817/125000)⟩,
   ⟨areaIndex (1,5,8),true,(144091/1000000)⟩, ⟨areaIndex (0,5,7),true,(65379/200000)⟩, ⟨areaIndex (4,5,7),false,(106711/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 29,[5, 327, 10, 329, 11],⟨areaIndex (0,5,8),true,(108269/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 328, 1, 333, 13],⟨areaIndex (2,5,8),true,(126537/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[365, 331, 8, 360, 24, 337, 325],⟨areaIndex (2,4,8),true,(14063/100000)⟩⟩, .regular ⟨.polynomial 31,[361, 2, 332],⟨areaIndex (0,4,5),true,(294269/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 2, 333],⟨areaIndex (2,4,5),true,(360167/1000000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (0,2,5),true,(294269/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12],⟨areaIndex (3,4,5),false,(74377/250000)⟩⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,3,4),false,(639833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[329, 337, 7, 366, 369, 51, 9],⟨areaIndex (3,7,8),true,(1561/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[329, 353, 359, 102, 309, 6, 344],⟨areaIndex (4,7,8),true,(49733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[328, 339, 19, 310, 103, 352, 10],⟨areaIndex (2,7,8),true,(102643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[328, 339, 358, 37, 53, 369, 14],⟨areaIndex (0,7,8),true,(150941/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(150941/1000000)⟩, ⟨areaIndex (2,7,8),true,(102643/1000000)⟩, ⟨areaIndex (4,7,8),true,(49733/500000)⟩,
   ⟨areaIndex (3,7,8),true,(1561/12500)⟩, ⟨areaIndex (2,3,4),false,(639833/1000000)⟩, ⟨areaIndex (3,4,5),false,(74377/250000)⟩,
   ⟨areaIndex (0,2,5),true,(294269/1000000)⟩, ⟨areaIndex (2,4,5),true,(360167/1000000)⟩, ⟨areaIndex (0,4,5),true,(294269/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(14063/100000)⟩, ⟨areaIndex (2,5,8),true,(126537/1000000)⟩, ⟨areaIndex (0,5,8),true,(108269/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 55, 354, 356, 18, 7],⟨areaIndex (2,5,7),true,(154457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 56, 355, 357, 306, 350],⟨areaIndex (3,5,7),false,(629817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 57, 356, 358, 34, 7],⟨areaIndex (4,5,7),false,(533551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[328, 343, 353, 357, 9, 11, 19],⟨areaIndex (0,5,7),true,(81731/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 343, 7, 348, 22, 3],⟨areaIndex (2,5,8),true,(63269/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 344, 7, 346, 13, 1],⟨areaIndex (0,5,8),true,(27069/250000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 345],⟨areaIndex (2,3,5),true,(702493/1000000)⟩⟩, .regular ⟨.polynomial 20,[377, 1, 348],⟨areaIndex (0,4,5),true,(73569/250000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 375, 346],⟨areaIndex (0,5,9),true,(128231/250000)⟩⟩, .regular ⟨.polynomial 22,[9, 376, 346],⟨areaIndex (0,8,9),true,(336941/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 5, 351],⟨areaIndex (2,4,5),true,(45021/125000)⟩⟩, .regular ⟨.polynomial 27,[355, 14, 350],⟨areaIndex (3,5,7),true,(1943/6250)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(1943/6250)⟩, ⟨areaIndex (2,4,5),true,(45021/125000)⟩, ⟨areaIndex (0,8,9),true,(336941/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(128231/250000)⟩, ⟨areaIndex (0,4,5),true,(73569/250000)⟩, ⟨areaIndex (2,3,5),true,(702493/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(27069/250000)⟩, ⟨areaIndex (2,5,8),true,(63269/500000)⟩, ⟨areaIndex (0,5,7),true,(81731/250000)⟩,
   ⟨areaIndex (4,5,7),false,(533551/1000000)⟩, ⟨areaIndex (3,5,7),false,(629817/1000000)⟩, ⟨areaIndex (2,5,7),true,(154457/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 2,[5, 366, 368, 1, 16],⟨areaIndex (2,5,7),true,(77229/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 352, 9, 354, 10],⟨areaIndex (0,5,8),true,(108277/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 353, 1, 358, 12],⟨areaIndex (2,5,8),true,(126539/1000000)⟩⟩, .regular ⟨.polynomial 30,[390, 356, 8, 385, 21, 362, 350],⟨areaIndex (2,4,8),true,(140633/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[386, 2, 357],⟨areaIndex (0,4,5),true,(294277/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 2, 358],⟨areaIndex (2,4,5),true,(90043/250000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (0,2,5),true,(294277/1000000)⟩⟩, .regular ⟨.polynomial 18,[12],⟨areaIndex (3,4,5),false,(297507/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2],⟨areaIndex (2,3,4),false,(159957/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[0, 76, 375, 377, 53, 1],⟨areaIndex (4,5,7),false,(10671/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[347, 362, 372, 376, 3, 5, 13],⟨areaIndex (0,5,7),true,(40867/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[1, 362, 25, 364, 6, 0],⟨areaIndex (0,5,8),true,(2707/25000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2707/25000)⟩, ⟨areaIndex (0,5,7),true,(40867/125000)⟩, ⟨areaIndex (4,5,7),false,(10671/20000)⟩,
   ⟨areaIndex (2,3,4),false,(159957/250000)⟩, ⟨areaIndex (3,4,5),false,(297507/1000000)⟩, ⟨areaIndex (0,2,5),true,(294277/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(90043/250000)⟩, ⟨areaIndex (0,4,5),true,(294277/1000000)⟩, ⟨areaIndex (2,4,8),true,(140633/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(126539/1000000)⟩, ⟨areaIndex (0,5,8),true,(108277/1000000)⟩, ⟨areaIndex (2,5,7),true,(77229/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(294277/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(2707/25000)⟩,
   ⟨areaIndex (0,5,9),true,(128231/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(336941/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(691257/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(1943/6250)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpStage1
