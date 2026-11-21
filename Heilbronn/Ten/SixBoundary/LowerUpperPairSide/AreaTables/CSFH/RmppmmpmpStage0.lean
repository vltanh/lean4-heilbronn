module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(128251/200000)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((163363/500000),(429087/500000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((459793/1000000),(881851/1000000)), ((151981/1000000),(40543/62500)), ((28849/250000),(651367/1000000)), ((455683/1000000),(896269/1000000)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
  [⟨areaIndex (2,5,9),false,(410748387601/500000000000)⟩, ⟨areaIndex (2,4,9),false,(313543155163/500000000000)⟩, ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(662667257/1000000000)⟩, ⟨areaIndex (1,8,9),false,(400187528541/500000000000)⟩, ⟨areaIndex (1,4,9),false,(867811561247/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(429087/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(377655344919/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(74819663439/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(163363/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(73528245199/200000000000)⟩, ⟨areaIndex (0,2,3),true,(167083947923/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(132188438753/1000000000000)⟩,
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
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (313543155163/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (662667257/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (400187528541/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (867811561247/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (429087/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (377655344919/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (74819663439/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (163363/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (73528245199/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (132188438753/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation11 : Relation := .affine (0,5,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,7,8,9)

def clause12 : Clause := [(relation12.index facts false).getD []]

def terms13 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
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

def terms17 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,4,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,5,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (0,8,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (1,2,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,4,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,3,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,5,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (4,5,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 8 0 2 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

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
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   clause13_holds S hbox hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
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
   clause31_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 32, 27],⟨areaIndex (3,5,7),false,(48313/62500)⟩⟩, .regular ⟨.polynomial 1,[59, 41, 56, 43, 13],⟨areaIndex (1,2,5),true,(27503/250000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 32, 34, 33, 5],⟨areaIndex (2,5,7),true,(573/4000)⟩⟩, .regular ⟨.polynomial 3,[45, 28, 43, 37, 5],⟨areaIndex (1,3,4),true,(101687/500000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 19, 1, 24, 3],⟨areaIndex (2,5,8),true,(12591/125000)⟩⟩, .regular ⟨.polynomial 5,[47, 51, 38, 58, 3, 54, 12],⟨areaIndex (0,2,8),true,(101719/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 4, 36, 46, 38, 44, 9],⟨areaIndex (1,5,7),true,(2793/20000)⟩⟩, .regular ⟨.polynomial 7,[21, 58, 51, 38, 52, 37, 8],⟨areaIndex (0,5,7),true,(28871/200000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 59, 51, 38, 52, 37, 9],⟨areaIndex (0,7,8),true,(27423/250000)⟩⟩, .regular ⟨.polynomial 9,[60, 29, 56, 42, 3, 34, 20],⟨areaIndex (2,4,8),true,(61463/500000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 28, 50, 40, 8, 34, 12],⟨areaIndex (1,4,7),true,(150609/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 55, 25],⟨areaIndex (0,5,9),true,(66071/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(66071/200000)⟩, ⟨areaIndex (1,4,7),true,(150609/1000000)⟩, ⟨areaIndex (2,4,8),true,(61463/500000)⟩,
   ⟨areaIndex (0,7,8),true,(27423/250000)⟩, ⟨areaIndex (0,5,7),true,(28871/200000)⟩, ⟨areaIndex (1,5,7),true,(2793/20000)⟩,
   ⟨areaIndex (0,2,8),true,(101719/1000000)⟩, ⟨areaIndex (2,5,8),true,(12591/125000)⟩, ⟨areaIndex (1,3,4),true,(101687/500000)⟩,
   ⟨areaIndex (2,5,7),true,(573/4000)⟩, ⟨areaIndex (1,2,5),true,(27503/250000)⟩, ⟨areaIndex (3,5,7),false,(48313/62500)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 56, 25],⟨areaIndex (0,8,9),true,(73923/250000)⟩⟩, .regular ⟨.polynomial 13,[41],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 14,[56],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 15,[63],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 16,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 16,[50],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[28, 37, 62, 68, 76, 60, 59],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[28, 36, 65, 66, 73, 8, 12],⟨areaIndex (1,7,8),true,(105837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[29, 37, 66, 67, 72, 54, 53],⟨areaIndex (2,3,8),true,(33689/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[30, 38, 67, 68, 71, 45, 42],⟨areaIndex (3,7,8),true,(115901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[30, 54, 61, 3, 59, 12, 45],⟨areaIndex (4,7,8),true,(9701/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[29, 40, 59, 60, 4, 53, 20],⟨areaIndex (2,7,8),true,(50413/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(50413/500000)⟩, ⟨areaIndex (4,7,8),true,(9701/100000)⟩, ⟨areaIndex (3,7,8),true,(115901/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(33689/100000)⟩, ⟨areaIndex (1,7,8),true,(105837/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (0,8,9),true,(73923/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[28, 37, 59, 4, 20, 47, 46],⟨areaIndex (3,4,7),true,(3307/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[28, 0, 55, 57, 83, 82, 81],⟨areaIndex (0,1,7),true,(109481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[29, 1, 56, 58, 11, 66, 64],⟨areaIndex (1,5,7),true,(3249/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[30, 2, 57, 59, 10, 52],⟨areaIndex (3,5,7),false,(79921/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[31, 3, 58, 60, 14, 10],⟨areaIndex (4,5,7),false,(140393/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[12, 49, 24, 8, 81, 13],⟨areaIndex (0,2,8),true,(140741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 47, 25, 20, 31, 30],⟨areaIndex (2,8,9),false,(344187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[32, 47, 57, 61, 15, 79, 19],⟨areaIndex (0,5,7),true,(35827/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[33, 48, 58, 62, 2, 79, 19],⟨areaIndex (0,7,8),true,(6507/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 46, 59, 9, 67, 56, 55],⟨areaIndex (3,4,7),true,(7383/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 49, 12, 54, 91, 89, 8],⟨areaIndex (0,1,8),true,(106779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 50, 13, 55, 75, 8],⟨areaIndex (1,5,8),true,(135413/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(135413/1000000)⟩, ⟨areaIndex (0,1,8),true,(106779/1000000)⟩, ⟨areaIndex (3,4,7),true,(7383/62500)⟩,
   ⟨areaIndex (0,7,8),true,(6507/50000)⟩, ⟨areaIndex (0,5,7),true,(35827/125000)⟩, ⟨areaIndex (2,8,9),false,(344187/500000)⟩,
   ⟨areaIndex (0,2,8),true,(140741/1000000)⟩, ⟨areaIndex (4,5,7),false,(140393/250000)⟩, ⟨areaIndex (3,5,7),false,(79921/125000)⟩,
   ⟨areaIndex (1,5,7),true,(3249/10000)⟩, ⟨areaIndex (0,1,7),true,(109481/1000000)⟩, ⟨areaIndex (3,4,7),true,(3307/31250)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 51, 14, 56, 69, 33],⟨areaIndex (2,5,8),true,(121783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 52, 14, 54, 85, 5],⟨areaIndex (0,5,8),true,(93669/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 53],⟨areaIndex (2,3,5),true,(175169/250000)⟩⟩, .regular ⟨.polynomial 18,[86, 1, 56],⟨areaIndex (0,4,5),true,(279669/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 84, 54],⟨areaIndex (0,5,9),true,(59077/125000)⟩⟩, .regular ⟨.polynomial 20,[8, 85, 54],⟨areaIndex (0,8,9),true,(15807/50000)⟩⟩,
   .regular ⟨.polynomial 21,[23, 81, 74],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 22,[80, 7, 60],⟨areaIndex (1,4,5),true,(321413/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[76, 74, 10],⟨areaIndex (2,3,4),true,(4752/15625)⟩⟩, .regular ⟨.polynomial 24,[35, 8, 62],⟨areaIndex (2,4,5),true,(337709/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[66, 24, 61],⟨areaIndex (3,5,7),true,(301901/1000000)⟩⟩, .regular ⟨.polynomial 26,[64, 24, 62],⟨areaIndex (4,5,7),true,(28301/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(28301/100000)⟩, ⟨areaIndex (3,5,7),true,(301901/1000000)⟩, ⟨areaIndex (2,4,5),true,(337709/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(4752/15625)⟩, ⟨areaIndex (1,4,5),true,(321413/1000000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩,
   ⟨areaIndex (0,8,9),true,(15807/50000)⟩, ⟨areaIndex (0,5,9),true,(59077/125000)⟩, ⟨areaIndex (0,4,5),true,(279669/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(175169/250000)⟩, ⟨areaIndex (0,5,8),true,(93669/1000000)⟩, ⟨areaIndex (2,5,8),true,(121783/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 2,[9, 78, 80, 2, 51],⟨areaIndex (2,5,7),true,(2277/15625)⟩⟩, .regular ⟨.polynomial 27,[9, 64, 17, 66, 20],⟨areaIndex (0,5,8),true,(4689/50000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 65, 1, 70, 22],⟨areaIndex (2,5,8),true,(61557/500000)⟩⟩, .regular ⟨.polynomial 10,[8, 3, 91, 81, 36, 17, 34],⟨areaIndex (1,4,7),true,(24049/125000)⟩⟩,
   .regular ⟨.polynomial 28,[104, 69, 13, 99, 36, 75, 63],⟨areaIndex (2,4,8),true,(138827/1000000)⟩⟩, .regular ⟨.polynomial 29,[100, 3, 70],⟨areaIndex (0,4,5),true,(13989/50000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 3, 71],⟨areaIndex (2,4,5),true,(354941/1000000)⟩⟩, .regular ⟨.polynomial 14,[12],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (0,2,5),true,(13989/50000)⟩⟩, .regular ⟨.polynomial 16,[18],⟨areaIndex (3,4,5),false,(74831/250000)⟩⟩,
   .regular ⟨.polynomial 31,[13],⟨areaIndex (2,4,5),false,(10873/15625)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(645059/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(645059/1000000)⟩, ⟨areaIndex (2,4,5),false,(10873/15625)⟩, ⟨areaIndex (3,4,5),false,(74831/250000)⟩,
   ⟨areaIndex (0,2,5),true,(13989/50000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (2,4,5),true,(354941/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(13989/50000)⟩, ⟨areaIndex (2,4,8),true,(138827/1000000)⟩, ⟨areaIndex (1,4,7),true,(24049/125000)⟩,
   ⟨areaIndex (2,5,8),true,(61557/500000)⟩, ⟨areaIndex (0,5,8),true,(4689/50000)⟩, ⟨areaIndex (2,5,7),true,(2277/15625)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[70, 79, 104, 110, 118, 17, 101],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[70, 78, 11, 108, 111, 27, 14],⟨areaIndex (3,7,8),true,(121841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[70, 94, 101, 1, 99, 9, 85],⟨areaIndex (4,7,8),true,(99141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[69, 80, 27, 100, 2, 93, 14],⟨areaIndex (2,7,8),true,(1584/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[69, 80, 99, 12, 29, 111, 22],⟨areaIndex (0,7,8),true,(71973/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 31, 95, 97, 123, 122, 121],⟨areaIndex (0,1,7),true,(109931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 32, 96, 98, 10, 106, 22],⟨areaIndex (1,5,7),true,(173953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 33, 97, 99, 28, 12],⟨areaIndex (2,5,7),true,(152191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 34, 98, 100, 51, 93],⟨areaIndex (3,5,7),false,(632063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 35, 99, 101, 10, 11],⟨areaIndex (4,5,7),false,(4307/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 87, 19, 17, 71, 70],⟨areaIndex (2,8,9),false,(677313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[72, 87, 97, 101, 14, 17, 30],⟨areaIndex (0,5,7),true,(154189/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(154189/500000)⟩, ⟨areaIndex (2,8,9),false,(677313/1000000)⟩, ⟨areaIndex (4,5,7),false,(4307/8000)⟩,
   ⟨areaIndex (3,5,7),false,(632063/1000000)⟩, ⟨areaIndex (2,5,7),true,(152191/1000000)⟩, ⟨areaIndex (1,5,7),true,(173953/500000)⟩,
   ⟨areaIndex (0,1,7),true,(109931/1000000)⟩, ⟨areaIndex (0,7,8),true,(71973/500000)⟩, ⟨areaIndex (2,7,8),true,(1584/15625)⟩,
   ⟨areaIndex (4,7,8),true,(99141/1000000)⟩, ⟨areaIndex (3,7,8),true,(121841/1000000)⟩, ⟨areaIndex (1,2,7),true,(29393/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 85, 98, 8, 27, 95, 94],⟨areaIndex (3,4,7),true,(121989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 88, 11, 93, 130, 128, 7],⟨areaIndex (0,1,8),true,(26751/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 89, 12, 94, 114, 7],⟨areaIndex (1,5,8),true,(35091/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 90, 13, 95, 36, 7],⟨areaIndex (2,5,8),true,(7843/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 91, 13, 93, 22, 4],⟨areaIndex (0,5,8),true,(101599/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 92],⟨areaIndex (2,3,5),true,(350613/500000)⟩⟩,
   .regular ⟨.polynomial 18,[125, 1, 95],⟨areaIndex (0,4,5),true,(287599/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 123, 93],⟨areaIndex (0,5,9),true,(247189/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 124, 93],⟨areaIndex (0,8,9),true,(164973/500000)⟩⟩, .regular ⟨.polynomial 21,[20, 120, 113],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩,
   .regular ⟨.polynomial 22,[119, 7, 99],⟨areaIndex (1,4,5),true,(81591/250000)⟩⟩, .regular ⟨.polynomial 23,[115, 113, 10],⟨areaIndex (2,3,4),true,(307989/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(307989/1000000)⟩, ⟨areaIndex (1,4,5),true,(81591/250000)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩,
   ⟨areaIndex (0,8,9),true,(164973/500000)⟩, ⟨areaIndex (0,5,9),true,(247189/500000)⟩, ⟨areaIndex (0,4,5),true,(287599/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(350613/500000)⟩, ⟨areaIndex (0,5,8),true,(101599/1000000)⟩, ⟨areaIndex (2,5,8),true,(7843/62500)⟩,
   ⟨areaIndex (1,5,8),true,(35091/250000)⟩, ⟨areaIndex (0,1,8),true,(26751/250000)⟩, ⟨areaIndex (3,4,7),true,(121989/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[31, 8, 101],⟨areaIndex (2,4,5),true,(71463/200000)⟩⟩, .regular ⟨.polynomial 25,[105, 23, 100],⟨areaIndex (3,5,7),true,(307841/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[103, 23, 101],⟨areaIndex (4,5,7),true,(285141/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 117, 119, 2, 27],⟨areaIndex (2,5,7),true,(38153/250000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 103, 16, 105, 18],⟨areaIndex (0,5,8),true,(2059/20000)⟩⟩, .regular ⟨.polynomial 4,[11, 104, 1, 109, 20],⟨areaIndex (2,5,8),true,(125631/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 3, 130, 120, 34, 17, 73],⟨areaIndex (1,4,7),true,(198059/1000000)⟩⟩, .regular ⟨.polynomial 28,[143, 108, 13, 138, 34, 114, 102],⟨areaIndex (2,4,8),true,(17371/125000)⟩⟩,
   .regular ⟨.polynomial 29,[139, 3, 109],⟨areaIndex (0,4,5),true,(5779/20000)⟩⟩, .regular ⟨.polynomial 30,[1, 3, 110],⟨areaIndex (2,4,5),true,(357599/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (0,2,5),true,(5779/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(5779/20000)⟩, ⟨areaIndex (1,2,5),true,(75893/250000)⟩, ⟨areaIndex (2,4,5),true,(357599/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(5779/20000)⟩, ⟨areaIndex (2,4,8),true,(17371/125000)⟩, ⟨areaIndex (1,4,7),true,(198059/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(125631/1000000)⟩, ⟨areaIndex (0,5,8),true,(2059/20000)⟩, ⟨areaIndex (2,5,7),true,(38153/250000)⟩,
   ⟨areaIndex (4,5,7),true,(285141/1000000)⟩, ⟨areaIndex (3,5,7),true,(307841/1000000)⟩, ⟨areaIndex (2,4,5),true,(71463/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[18],⟨areaIndex (3,4,5),false,(149387/500000)⟩⟩, .regular ⟨.polynomial 31,[13],⟨areaIndex (2,4,5),false,(692011/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(642401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[109, 118, 143, 149, 157, 17, 140],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[109, 117, 11, 147, 150, 27, 14],⟨areaIndex (3,7,8),true,(30851/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[109, 133, 140, 1, 138, 9, 124],⟨areaIndex (4,7,8),true,(99159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[108, 119, 27, 139, 2, 132, 14],⟨areaIndex (2,7,8),true,(25539/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[108, 119, 138, 12, 29, 150, 22],⟨areaIndex (0,7,8),true,(74289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 31, 134, 136, 162, 161, 160],⟨areaIndex (0,1,7),true,(110001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 32, 135, 137, 10, 145, 22],⟨areaIndex (1,5,7),true,(175331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 33, 136, 138, 28, 12],⟨areaIndex (2,5,7),true,(30657/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 34, 137, 139, 90, 132],⟨areaIndex (3,5,7),false,(25237/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(25237/40000)⟩, ⟨areaIndex (2,5,7),true,(30657/200000)⟩, ⟨areaIndex (1,5,7),true,(175331/500000)⟩,
   ⟨areaIndex (0,1,7),true,(110001/1000000)⟩, ⟨areaIndex (0,7,8),true,(74289/500000)⟩, ⟨areaIndex (2,7,8),true,(25539/250000)⟩,
   ⟨areaIndex (4,7,8),true,(99159/1000000)⟩, ⟨areaIndex (3,7,8),true,(30851/250000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(642401/1000000)⟩, ⟨areaIndex (2,4,5),false,(692011/1000000)⟩, ⟨areaIndex (3,4,5),false,(149387/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 35, 138, 140, 10, 11],⟨areaIndex (4,5,7),false,(534901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 126, 19, 17, 110, 109],⟨areaIndex (2,8,9),false,(675801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[111, 126, 136, 140, 14, 17, 30],⟨areaIndex (0,5,7),true,(63883/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 124, 137, 8, 27, 134, 133],⟨areaIndex (3,4,7),true,(24517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 127, 11, 132, 169, 167, 7],⟨areaIndex (0,1,8),true,(669/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 128, 12, 133, 153, 7],⟨areaIndex (1,5,8),true,(141023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 129, 13, 134, 36, 7],⟨areaIndex (2,5,8),true,(125957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 130, 13, 132, 22, 4],⟨areaIndex (0,5,8),true,(26443/250000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 131],⟨areaIndex (2,3,5),true,(351003/500000)⟩⟩, .regular ⟨.polynomial 18,[164, 1, 134],⟨areaIndex (0,4,5),true,(72943/250000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 162, 132],⟨areaIndex (0,5,9),true,(101083/200000)⟩⟩, .regular ⟨.polynomial 20,[15, 163, 132],⟨areaIndex (0,8,9),true,(167289/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(167289/500000)⟩, ⟨areaIndex (0,5,9),true,(101083/200000)⟩, ⟨areaIndex (0,4,5),true,(72943/250000)⟩,
   ⟨areaIndex (2,3,5),true,(351003/500000)⟩, ⟨areaIndex (0,5,8),true,(26443/250000)⟩, ⟨areaIndex (2,5,8),true,(125957/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(141023/1000000)⟩, ⟨areaIndex (0,1,8),true,(669/6250)⟩, ⟨areaIndex (3,4,7),true,(24517/200000)⟩,
   ⟨areaIndex (0,5,7),true,(63883/200000)⟩, ⟨areaIndex (2,8,9),false,(675801/1000000)⟩, ⟨areaIndex (4,5,7),false,(534901/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[20, 159, 152],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 22,[158, 7, 138],⟨areaIndex (1,4,5),true,(327023/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[154, 152, 10],⟨areaIndex (2,3,4),true,(61717/200000)⟩⟩, .regular ⟨.polynomial 24,[31, 8, 140],⟨areaIndex (2,4,5),true,(14317/40000)⟩⟩,
   .regular ⟨.polynomial 25,[144, 23, 139],⟨areaIndex (3,5,7),true,(77351/250000)⟩⟩, .regular ⟨.polynomial 26,[142, 23, 140],⟨areaIndex (4,5,7),true,(285159/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 156, 158, 2, 27],⟨areaIndex (2,5,7),true,(30689/200000)⟩⟩, .regular ⟨.polynomial 27,[9, 142, 16, 144, 18],⟨areaIndex (0,5,8),true,(106263/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 143, 1, 148, 20],⟨areaIndex (2,5,8),true,(25219/200000)⟩⟩, .regular ⟨.polynomial 10,[8, 3, 169, 159, 34, 17, 112],⟨areaIndex (1,4,7),true,(198711/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[182, 147, 13, 177, 34, 153, 141],⟨areaIndex (2,4,8),true,(140019/1000000)⟩⟩, .regular ⟨.polynomial 29,[178, 3, 148],⟨areaIndex (0,4,5),true,(292263/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(292263/1000000)⟩, ⟨areaIndex (2,4,8),true,(140019/1000000)⟩, ⟨areaIndex (1,4,7),true,(198711/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(25219/200000)⟩, ⟨areaIndex (0,5,8),true,(106263/1000000)⟩, ⟨areaIndex (2,5,7),true,(30689/200000)⟩,
   ⟨areaIndex (4,5,7),true,(285159/1000000)⟩, ⟨areaIndex (3,5,7),true,(77351/250000)⟩, ⟨areaIndex (2,4,5),true,(14317/40000)⟩,
   ⟨areaIndex (2,3,4),true,(61717/200000)⟩, ⟨areaIndex (1,4,5),true,(327023/1000000)⟩, ⟨areaIndex (1,2,3),true,(303879/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[1, 3, 149],⟨areaIndex (2,4,5),true,(179557/500000)⟩⟩, .regular ⟨.polynomial 14,[12],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (0,2,5),true,(292263/1000000)⟩⟩, .regular ⟨.polynomial 16,[18],⟨areaIndex (3,4,5),false,(148997/500000)⟩⟩,
   .regular ⟨.polynomial 31,[13],⟨areaIndex (2,4,5),false,(138283/200000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(320443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[148, 157, 182, 188, 196, 17, 179],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[148, 156, 11, 186, 189, 27, 14],⟨areaIndex (3,7,8),true,(123807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[148, 172, 179, 1, 177, 9, 163],⟨areaIndex (4,7,8),true,(993/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[147, 158, 27, 178, 2, 171, 14],⟨areaIndex (2,7,8),true,(409/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[147, 158, 177, 12, 29, 189, 22],⟨areaIndex (0,7,8),true,(149821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 31, 173, 175, 201, 200, 199],⟨areaIndex (0,1,7),true,(110041/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(110041/1000000)⟩, ⟨areaIndex (0,7,8),true,(149821/1000000)⟩, ⟨areaIndex (2,7,8),true,(409/4000)⟩,
   ⟨areaIndex (4,7,8),true,(993/10000)⟩, ⟨areaIndex (3,7,8),true,(123807/1000000)⟩, ⟨areaIndex (1,2,7),true,(23583/200000)⟩,
   ⟨areaIndex (2,3,4),false,(320443/500000)⟩, ⟨areaIndex (2,4,5),false,(138283/200000)⟩, ⟨areaIndex (3,4,5),false,(148997/500000)⟩,
   ⟨areaIndex (0,2,5),true,(292263/1000000)⟩, ⟨areaIndex (1,2,5),true,(303879/1000000)⟩, ⟨areaIndex (2,4,5),true,(179557/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 32, 174, 176, 10, 184, 22],⟨areaIndex (1,5,7),true,(351087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 33, 175, 177, 28, 12],⟨areaIndex (2,5,7),true,(7699/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 34, 176, 178, 129, 171],⟨areaIndex (3,5,7),false,(630273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 35, 177, 179, 10, 11],⟨areaIndex (4,5,7),false,(533993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 165, 19, 17, 149, 148],⟨areaIndex (2,8,9),false,(135109/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[150, 165, 175, 179, 14, 17, 30],⟨areaIndex (0,5,7),true,(161937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 163, 176, 8, 27, 173, 172],⟨areaIndex (3,4,7),true,(61339/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 166, 11, 171, 208, 206, 7],⟨areaIndex (0,1,8),true,(5353/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 167, 12, 172, 192, 7],⟨areaIndex (1,5,8),true,(8827/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 168, 13, 173, 36, 7],⟨areaIndex (2,5,8),true,(25261/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 169, 13, 171, 22, 4],⟨areaIndex (0,5,8),true,(53653/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 170],⟨areaIndex (2,3,5),true,(7021/10000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(7021/10000)⟩, ⟨areaIndex (0,5,8),true,(53653/500000)⟩, ⟨areaIndex (2,5,8),true,(25261/200000)⟩,
   ⟨areaIndex (1,5,8),true,(8827/62500)⟩, ⟨areaIndex (0,1,8),true,(5353/50000)⟩, ⟨areaIndex (3,4,7),true,(61339/500000)⟩,
   ⟨areaIndex (0,5,7),true,(161937/500000)⟩, ⟨areaIndex (2,8,9),false,(135109/200000)⟩, ⟨areaIndex (4,5,7),false,(533993/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(630273/1000000)⟩, ⟨areaIndex (2,5,7),true,(7699/50000)⟩, ⟨areaIndex (1,5,7),true,(351087/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[203, 1, 173],⟨areaIndex (0,4,5),true,(146653/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 201, 171],⟨areaIndex (0,5,9),true,(254937/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 202, 171],⟨areaIndex (0,8,9),true,(335821/1000000)⟩⟩, .regular ⟨.polynomial 21,[20, 198, 191],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩,
   .regular ⟨.polynomial 22,[197, 7, 177],⟨areaIndex (1,4,5),true,(5113/15625)⟩⟩, .regular ⟨.polynomial 23,[193, 191, 10],⟨areaIndex (2,3,4),true,(154339/500000)⟩⟩,
   .regular ⟨.polynomial 24,[31, 8, 179],⟨areaIndex (2,4,5),true,(89831/250000)⟩⟩, .regular ⟨.polynomial 25,[183, 23, 178],⟨areaIndex (3,5,7),true,(309807/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[181, 23, 179],⟨areaIndex (4,5,7),true,(2853/10000)⟩⟩, .regular ⟨.polynomial 2,[9, 195, 197, 2, 27],⟨areaIndex (2,5,7),true,(19253/125000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 181, 16, 183, 18],⟨areaIndex (0,5,8),true,(107487/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 182, 1, 187, 20],⟨areaIndex (2,5,8),true,(5053/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(5053/40000)⟩, ⟨areaIndex (0,5,8),true,(107487/1000000)⟩, ⟨areaIndex (2,5,7),true,(19253/125000)⟩,
   ⟨areaIndex (4,5,7),true,(2853/10000)⟩, ⟨areaIndex (3,5,7),true,(309807/1000000)⟩, ⟨areaIndex (2,4,5),true,(89831/250000)⟩,
   ⟨areaIndex (2,3,4),true,(154339/500000)⟩, ⟨areaIndex (1,4,5),true,(5113/15625)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩,
   ⟨areaIndex (0,8,9),true,(335821/1000000)⟩, ⟨areaIndex (0,5,9),true,(254937/500000)⟩, ⟨areaIndex (0,4,5),true,(146653/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 10,[8, 3, 208, 198, 34, 17, 151],⟨areaIndex (1,4,7),true,(99421/500000)⟩⟩, .regular ⟨.polynomial 28,[221, 186, 13, 216, 34, 192, 180],⟨areaIndex (2,4,8),true,(140379/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[217, 3, 187],⟨areaIndex (0,4,5),true,(293487/1000000)⟩⟩, .regular ⟨.polynomial 30,[1, 3, 188],⟨areaIndex (2,4,5),true,(44963/125000)⟩⟩,
   .regular ⟨.polynomial 14,[12],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (0,2,5),true,(293487/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[18],⟨areaIndex (3,4,5),false,(2979/10000)⟩⟩, .regular ⟨.polynomial 31,[13],⟨areaIndex (2,4,5),false,(345661/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(80037/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[187, 196, 221, 227, 235, 17, 218],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[187, 195, 11, 225, 228, 27, 14],⟨areaIndex (3,7,8),true,(61959/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[187, 211, 218, 1, 216, 9, 202],⟨areaIndex (4,7,8),true,(99349/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99349/1000000)⟩, ⟨areaIndex (3,7,8),true,(61959/500000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(80037/125000)⟩, ⟨areaIndex (2,4,5),false,(345661/500000)⟩, ⟨areaIndex (3,4,5),false,(2979/10000)⟩,
   ⟨areaIndex (0,2,5),true,(293487/1000000)⟩, ⟨areaIndex (1,2,5),true,(60783/200000)⟩, ⟨areaIndex (2,4,5),true,(44963/125000)⟩,
   ⟨areaIndex (0,4,5),true,(293487/1000000)⟩, ⟨areaIndex (2,4,8),true,(140379/1000000)⟩, ⟨areaIndex (1,4,7),true,(99421/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[186, 197, 27, 217, 2, 210, 14],⟨areaIndex (2,7,8),true,(102313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[186, 197, 216, 12, 29, 228, 22],⟨areaIndex (0,7,8),true,(2346/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 31, 212, 214, 240, 239, 238],⟨areaIndex (0,1,7),true,(110057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 32, 213, 215, 10, 223, 22],⟨areaIndex (1,5,7),true,(175593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 33, 214, 216, 28, 12],⟨areaIndex (2,5,7),true,(77111/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 34, 215, 217, 168, 210],⟨areaIndex (3,5,7),false,(315009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 35, 216, 218, 10, 11],⟨areaIndex (4,5,7),false,(533769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 204, 19, 17, 188, 187],⟨areaIndex (2,8,9),false,(675461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[189, 204, 214, 218, 14, 17, 30],⟨areaIndex (0,5,7),true,(162789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 202, 215, 8, 27, 212, 211],⟨areaIndex (3,4,7),true,(24539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 205, 11, 210, 247, 245, 7],⟨areaIndex (0,1,8),true,(26767/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 206, 12, 211, 231, 7],⟨areaIndex (1,5,8),true,(141303/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(141303/1000000)⟩, ⟨areaIndex (0,1,8),true,(26767/250000)⟩, ⟨areaIndex (3,4,7),true,(24539/200000)⟩,
   ⟨areaIndex (0,5,7),true,(162789/500000)⟩, ⟨areaIndex (2,8,9),false,(675461/1000000)⟩, ⟨areaIndex (4,5,7),false,(533769/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(315009/500000)⟩, ⟨areaIndex (2,5,7),true,(77111/500000)⟩, ⟨areaIndex (1,5,7),true,(175593/500000)⟩,
   ⟨areaIndex (0,1,7),true,(110057/1000000)⟩, ⟨areaIndex (0,7,8),true,(2346/15625)⟩, ⟨areaIndex (2,7,8),true,(102313/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 207, 13, 212, 36, 7],⟨areaIndex (2,5,8),true,(25281/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 208, 13, 210, 22, 4],⟨areaIndex (0,5,8),true,(107861/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 209],⟨areaIndex (2,3,5),true,(702163/1000000)⟩⟩, .regular ⟨.polynomial 18,[242, 1, 212],⟨areaIndex (0,4,5),true,(293861/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 240, 210],⟨areaIndex (0,5,9),true,(255789/500000)⟩⟩, .regular ⟨.polynomial 20,[15, 241, 210],⟨areaIndex (0,8,9),true,(21009/62500)⟩⟩,
   .regular ⟨.polynomial 21,[20, 237, 230],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 22,[236, 7, 216],⟨areaIndex (1,4,5),true,(327303/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[232, 230, 10],⟨areaIndex (2,3,4),true,(61739/200000)⟩⟩, .regular ⟨.polynomial 24,[31, 8, 218],⟨areaIndex (2,4,5),true,(44973/125000)⟩⟩,
   .regular ⟨.polynomial 25,[222, 23, 217],⟨areaIndex (3,5,7),true,(154959/500000)⟩⟩, .regular ⟨.polynomial 26,[220, 23, 218],⟨areaIndex (4,5,7),true,(285349/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(285349/1000000)⟩, ⟨areaIndex (3,5,7),true,(154959/500000)⟩, ⟨areaIndex (2,4,5),true,(44973/125000)⟩,
   ⟨areaIndex (2,3,4),true,(61739/200000)⟩, ⟨areaIndex (1,4,5),true,(327303/1000000)⟩, ⟨areaIndex (1,2,3),true,(303919/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(21009/62500)⟩, ⟨areaIndex (0,5,9),true,(255789/500000)⟩, ⟨areaIndex (0,4,5),true,(293861/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(702163/1000000)⟩, ⟨areaIndex (0,5,8),true,(107861/1000000)⟩, ⟨areaIndex (2,5,8),true,(25281/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 2,[9, 234, 236, 2, 27],⟨areaIndex (2,5,7),true,(77121/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 220, 16, 222, 18],⟨areaIndex (0,5,8),true,(53963/500000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 221, 1, 226, 20],⟨areaIndex (2,5,8),true,(63209/500000)⟩⟩, .regular ⟨.polynomial 10,[8, 3, 247, 237, 34, 17, 190],⟨areaIndex (1,4,7),true,(19887/100000)⟩⟩,
   .regular ⟨.polynomial 28,[260, 225, 13, 255, 34, 231, 219],⟨areaIndex (2,4,8),true,(28103/200000)⟩⟩, .regular ⟨.polynomial 29,[256, 3, 226],⟨areaIndex (0,4,5),true,(146963/500000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 3, 227],⟨areaIndex (2,4,5),true,(359933/1000000)⟩⟩, .regular ⟨.polynomial 14,[12],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (0,2,5),true,(146963/500000)⟩⟩, .regular ⟨.polynomial 16,[18],⟨areaIndex (3,4,5),false,(297837/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13],⟨areaIndex (2,4,5),false,(138261/200000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(640067/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(640067/1000000)⟩, ⟨areaIndex (2,4,5),false,(138261/200000)⟩, ⟨areaIndex (3,4,5),false,(297837/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(146963/500000)⟩, ⟨areaIndex (1,2,5),true,(303919/1000000)⟩, ⟨areaIndex (2,4,5),true,(359933/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(146963/500000)⟩, ⟨areaIndex (2,4,8),true,(28103/200000)⟩, ⟨areaIndex (1,4,7),true,(19887/100000)⟩,
   ⟨areaIndex (2,5,8),true,(63209/500000)⟩, ⟨areaIndex (0,5,8),true,(53963/500000)⟩, ⟨areaIndex (2,5,7),true,(77121/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[226, 235, 260, 266, 274, 17, 257],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[226, 234, 11, 264, 267, 27, 14],⟨areaIndex (3,7,8),true,(123951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[226, 250, 257, 1, 255, 9, 241],⟨areaIndex (4,7,8),true,(99367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[225, 236, 27, 256, 2, 249, 14],⟨areaIndex (2,7,8),true,(102337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[225, 236, 255, 12, 29, 267, 22],⟨areaIndex (0,7,8),true,(150227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 31, 251, 253, 279, 278, 277],⟨areaIndex (0,1,7),true,(110063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 32, 252, 254, 10, 262, 22],⟨areaIndex (1,5,7),true,(351217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 33, 253, 255, 28, 12],⟨areaIndex (2,5,7),true,(154319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 34, 254, 256, 207, 249],⟨areaIndex (3,5,7),false,(629919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 35, 255, 257, 10, 11],⟨areaIndex (4,5,7),false,(533691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 243, 19, 17, 227, 226],⟨areaIndex (2,8,9),false,(675431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[228, 243, 253, 257, 14, 17, 30],⟨areaIndex (0,5,7),true,(81551/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(81551/250000)⟩, ⟨areaIndex (2,8,9),false,(675431/1000000)⟩, ⟨areaIndex (4,5,7),false,(533691/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(629919/1000000)⟩, ⟨areaIndex (2,5,7),true,(154319/1000000)⟩, ⟨areaIndex (1,5,7),true,(351217/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(110063/1000000)⟩, ⟨areaIndex (0,7,8),true,(150227/1000000)⟩, ⟨areaIndex (2,7,8),true,(102337/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(99367/1000000)⟩, ⟨areaIndex (3,7,8),true,(123951/1000000)⟩, ⟨areaIndex (1,2,7),true,(737/6250)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 241, 254, 8, 27, 251, 250],⟨areaIndex (3,4,7),true,(122699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 244, 11, 249, 286, 284, 7],⟨areaIndex (0,1,8),true,(1673/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 245, 12, 250, 270, 7],⟨areaIndex (1,5,8),true,(14133/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 246, 13, 251, 36, 7],⟨areaIndex (2,5,8),true,(126449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 247, 13, 249, 22, 4],⟨areaIndex (0,5,8),true,(54031/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 248],⟨areaIndex (2,3,5),true,(702187/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[281, 1, 251],⟨areaIndex (0,4,5),true,(147031/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 279, 249],⟨areaIndex (0,5,9),true,(128051/250000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 280, 249],⟨areaIndex (0,8,9),true,(336227/1000000)⟩⟩, .regular ⟨.polynomial 21,[20, 276, 269],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 22,[275, 7, 255],⟨areaIndex (1,4,5),true,(32733/100000)⟩⟩, .regular ⟨.polynomial 23,[271, 269, 10],⟨areaIndex (2,3,4),true,(308699/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(308699/1000000)⟩, ⟨areaIndex (1,4,5),true,(32733/100000)⟩, ⟨areaIndex (1,2,3),true,(3799/12500)⟩,
   ⟨areaIndex (0,8,9),true,(336227/1000000)⟩, ⟨areaIndex (0,5,9),true,(128051/250000)⟩, ⟨areaIndex (0,4,5),true,(147031/500000)⟩,
   ⟨areaIndex (2,3,5),true,(702187/1000000)⟩, ⟨areaIndex (0,5,8),true,(54031/500000)⟩, ⟨areaIndex (2,5,8),true,(126449/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(14133/100000)⟩, ⟨areaIndex (0,1,8),true,(1673/15625)⟩, ⟨areaIndex (3,4,7),true,(122699/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 24,[31, 8, 257],⟨areaIndex (2,4,5),true,(89991/250000)⟩⟩, .regular ⟨.polynomial 25,[261, 23, 256],⟨areaIndex (3,5,7),true,(309951/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[259, 23, 257],⟨areaIndex (4,5,7),true,(285367/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 273, 275, 2, 27],⟨areaIndex (2,5,7),true,(154327/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 259, 16, 261, 18],⟨areaIndex (0,5,8),true,(54043/500000)⟩⟩, .regular ⟨.polynomial 4,[11, 260, 1, 265, 20],⟨areaIndex (2,5,8),true,(63227/500000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 3, 286, 276, 34, 17, 229],⟨areaIndex (1,4,7),true,(99439/500000)⟩⟩, .regular ⟨.polynomial 28,[299, 264, 13, 294, 34, 270, 258],⟨areaIndex (2,4,8),true,(35141/250000)⟩⟩,
   .regular ⟨.polynomial 29,[295, 3, 265],⟨areaIndex (0,4,5),true,(147043/500000)⟩⟩, .regular ⟨.polynomial 30,[1, 3, 266],⟨areaIndex (2,4,5),true,(180009/500000)⟩⟩,
   .regular ⟨.polynomial 14,[12],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (0,2,5),true,(147043/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(147043/500000)⟩, ⟨areaIndex (1,2,5),true,(3799/12500)⟩, ⟨areaIndex (2,4,5),true,(180009/500000)⟩,
   ⟨areaIndex (0,4,5),true,(147043/500000)⟩, ⟨areaIndex (2,4,8),true,(35141/250000)⟩, ⟨areaIndex (1,4,7),true,(99439/500000)⟩,
   ⟨areaIndex (2,5,8),true,(63227/500000)⟩, ⟨areaIndex (0,5,8),true,(54043/500000)⟩, ⟨areaIndex (2,5,7),true,(154327/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(285367/1000000)⟩, ⟨areaIndex (3,5,7),true,(309951/1000000)⟩, ⟨areaIndex (2,4,5),true,(89991/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 16,[18],⟨areaIndex (3,4,5),false,(297813/1000000)⟩⟩, .regular ⟨.polynomial 31,[13],⟨areaIndex (2,4,5),false,(691301/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(319991/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[264, 272, 10, 302, 305, 26, 13],⟨areaIndex (3,7,8),true,(61981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[264, 288, 295, 39, 293, 8, 279],⟨areaIndex (4,7,8),true,(99373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[263, 274, 26, 294, 40, 287, 13],⟨areaIndex (2,7,8),true,(51173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[263, 274, 293, 11, 28, 305, 21],⟨areaIndex (0,7,8),true,(18781/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 30, 289, 291, 317, 316, 315],⟨areaIndex (0,1,7),true,(22013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 31, 290, 292, 9, 300, 21],⟨areaIndex (1,5,7),true,(351227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 32, 291, 293, 27, 11],⟨areaIndex (2,5,7),true,(38589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 33, 292, 294, 245, 287],⟨areaIndex (3,5,7),false,(314941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 34, 293, 295, 9, 10],⟨areaIndex (4,5,7),false,(16677/31250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(16677/31250)⟩, ⟨areaIndex (3,5,7),false,(314941/500000)⟩, ⟨areaIndex (2,5,7),true,(38589/250000)⟩,
   ⟨areaIndex (1,5,7),true,(351227/1000000)⟩, ⟨areaIndex (0,1,7),true,(22013/200000)⟩, ⟨areaIndex (0,7,8),true,(18781/125000)⟩,
   ⟨areaIndex (2,7,8),true,(51173/500000)⟩, ⟨areaIndex (4,7,8),true,(99373/1000000)⟩, ⟨areaIndex (3,7,8),true,(61981/500000)⟩,
   ⟨areaIndex (2,3,4),false,(319991/500000)⟩, ⟨areaIndex (2,4,5),false,(691301/1000000)⟩, ⟨areaIndex (3,4,5),false,(297813/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[10, 281, 18, 16, 265, 264],⟨areaIndex (2,8,9),false,(33771/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[266, 281, 291, 295, 13, 16, 29],⟨areaIndex (0,5,7),true,(326433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 279, 292, 8, 26, 289, 288],⟨areaIndex (3,4,7),true,(1227/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 282, 11, 287, 324, 322, 7],⟨areaIndex (0,1,8),true,(107073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 283, 12, 288, 308, 7],⟨areaIndex (1,5,8),true,(7067/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 284, 13, 289, 35, 7],⟨areaIndex (2,5,8),true,(25293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 285, 13, 287, 21, 4],⟨areaIndex (0,5,8),true,(21627/200000)⟩⟩, .regular ⟨.polynomial 17,[13, 286],⟨areaIndex (2,3,5),true,(175549/250000)⟩⟩,
   .regular ⟨.polynomial 18,[319, 1, 289],⟨areaIndex (0,4,5),true,(58827/200000)⟩⟩, .regular ⟨.polynomial 19,[7, 317, 287],⟨areaIndex (0,5,9),true,(512433/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 318, 287],⟨areaIndex (0,8,9),true,(42031/125000)⟩⟩, .regular ⟨.polynomial 22,[312, 6, 292],⟨areaIndex (1,4,5),true,(16367/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(16367/50000)⟩, ⟨areaIndex (0,8,9),true,(42031/125000)⟩, ⟨areaIndex (0,5,9),true,(512433/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(58827/200000)⟩, ⟨areaIndex (2,3,5),true,(175549/250000)⟩, ⟨areaIndex (0,5,8),true,(21627/200000)⟩,
   ⟨areaIndex (2,5,8),true,(25293/200000)⟩, ⟨areaIndex (1,5,8),true,(7067/50000)⟩, ⟨areaIndex (0,1,8),true,(107073/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(1227/10000)⟩, ⟨areaIndex (0,5,7),true,(326433/1000000)⟩, ⟨areaIndex (2,8,9),false,(33771/50000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 23,[308, 306, 9],⟨areaIndex (2,3,4),true,(3087/10000)⟩⟩, .regular ⟨.polynomial 24,[29, 7, 294],⟨areaIndex (2,4,5),true,(360029/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[298, 22, 293],⟨areaIndex (3,5,7),true,(154981/500000)⟩⟩, .regular ⟨.polynomial 26,[296, 22, 294],⟨areaIndex (4,5,7),true,(285373/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 310, 312, 2, 25],⟨areaIndex (2,5,7),true,(77179/500000)⟩⟩, .regular ⟨.polynomial 27,[8, 296, 15, 298, 17],⟨areaIndex (0,5,8),true,(6759/62500)⟩⟩,
   .regular ⟨.polynomial 4,[10, 297, 1, 302, 19],⟨areaIndex (2,5,8),true,(126467/1000000)⟩⟩, .regular ⟨.polynomial 10,[45, 3, 323, 313, 32, 16, 266],⟨areaIndex (1,4,7),true,(198881/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[336, 301, 12, 331, 32, 307, 295],⟨areaIndex (2,4,8),true,(70291/500000)⟩⟩, .regular ⟨.polynomial 29,[332, 3, 302],⟨areaIndex (0,4,5),true,(4596/15625)⟩⟩,
   .regular ⟨.polynomial 30,[1, 3, 303],⟨areaIndex (2,4,5),true,(360049/1000000)⟩⟩, .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(4596/15625)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(4596/15625)⟩, ⟨areaIndex (2,4,5),true,(360049/1000000)⟩, ⟨areaIndex (0,4,5),true,(4596/15625)⟩,
   ⟨areaIndex (2,4,8),true,(70291/500000)⟩, ⟨areaIndex (1,4,7),true,(198881/1000000)⟩, ⟨areaIndex (2,5,8),true,(126467/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(6759/62500)⟩, ⟨areaIndex (2,5,7),true,(77179/500000)⟩, ⟨areaIndex (4,5,7),true,(285373/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(154981/500000)⟩, ⟨areaIndex (2,4,5),true,(360029/1000000)⟩, ⟨areaIndex (2,3,4),true,(3087/10000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 16,[16],⟨areaIndex (3,4,5),false,(74451/250000)⟩⟩, .regular ⟨.polynomial 31,[12],⟨areaIndex (2,4,5),false,(6913/10000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (2,3,4),false,(639951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[300, 308, 9, 338, 341, 24, 12],⟨areaIndex (3,7,8),true,(61983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[300, 324, 331, 75, 329, 7, 315],⟨areaIndex (4,7,8),true,(6211/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[299, 310, 24, 330, 76, 323, 12],⟨areaIndex (2,7,8),true,(102349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[299, 310, 329, 10, 26, 341, 19],⟨areaIndex (0,7,8),true,(75127/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 28, 325, 327, 44, 335, 19],⟨areaIndex (1,5,7),true,(351231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 29, 326, 328, 24, 9],⟨areaIndex (2,5,7),true,(154369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 30, 327, 329, 280, 322],⟨areaIndex (3,5,7),false,(157467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 31, 328, 330, 8, 9],⟨areaIndex (4,5,7),false,(266827/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[300, 315, 325, 329, 11, 13, 25],⟨areaIndex (0,5,7),true,(326517/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(326517/1000000)⟩, ⟨areaIndex (4,5,7),false,(266827/500000)⟩, ⟨areaIndex (3,5,7),false,(157467/250000)⟩,
   ⟨areaIndex (2,5,7),true,(154369/1000000)⟩, ⟨areaIndex (1,5,7),true,(351231/1000000)⟩, ⟨areaIndex (0,7,8),true,(75127/500000)⟩,
   ⟨areaIndex (2,7,8),true,(102349/1000000)⟩, ⟨areaIndex (4,7,8),true,(6211/62500)⟩, ⟨areaIndex (3,7,8),true,(61983/500000)⟩,
   ⟨areaIndex (2,3,4),false,(639951/1000000)⟩, ⟨areaIndex (2,4,5),false,(6913/10000)⟩, ⟨areaIndex (3,4,5),false,(74451/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 315, 8, 320, 340, 4],⟨areaIndex (1,5,8),true,(4417/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 316, 9, 321, 29, 4],⟨areaIndex (2,5,8),true,(126471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 317, 9, 319, 16, 2],⟨areaIndex (0,5,8),true,(54081/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 318],⟨areaIndex (2,3,5),true,(702199/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[351, 1, 321],⟨areaIndex (0,4,5),true,(147081/500000)⟩⟩, .regular ⟨.polynomial 19,[5, 349, 319],⟨areaIndex (0,5,9),true,(512517/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 350, 319],⟨areaIndex (0,8,9),true,(168127/500000)⟩⟩, .regular ⟨.polynomial 24,[22, 5, 324],⟨areaIndex (2,4,5),true,(360053/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[328, 16, 323],⟨areaIndex (3,5,7),true,(154983/500000)⟩⟩, .regular ⟨.polynomial 26,[326, 16, 324],⟨areaIndex (4,5,7),true,(4459/15625)⟩⟩,
   .regular ⟨.polynomial 2,[6, 340, 342, 2, 19],⟨areaIndex (2,5,7),true,(15437/100000)⟩⟩, .regular ⟨.polynomial 27,[6, 326, 11, 328, 12],⟨areaIndex (0,5,8),true,(21633/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(21633/200000)⟩, ⟨areaIndex (2,5,7),true,(15437/100000)⟩, ⟨areaIndex (4,5,7),true,(4459/15625)⟩,
   ⟨areaIndex (3,5,7),true,(154983/500000)⟩, ⟨areaIndex (2,4,5),true,(360053/1000000)⟩, ⟨areaIndex (0,8,9),true,(168127/500000)⟩,
   ⟨areaIndex (0,5,9),true,(512517/1000000)⟩, ⟨areaIndex (0,4,5),true,(147081/500000)⟩, ⟨areaIndex (2,3,5),true,(702199/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(54081/500000)⟩, ⟨areaIndex (2,5,8),true,(126471/1000000)⟩, ⟨areaIndex (1,5,8),true,(4417/31250)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 4,[8, 327, 1, 332, 14],⟨areaIndex (2,5,8),true,(15809/125000)⟩⟩, .regular ⟨.polynomial 10,[75, 3, 353, 343, 62, 46, 296],⟨areaIndex (1,4,7),true,(99441/500000)⟩⟩,
   .regular ⟨.polynomial 28,[366, 331, 10, 361, 26, 337, 325],⟨areaIndex (2,4,8),true,(35147/250000)⟩⟩, .regular ⟨.polynomial 29,[362, 3, 332],⟨areaIndex (0,4,5),true,(58833/200000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 3, 333],⟨areaIndex (2,4,5),true,(18003/50000)⟩⟩, .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(58833/200000)⟩⟩,
   .regular ⟨.polynomial 16,[14],⟨areaIndex (3,4,5),false,(297801/1000000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,4),false,(31997/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[329, 337, 8, 367, 370, 53, 11],⟨areaIndex (3,7,8),true,(123967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[329, 353, 360, 104, 358, 6, 344],⟨areaIndex (4,7,8),true,(99377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[328, 339, 21, 359, 105, 352, 11],⟨areaIndex (2,7,8),true,(102351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[328, 339, 358, 9, 55, 370, 16],⟨areaIndex (0,7,8),true,(9391/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(9391/62500)⟩, ⟨areaIndex (2,7,8),true,(102351/1000000)⟩, ⟨areaIndex (4,7,8),true,(99377/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(123967/1000000)⟩, ⟨areaIndex (2,3,4),false,(31997/50000)⟩, ⟨areaIndex (3,4,5),false,(297801/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(58833/200000)⟩, ⟨areaIndex (2,4,5),true,(18003/50000)⟩, ⟨areaIndex (0,4,5),true,(58833/200000)⟩,
   ⟨areaIndex (2,4,8),true,(35147/250000)⟩, ⟨areaIndex (1,4,7),true,(99441/500000)⟩, ⟨areaIndex (2,5,8),true,(15809/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 57, 354, 356, 20, 7],⟨areaIndex (2,5,7),true,(154373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 58, 355, 357, 308, 350],⟨areaIndex (3,5,7),false,(78733/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 59, 356, 358, 36, 7],⟨areaIndex (4,5,7),false,(533651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[328, 343, 353, 357, 9, 11, 21],⟨areaIndex (0,5,7),true,(326547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 343, 7, 348, 24, 3],⟨areaIndex (2,5,8),true,(126473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 344, 7, 346, 13, 1],⟨areaIndex (0,5,8),true,(27043/250000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 345],⟨areaIndex (2,3,5),true,(702201/1000000)⟩⟩, .regular ⟨.polynomial 18,[378, 1, 348],⟨areaIndex (0,4,5),true,(73543/250000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 376, 346],⟨areaIndex (0,5,9),true,(512547/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 377, 346],⟨areaIndex (0,8,9),true,(5254/15625)⟩⟩,
   .regular ⟨.polynomial 24,[19, 5, 351],⟨areaIndex (2,4,5),true,(360061/1000000)⟩⟩, .regular ⟨.polynomial 25,[355, 14, 350],⟨areaIndex (3,5,7),true,(309967/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(309967/1000000)⟩, ⟨areaIndex (2,4,5),true,(360061/1000000)⟩, ⟨areaIndex (0,8,9),true,(5254/15625)⟩,
   ⟨areaIndex (0,5,9),true,(512547/1000000)⟩, ⟨areaIndex (0,4,5),true,(73543/250000)⟩, ⟨areaIndex (2,3,5),true,(702201/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(27043/250000)⟩, ⟨areaIndex (2,5,8),true,(126473/1000000)⟩, ⟨areaIndex (0,5,7),true,(326547/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(533651/1000000)⟩, ⟨areaIndex (3,5,7),false,(78733/125000)⟩, ⟨areaIndex (2,5,7),true,(154373/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 2,[5, 366, 368, 1, 16],⟨areaIndex (2,5,7),true,(77187/500000)⟩⟩, .regular ⟨.polynomial 27,[5, 352, 9, 354, 10],⟨areaIndex (0,5,8),true,(108173/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 353, 1, 358, 12],⟨areaIndex (2,5,8),true,(63237/500000)⟩⟩, .regular ⟨.polynomial 28,[391, 356, 8, 386, 21, 362, 350],⟨areaIndex (2,4,8),true,(140591/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[387, 2, 357],⟨areaIndex (0,4,5),true,(294173/1000000)⟩⟩, .regular ⟨.polynomial 30,[1, 2, 358],⟨areaIndex (2,4,5),true,(72013/200000)⟩⟩,
   .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(294173/1000000)⟩⟩, .regular ⟨.polynomial 16,[12],⟨areaIndex (3,4,5),false,(297799/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,4),false,(127987/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[0, 78, 375, 377, 55, 1],⟨areaIndex (4,5,7),false,(533649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[347, 362, 372, 376, 3, 5, 13],⟨areaIndex (0,5,7),true,(163279/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[1, 362, 25, 364, 6, 0],⟨areaIndex (0,5,8),true,(4327/40000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(4327/40000)⟩, ⟨areaIndex (0,5,7),true,(163279/500000)⟩, ⟨areaIndex (4,5,7),false,(533649/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(127987/200000)⟩, ⟨areaIndex (3,4,5),false,(297799/1000000)⟩, ⟨areaIndex (0,2,5),true,(294173/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(72013/200000)⟩, ⟨areaIndex (0,4,5),true,(294173/1000000)⟩, ⟨areaIndex (2,4,8),true,(140591/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(63237/500000)⟩, ⟨areaIndex (0,5,8),true,(108173/1000000)⟩, ⟨areaIndex (2,5,7),true,(77187/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(294173/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(4327/40000)⟩,
   ⟨areaIndex (0,5,9),true,(512547/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(5254/15625)⟩,
   ⟨areaIndex (2,3,4),true,(3087/10000)⟩, ⟨areaIndex (2,4,5),false,(6913/10000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(309967/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpStage0
