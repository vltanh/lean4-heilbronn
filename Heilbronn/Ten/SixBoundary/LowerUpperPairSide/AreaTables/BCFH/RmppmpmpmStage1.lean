module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppmpmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(463629/1000000)), ((21139/200000),(201211/500000)), ((614797/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((614797/1000000),(881577/1000000)), ((328117/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(90023/125000)), ((212863/1000000),(519221/1000000)), ((73377/250000),(32659/50000)), ((32399/62500),(219367/250000)), ((384119/500000),(1)), ((119863/1000000),(267999/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(311836865069/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(942823879/1000000000)⟩,
   ⟨areaIndex (1,2,8),false,(85101453347/125000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(29847170297/40000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(124914430699/200000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(20608711369/125000000000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(318021640497/500000000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(557470783/4000000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(145505323933/1000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(614797/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(209388035903/500000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(83358746513/500000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (311836865069/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (942823879/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (85101453347/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (29847170297/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (124914430699/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (20608711369/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (318021640497/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (557470783/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (145505323933/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (614797/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (209388035903/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (83358746513/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 4 1 3 5 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 9 1 3 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 0 2 4 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 1 3 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 0 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 0 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 8 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (4,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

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

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,5,9) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 3 5 0 1 4 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 4 2 3 5 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,5,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 24, 15],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[56, 44, 53, 48, 13],⟨areaIndex (0,2,5),true,(4159/31250)⟩⟩,
   .regular ⟨.polynomial 2,[32, 25, 31, 27, 2],⟨areaIndex (2,3,7),true,(128071/1000000)⟩⟩, .regular ⟨.polynomial 3,[30, 26, 29, 28, 3],⟨areaIndex (2,4,7),true,(58677/500000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 22, 38, 28, 6],⟨areaIndex (1,5,8),true,(50491/250000)⟩⟩, .regular ⟨.polynomial 5,[32, 23, 29, 27, 7],⟨areaIndex (4,5,8),true,(11997/125000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 0, 48, 30, 5],⟨areaIndex (0,5,8),true,(51733/500000)⟩⟩, .regular ⟨.polynomial 7,[41, 49, 25, 60, 2, 51, 13],⟨areaIndex (1,3,8),true,(33523/250000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 47, 27, 57, 41, 49, 15],⟨areaIndex (1,5,7),true,(5643/40000)⟩⟩, .regular ⟨.polynomial 9,[56, 42, 5, 63, 55, 44, 14],⟨areaIndex (0,4,7),true,(26637/200000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 2, 33, 44, 34, 43, 15],⟨areaIndex (5,7,8),true,(14059/100000)⟩⟩, .regular ⟨.polynomial 11,[65, 7, 44, 58, 62, 42, 15],⟨areaIndex (0,3,7),true,(28447/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(28447/250000)⟩, ⟨areaIndex (5,7,8),true,(14059/100000)⟩, ⟨areaIndex (0,4,7),true,(26637/200000)⟩,
   ⟨areaIndex (1,5,7),true,(5643/40000)⟩, ⟨areaIndex (1,3,8),true,(33523/250000)⟩, ⟨areaIndex (0,5,8),true,(51733/500000)⟩,
   ⟨areaIndex (4,5,8),true,(11997/125000)⟩, ⟨areaIndex (1,5,8),true,(50491/250000)⟩, ⟨areaIndex (2,4,7),true,(58677/500000)⟩,
   ⟨areaIndex (2,3,7),true,(128071/1000000)⟩, ⟨areaIndex (0,2,5),true,(4159/31250)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 36, 33, 10, 54, 42, 13],⟨areaIndex (0,3,8),true,(133301/1000000)⟩⟩, .regular ⟨.polynomial 13,[60, 31, 55, 43, 58, 35, 21],⟨areaIndex (2,4,8),true,(6711/40000)⟩⟩,
   .regular ⟨.polynomial 14,[68, 8, 48, 56, 66, 35, 22],⟨areaIndex (1,4,8),true,(95709/1000000)⟩⟩, .regular ⟨.polynomial 15,[46, 4, 37, 38, 45, 29, 16],⟨areaIndex (3,7,8),true,(25477/250000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 9, 34],⟨areaIndex (0,3,5),true,(329767/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 56, 33],⟨areaIndex (0,3,9),true,(74947/250000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 11, 12],⟨areaIndex (0,4,5),true,(146221/500000)⟩⟩, .regular ⟨.polynomial 19,[56, 52, 16],⟨areaIndex (1,2,3),true,(314071/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[45, 43, 9],⟨areaIndex (2,5,8),true,(32659/100000)⟩⟩, .regular ⟨.polynomial 21,[39, 5, 10],⟨areaIndex (3,5,7),true,(167749/500000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 36, 11],⟨areaIndex (4,5,7),true,(164783/500000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(146221/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(146221/500000)⟩, ⟨areaIndex (4,5,7),true,(164783/500000)⟩, ⟨areaIndex (3,5,7),true,(167749/500000)⟩,
   ⟨areaIndex (2,5,8),true,(32659/100000)⟩, ⟨areaIndex (1,2,3),true,(314071/1000000)⟩, ⟨areaIndex (0,4,5),true,(146221/500000)⟩,
   ⟨areaIndex (0,3,9),true,(74947/250000)⟩, ⟨areaIndex (0,3,5),true,(329767/1000000)⟩, ⟨areaIndex (3,7,8),true,(25477/250000)⟩,
   ⟨areaIndex (1,4,8),true,(95709/1000000)⟩, ⟨areaIndex (2,4,8),true,(6711/40000)⟩, ⟨areaIndex (0,3,8),true,(133301/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[36, 21, 15, 71, 7, 53, 45],⟨areaIndex (3,7,9),true,(120527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[35, 49, 66, 72, 70, 57, 47],⟨areaIndex (3,4,7),true,(12839/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[35, 45, 20, 14, 78, 60, 18],⟨areaIndex (1,7,8),true,(100281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[35, 2, 67, 16, 83, 8, 64],⟨areaIndex (1,2,7),true,(119119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[35, 23, 22, 71, 83, 64, 63],⟨areaIndex (1,3,8),true,(220707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[36, 24, 23, 72, 78, 61, 60],⟨areaIndex (2,3,8),true,(224563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[37, 25, 24, 73, 19, 4, 9],⟨areaIndex (3,7,8),true,(131983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[38, 26, 25, 74, 14, 52, 49],⟨areaIndex (3,8,9),true,(17609/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[38, 30, 66, 4, 86, 80, 77],⟨areaIndex (0,4,7),true,(212307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[39, 31, 67, 5, 84, 79, 21],⟨areaIndex (0,7,8),true,(62421/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[40, 32, 68, 6, 20, 21, 56],⟨areaIndex (4,7,8),true,(647/6250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(647/6250)⟩, ⟨areaIndex (0,7,8),true,(62421/500000)⟩, ⟨areaIndex (0,4,7),true,(212307/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(17609/125000)⟩, ⟨areaIndex (3,7,8),true,(131983/1000000)⟩, ⟨areaIndex (2,3,8),true,(224563/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(220707/1000000)⟩, ⟨areaIndex (1,2,7),true,(119119/1000000)⟩, ⟨areaIndex (1,7,8),true,(100281/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(12839/125000)⟩, ⟨areaIndex (3,7,9),true,(120527/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[39, 59, 8, 7, 71, 67, 57],⟨areaIndex (3,4,7),true,(1661/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 15, 62, 34, 92, 91, 89],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 56, 17, 7, 93, 92, 90],⟨areaIndex (0,1,8),true,(15147/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[14, 57, 18, 8, 15, 22],⟨areaIndex (0,5,8),true,(148727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[15, 58, 19, 9, 71, 41],⟨areaIndex (2,4,8),false,(431107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[16, 59, 20, 10, 16],⟨areaIndex (2,5,8),false,(589437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[43, 19, 67, 38, 89, 18],⟨areaIndex (0,2,7),true,(51893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 32, 66, 68, 70, 29],⟨areaIndex (2,4,7),true,(4249/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[2, 33, 67, 69, 72, 61, 11],⟨areaIndex (3,7,9),true,(129899/1000000)⟩⟩, .regular ⟨.polynomial 25,[68, 13],⟨areaIndex (2,3,5),true,(731833/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[69, 10],⟨areaIndex (2,4,5),true,(70337/100000)⟩⟩, .regular ⟨.polynomial 27,[4, 12, 70],⟨areaIndex (0,2,8),true,(80407/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(80407/250000)⟩, ⟨areaIndex (2,4,5),true,(70337/100000)⟩, ⟨areaIndex (2,3,5),true,(731833/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(129899/1000000)⟩, ⟨areaIndex (2,4,7),true,(4249/31250)⟩, ⟨areaIndex (0,2,7),true,(51893/500000)⟩,
   ⟨areaIndex (2,5,8),false,(589437/1000000)⟩, ⟨areaIndex (2,4,8),false,(431107/1000000)⟩, ⟨areaIndex (0,5,8),true,(148727/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(15147/125000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (3,4,7),true,(1661/15625)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[35, 8, 66],⟨areaIndex (0,3,5),true,(93757/250000)⟩⟩, .regular ⟨.polynomial 29,[67, 16, 62],⟨areaIndex (3,5,9),true,(40859/125000)⟩⟩,
   .regular ⟨.polynomial 30,[97, 75, 26, 6, 51],⟨areaIndex (0,2,7),true,(2749/25000)⟩⟩, .regular ⟨.polynomial 2,[5, 74, 20, 76, 9],⟨areaIndex (2,3,7),true,(150897/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 75, 38, 77, 10],⟨areaIndex (2,4,7),true,(137447/1000000)⟩⟩, .regular ⟨.polynomial 31,[100, 74, 95, 84, 12],⟨areaIndex (0,3,4),true,(39543/250000)⟩⟩,
   .regular ⟨.polynomial 32,[30, 72, 5, 33, 29],⟨areaIndex (0,5,8),true,(5157/31250)⟩⟩, .regular ⟨.polynomial 5,[8, 73, 34, 77, 30],⟨areaIndex (4,5,8),true,(105607/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[81, 26, 79, 90, 35, 89, 61],⟨areaIndex (5,7,8),true,(79287/500000)⟩⟩, .regular ⟨.polynomial 11,[111, 4, 90, 104, 19, 88, 61],⟨areaIndex (0,3,7),true,(14931/125000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 37, 79, 34, 100, 12, 59],⟨areaIndex (0,3,8),true,(3333/20000)⟩⟩, .regular ⟨.polynomial 33,[112, 77, 101, 93, 20, 81, 67],⟨areaIndex (1,4,8),true,(24407/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(24407/250000)⟩, ⟨areaIndex (0,3,8),true,(3333/20000)⟩, ⟨areaIndex (0,3,7),true,(14931/125000)⟩,
   ⟨areaIndex (5,7,8),true,(79287/500000)⟩, ⟨areaIndex (4,5,8),true,(105607/1000000)⟩, ⟨areaIndex (0,5,8),true,(5157/31250)⟩,
   ⟨areaIndex (0,3,4),true,(39543/250000)⟩, ⟨areaIndex (2,4,7),true,(137447/1000000)⟩, ⟨areaIndex (2,3,7),true,(150897/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(2749/25000)⟩, ⟨areaIndex (3,5,9),true,(40859/125000)⟩, ⟨areaIndex (0,3,5),true,(93757/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[107, 78, 102, 14, 12, 82, 68],⟨areaIndex (2,4,8),true,(176277/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 26, 84],⟨areaIndex (0,2,8),true,(163901/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 7, 80],⟨areaIndex (0,3,5),true,(212337/500000)⟩⟩, .regular ⟨.polynomial 17,[5, 102, 18],⟨areaIndex (0,3,9),true,(342347/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[106, 9, 8],⟨areaIndex (0,4,5),true,(363631/1000000)⟩⟩, .regular ⟨.polynomial 19,[36, 98, 13],⟨areaIndex (1,2,3),true,(45377/125000)⟩⟩,
   .regular ⟨.polynomial 20,[91, 89, 9],⟨areaIndex (2,5,8),true,(172287/500000)⟩⟩, .regular ⟨.polynomial 21,[85, 35, 10],⟨areaIndex (3,5,7),true,(383557/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 32, 11],⟨areaIndex (4,5,7),true,(367701/1000000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(363631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[81, 17, 36, 19, 6, 98, 90],⟨areaIndex (3,7,9),true,(211/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[78, 0, 110, 13, 126, 5, 107],⟨areaIndex (1,2,7),true,(62451/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(62451/500000)⟩, ⟨areaIndex (3,7,9),true,(211/1600)⟩, ⟨areaIndex (0,2,5),true,(363631/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(367701/1000000)⟩, ⟨areaIndex (3,5,7),true,(383557/1000000)⟩, ⟨areaIndex (2,5,8),true,(172287/500000)⟩,
   ⟨areaIndex (1,2,3),true,(45377/125000)⟩, ⟨areaIndex (0,4,5),true,(363631/1000000)⟩, ⟨areaIndex (0,3,9),true,(342347/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(212337/500000)⟩, ⟨areaIndex (0,2,8),true,(163901/500000)⟩, ⟨areaIndex (2,4,8),true,(176277/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[78, 16, 17, 114, 126, 107, 106],⟨areaIndex (1,3,8),true,(22081/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[79, 17, 18, 115, 121, 104, 27],⟨areaIndex (2,3,8),true,(116413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[80, 18, 19, 116, 16, 37, 6],⟨areaIndex (3,7,8),true,(35331/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[81, 19, 20, 117, 11, 95, 25],⟨areaIndex (3,8,9),true,(154969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[81, 24, 109, 4, 37, 14, 17],⟨areaIndex (0,7,8),true,(157049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[82, 25, 110, 5, 17, 16, 98],⟨areaIndex (4,7,8),true,(21033/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[53, 96, 11, 4, 133, 132, 130],⟨areaIndex (0,1,8),true,(15341/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[54, 97, 12, 5, 9, 16],⟨areaIndex (0,5,8),true,(198621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[55, 98, 13, 6, 111, 81],⟨areaIndex (2,4,8),false,(411279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[56, 99, 14, 7, 56],⟨areaIndex (2,5,8),false,(290587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[83, 13, 107, 29, 129, 12],⟨areaIndex (0,2,7),true,(2431/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 26, 106, 108, 36, 22],⟨areaIndex (2,4,7),true,(140761/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(140761/1000000)⟩, ⟨areaIndex (0,2,7),true,(2431/20000)⟩, ⟨areaIndex (2,5,8),false,(290587/500000)⟩,
   ⟨areaIndex (2,4,8),false,(411279/1000000)⟩, ⟨areaIndex (0,5,8),true,(198621/1000000)⟩, ⟨areaIndex (0,1,8),true,(15341/125000)⟩,
   ⟨areaIndex (4,7,8),true,(21033/200000)⟩, ⟨areaIndex (0,7,8),true,(157049/1000000)⟩, ⟨areaIndex (3,8,9),true,(154969/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(35331/250000)⟩, ⟨areaIndex (2,3,8),true,(116413/500000)⟩, ⟨areaIndex (1,3,8),true,(22081/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[2, 27, 107, 109, 112, 34, 8],⟨areaIndex (3,7,9),true,(7017/50000)⟩⟩, .regular ⟨.polynomial 25,[108, 10],⟨areaIndex (2,3,5),true,(370587/500000)⟩⟩,
   .regular ⟨.polynomial 26,[109, 8],⟨areaIndex (2,4,5),true,(141003/200000)⟩⟩, .regular ⟨.polynomial 27,[4, 10, 110],⟨areaIndex (0,2,8),true,(371599/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[29, 8, 106],⟨areaIndex (0,3,5),true,(458271/1000000)⟩⟩, .regular ⟨.polynomial 29,[107, 13, 102],⟨areaIndex (3,5,9),true,(340969/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[137, 115, 20, 6, 91],⟨areaIndex (0,2,7),true,(122917/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 114, 17, 116, 9],⟨areaIndex (2,3,7),true,(7793/50000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 115, 31, 117, 10],⟨areaIndex (2,4,7),true,(5641/40000)⟩⟩, .regular ⟨.polynomial 31,[140, 114, 135, 124, 12],⟨areaIndex (0,3,4),true,(82899/500000)⟩⟩,
   .regular ⟨.polynomial 32,[24, 112, 5, 27, 69],⟨areaIndex (0,5,8),true,(26423/125000)⟩⟩, .regular ⟨.polynomial 5,[8, 113, 28, 117, 70],⟨areaIndex (4,5,8),true,(5381/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(5381/50000)⟩, ⟨areaIndex (0,5,8),true,(26423/125000)⟩, ⟨areaIndex (0,3,4),true,(82899/500000)⟩,
   ⟨areaIndex (2,4,7),true,(5641/40000)⟩, ⟨areaIndex (2,3,7),true,(7793/50000)⟩, ⟨areaIndex (0,2,7),true,(122917/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(340969/1000000)⟩, ⟨areaIndex (0,3,5),true,(458271/1000000)⟩, ⟨areaIndex (0,2,8),true,(371599/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(141003/200000)⟩, ⟨areaIndex (2,3,5),true,(370587/500000)⟩, ⟨areaIndex (3,7,9),true,(7017/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[10, 138, 114, 143, 29, 2, 102],⟨areaIndex (2,3,8),true,(47231/200000)⟩⟩, .regular ⟨.polynomial 10,[122, 24, 120, 131, 30, 130, 102],⟨areaIndex (5,7,8),true,(80499/500000)⟩⟩,
   .regular ⟨.polynomial 11,[152, 5, 131, 145, 60, 129, 102],⟨areaIndex (0,3,7),true,(120237/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 32, 120, 29, 141, 13, 100],⟨areaIndex (0,3,8),true,(22669/125000)⟩⟩,
   .regular ⟨.polynomial 13,[147, 118, 142, 14, 12, 122, 108],⟨areaIndex (2,4,8),true,(11409/62500)⟩⟩, .regular ⟨.polynomial 14,[155, 5, 135, 143, 153, 122, 109],⟨areaIndex (1,4,8),true,(48987/500000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 25, 125],⟨areaIndex (0,2,8),true,(186483/500000)⟩⟩, .regular ⟨.polynomial 16,[3, 8, 121],⟨areaIndex (0,3,5),true,(60717/125000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 143, 19],⟨areaIndex (0,3,9),true,(353577/1000000)⟩⟩, .regular ⟨.polynomial 18,[147, 10, 9],⟨areaIndex (0,4,5),true,(103001/250000)⟩⟩,
   .regular ⟨.polynomial 19,[34, 139, 14],⟨areaIndex (1,2,3),true,(186881/500000)⟩⟩, .regular ⟨.polynomial 36,[82, 10, 125],⟨areaIndex (2,5,8),false,(115569/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(115569/200000)⟩, ⟨areaIndex (1,2,3),true,(186881/500000)⟩, ⟨areaIndex (0,4,5),true,(103001/250000)⟩,
   ⟨areaIndex (0,3,9),true,(353577/1000000)⟩, ⟨areaIndex (0,3,5),true,(60717/125000)⟩, ⟨areaIndex (0,2,8),true,(186483/500000)⟩,
   ⟨areaIndex (1,4,8),true,(48987/500000)⟩, ⟨areaIndex (2,4,8),true,(11409/62500)⟩, ⟨areaIndex (0,3,8),true,(22669/125000)⟩,
   ⟨areaIndex (0,3,7),true,(120237/1000000)⟩, ⟨areaIndex (5,7,8),true,(80499/500000)⟩, ⟨areaIndex (2,3,8),true,(47231/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[133, 131, 10],⟨areaIndex (2,5,8),true,(173499/500000)⟩⟩, .regular ⟨.polynomial 21,[127, 34, 11],⟨areaIndex (3,5,7),true,(197661/500000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 32, 12],⟨areaIndex (4,5,7),true,(373783/1000000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (0,2,5),true,(103001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[121, 135, 35, 21, 18, 143, 133],⟨areaIndex (3,4,7),true,(107423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[120, 28, 152, 14, 168, 6, 149],⟨areaIndex (1,2,7),true,(126171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[120, 18, 19, 156, 168, 149, 148],⟨areaIndex (1,3,8),true,(220831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[121, 19, 20, 157, 16, 2, 5],⟨areaIndex (3,7,8),true,(143707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[122, 20, 21, 158, 11, 136, 26],⟨areaIndex (3,8,9),true,(158863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[122, 25, 150, 3, 38, 14, 17],⟨areaIndex (0,7,8),true,(166919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[123, 26, 151, 4, 16, 17, 139],⟨areaIndex (4,7,8),true,(26529/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[94, 137, 10, 22, 174, 173, 171],⟨areaIndex (0,1,8),true,(122937/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(122937/1000000)⟩, ⟨areaIndex (4,7,8),true,(26529/250000)⟩, ⟨areaIndex (0,7,8),true,(166919/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(158863/1000000)⟩, ⟨areaIndex (3,7,8),true,(143707/1000000)⟩, ⟨areaIndex (1,3,8),true,(220831/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(126171/1000000)⟩, ⟨areaIndex (3,4,7),true,(107423/1000000)⟩, ⟨areaIndex (0,2,5),true,(103001/250000)⟩,
   ⟨areaIndex (4,5,7),true,(373783/1000000)⟩, ⟨areaIndex (3,5,7),true,(197661/500000)⟩, ⟨areaIndex (2,5,8),true,(173499/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[95, 138, 11, 23, 8, 16],⟨areaIndex (0,5,8),true,(57019/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[96, 139, 12, 24, 152, 122],⟨areaIndex (2,4,8),false,(408607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[123, 11, 147, 29, 169, 10],⟨areaIndex (0,2,7),true,(32691/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 25, 146, 148, 36, 22],⟨areaIndex (2,4,7),true,(71423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 26, 147, 149, 152, 34, 7],⟨areaIndex (3,7,9),true,(143509/1000000)⟩⟩, .regular ⟨.polynomial 25,[148, 9],⟨areaIndex (2,3,5),true,(743557/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[149, 7],⟨areaIndex (2,4,5),true,(352983/500000)⟩⟩, .regular ⟨.polynomial 27,[4, 9, 150],⟨areaIndex (0,2,8),true,(390683/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[28, 7, 146],⟨areaIndex (0,3,5),true,(125607/250000)⟩⟩, .regular ⟨.polynomial 29,[147, 12, 142],⟨areaIndex (3,5,9),true,(344863/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[177, 155, 18, 6, 131],⟨areaIndex (0,2,7),true,(26323/200000)⟩⟩, .regular ⟨.polynomial 2,[5, 154, 34, 156, 23],⟨areaIndex (2,3,7),true,(157677/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(157677/1000000)⟩, ⟨areaIndex (0,2,7),true,(26323/200000)⟩, ⟨areaIndex (3,5,9),true,(344863/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(125607/250000)⟩, ⟨areaIndex (0,2,8),true,(390683/1000000)⟩, ⟨areaIndex (2,4,5),true,(352983/500000)⟩,
   ⟨areaIndex (2,3,5),true,(743557/1000000)⟩, ⟨areaIndex (3,7,9),true,(143509/1000000)⟩, ⟨areaIndex (2,4,7),true,(71423/500000)⟩,
   ⟨areaIndex (0,2,7),true,(32691/250000)⟩, ⟨areaIndex (2,4,8),false,(408607/1000000)⟩, ⟨areaIndex (0,5,8),true,(57019/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 3,[5, 155, 31, 157, 24],⟨areaIndex (2,4,7),true,(142999/1000000)⟩⟩, .regular ⟨.polynomial 31,[180, 154, 175, 164, 11],⟨areaIndex (0,3,4),true,(83441/500000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 152, 5, 25, 109],⟨areaIndex (0,5,8),true,(117231/500000)⟩⟩, .regular ⟨.polynomial 5,[8, 153, 26, 157, 110],⟨areaIndex (4,5,8),true,(53983/500000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 178, 154, 183, 27, 2, 142],⟨areaIndex (2,3,8),true,(237443/1000000)⟩⟩, .regular ⟨.polynomial 10,[162, 22, 160, 171, 28, 170, 142],⟨areaIndex (5,7,8),true,(6453/40000)⟩⟩,
   .regular ⟨.polynomial 11,[192, 5, 171, 185, 100, 169, 142],⟨areaIndex (0,3,7),true,(120673/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 30, 160, 27, 181, 13, 140],⟨areaIndex (0,3,8),true,(187589/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[187, 158, 182, 14, 12, 162, 148],⟨areaIndex (2,4,8),true,(46203/250000)⟩⟩, .regular ⟨.polynomial 14,[195, 5, 175, 183, 193, 162, 149],⟨areaIndex (1,4,8),true,(98041/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 24, 165],⟨areaIndex (0,2,8),true,(195767/500000)⟩⟩, .regular ⟨.polynomial 16,[3, 8, 161],⟨areaIndex (0,3,5),true,(515051/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(515051/1000000)⟩, ⟨areaIndex (0,2,8),true,(195767/500000)⟩, ⟨areaIndex (1,4,8),true,(98041/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(46203/250000)⟩, ⟨areaIndex (0,3,8),true,(187589/1000000)⟩, ⟨areaIndex (0,3,7),true,(120673/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(6453/40000)⟩, ⟨areaIndex (2,3,8),true,(237443/1000000)⟩, ⟨areaIndex (4,5,8),true,(53983/500000)⟩,
   ⟨areaIndex (0,5,8),true,(117231/500000)⟩, ⟨areaIndex (0,3,4),true,(83441/500000)⟩, ⟨areaIndex (2,4,7),true,(142999/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 17,[5, 183, 19],⟨areaIndex (0,3,9),true,(178591/500000)⟩⟩, .regular ⟨.polynomial 18,[187, 10, 9],⟨areaIndex (0,4,5),true,(108857/250000)⟩⟩,
   .regular ⟨.polynomial 19,[32, 179, 14],⟨areaIndex (1,2,3),true,(23553/62500)⟩⟩, .regular ⟨.polynomial 20,[172, 170, 9],⟨areaIndex (2,5,8),true,(13893/40000)⟩⟩,
   .regular ⟨.polynomial 21,[166, 32, 10],⟨areaIndex (3,5,7),true,(24877/62500)⟩⟩, .regular ⟨.polynomial 22,[13, 30, 11],⟨areaIndex (4,5,7),true,(375407/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(108857/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[160, 174, 33, 20, 17, 182, 172],⟨areaIndex (3,4,7),true,(21579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[160, 170, 17, 12, 1, 127],⟨areaIndex (2,5,8),false,(285919/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[160, 28, 192, 14, 208, 6, 189],⟨areaIndex (1,2,7),true,(15817/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[160, 18, 19, 196, 208, 189, 188],⟨areaIndex (1,3,8),true,(44167/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[161, 19, 20, 197, 16, 3, 6],⟨areaIndex (3,7,8),true,(2257/15625)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(2257/15625)⟩, ⟨areaIndex (1,3,8),true,(44167/200000)⟩, ⟨areaIndex (1,2,7),true,(15817/125000)⟩,
   ⟨areaIndex (2,5,8),false,(285919/500000)⟩, ⟨areaIndex (3,4,7),true,(21579/200000)⟩, ⟨areaIndex (0,2,5),true,(108857/250000)⟩,
   ⟨areaIndex (4,5,7),true,(375407/1000000)⟩, ⟨areaIndex (3,5,7),true,(24877/62500)⟩, ⟨areaIndex (2,5,8),true,(13893/40000)⟩,
   ⟨areaIndex (1,2,3),true,(23553/62500)⟩, ⟨areaIndex (0,4,5),true,(108857/250000)⟩, ⟨areaIndex (0,3,9),true,(178591/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[162, 20, 21, 198, 11, 176, 26],⟨areaIndex (3,8,9),true,(39987/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[162, 25, 190, 3, 37, 14, 17],⟨areaIndex (0,7,8),true,(85359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[163, 26, 191, 4, 16, 17, 179],⟨areaIndex (4,7,8),true,(6653/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[134, 177, 11, 22, 214, 213, 211],⟨areaIndex (0,1,8),true,(24593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[135, 178, 12, 23, 9, 16],⟨areaIndex (0,5,8),true,(241879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[136, 179, 13, 24, 192, 162],⟨areaIndex (2,4,8),false,(204123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[163, 12, 187, 29, 209, 11],⟨areaIndex (0,2,7),true,(67743/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 25, 186, 188, 36, 22],⟨areaIndex (2,4,7),true,(14487/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 26, 187, 189, 192, 34, 7],⟨areaIndex (3,7,9),true,(144849/1000000)⟩⟩, .regular ⟨.polynomial 25,[188, 9],⟨areaIndex (2,3,5),true,(372149/500000)⟩⟩,
   .regular ⟨.polynomial 26,[189, 7],⟨areaIndex (2,4,5),true,(353149/500000)⟩⟩, .regular ⟨.polynomial 27,[4, 9, 190],⟨areaIndex (0,2,8),true,(99801/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(99801/250000)⟩, ⟨areaIndex (2,4,5),true,(353149/500000)⟩, ⟨areaIndex (2,3,5),true,(372149/500000)⟩,
   ⟨areaIndex (3,7,9),true,(144849/1000000)⟩, ⟨areaIndex (2,4,7),true,(14487/100000)⟩, ⟨areaIndex (0,2,7),true,(67743/500000)⟩,
   ⟨areaIndex (2,4,8),false,(204123/500000)⟩, ⟨areaIndex (0,5,8),true,(241879/1000000)⟩, ⟨areaIndex (0,1,8),true,(24593/200000)⟩,
   ⟨areaIndex (4,7,8),true,(6653/62500)⟩, ⟨areaIndex (0,7,8),true,(85359/500000)⟩, ⟨areaIndex (3,8,9),true,(39987/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[28, 7, 186],⟨areaIndex (0,3,5),true,(130617/250000)⟩⟩, .regular ⟨.polynomial 29,[187, 12, 182],⟨areaIndex (3,5,9),true,(86487/250000)⟩⟩,
   .regular ⟨.polynomial 30,[217, 195, 19, 6, 171],⟨areaIndex (0,2,7),true,(13641/100000)⟩⟩, .regular ⟨.polynomial 2,[5, 194, 34, 196, 18],⟨areaIndex (2,3,7),true,(159663/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 195, 31, 197, 19],⟨areaIndex (2,4,7),true,(36231/250000)⟩⟩, .regular ⟨.polynomial 31,[220, 194, 215, 204, 11],⟨areaIndex (0,3,4),true,(16703/100000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 192, 5, 26, 149],⟨areaIndex (0,5,8),true,(244719/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 193, 27, 197, 150],⟨areaIndex (4,5,8),true,(54017/500000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 218, 194, 223, 28, 2, 182],⟨areaIndex (2,3,8),true,(237669/1000000)⟩⟩, .regular ⟨.polynomial 10,[202, 22, 200, 211, 29, 210, 182],⟨areaIndex (5,7,8),true,(16137/100000)⟩⟩,
   .regular ⟨.polynomial 11,[232, 5, 211, 225, 140, 209, 182],⟨areaIndex (0,3,7),true,(60549/500000)⟩⟩, .regular ⟨.polynomial 12,[5, 31, 200, 28, 221, 13, 180],⟨areaIndex (0,3,8),true,(190259/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(190259/1000000)⟩, ⟨areaIndex (0,3,7),true,(60549/500000)⟩, ⟨areaIndex (5,7,8),true,(16137/100000)⟩,
   ⟨areaIndex (2,3,8),true,(237669/1000000)⟩, ⟨areaIndex (4,5,8),true,(54017/500000)⟩, ⟨areaIndex (0,5,8),true,(244719/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(16703/100000)⟩, ⟨areaIndex (2,4,7),true,(36231/250000)⟩, ⟨areaIndex (2,3,7),true,(159663/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(13641/100000)⟩, ⟨areaIndex (3,5,9),true,(86487/250000)⟩, ⟨areaIndex (0,3,5),true,(130617/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 13,[227, 198, 222, 14, 12, 202, 188],⟨areaIndex (2,4,8),true,(185791/1000000)⟩⟩, .regular ⟨.polynomial 14,[235, 5, 215, 223, 233, 202, 189],⟨areaIndex (1,4,8),true,(19611/200000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 24, 205],⟨areaIndex (0,2,8),true,(6252/15625)⟩⟩, .regular ⟨.polynomial 16,[3, 8, 201],⟨areaIndex (0,3,5),true,(263989/500000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 223, 19],⟨areaIndex (0,3,9),true,(358947/1000000)⟩⟩, .regular ⟨.polynomial 18,[227, 10, 9],⟨areaIndex (0,4,5),true,(445753/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[32, 219, 14],⟨areaIndex (1,2,3),true,(379199/1000000)⟩⟩, .regular ⟨.polynomial 20,[212, 210, 9],⟨areaIndex (2,5,8),true,(34737/100000)⟩⟩,
   .regular ⟨.polynomial 21,[206, 32, 10],⟨areaIndex (3,5,7),true,(199409/500000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(445753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[199, 213, 32, 19, 16, 221, 211],⟨areaIndex (3,4,7),true,(108043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[199, 209, 16, 11, 1, 166],⟨areaIndex (2,5,8),false,(113599/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(113599/200000)⟩, ⟨areaIndex (3,4,7),true,(108043/1000000)⟩, ⟨areaIndex (0,2,5),true,(445753/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(199409/500000)⟩, ⟨areaIndex (2,5,8),true,(34737/100000)⟩, ⟨areaIndex (1,2,3),true,(379199/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(445753/1000000)⟩, ⟨areaIndex (0,3,9),true,(358947/1000000)⟩, ⟨areaIndex (0,3,5),true,(263989/500000)⟩,
   ⟨areaIndex (0,2,8),true,(6252/15625)⟩, ⟨areaIndex (1,4,8),true,(19611/200000)⟩, ⟨areaIndex (2,4,8),true,(185791/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[199, 27, 231, 13, 247, 5, 228],⟨areaIndex (1,2,7),true,(63407/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[199, 17, 18, 235, 204, 203],⟨areaIndex (0,2,8),false,(149233/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[200, 18, 19, 236, 248, 229, 228],⟨areaIndex (1,3,8),true,(55209/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[201, 19, 20, 237, 16, 4, 6],⟨areaIndex (3,7,8),true,(18089/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[202, 20, 21, 238, 11, 216, 26],⟨areaIndex (3,8,9),true,(160347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[202, 25, 230, 4, 37, 14, 17],⟨areaIndex (0,7,8),true,(172403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[203, 26, 231, 5, 16, 17, 219],⟨areaIndex (4,7,8),true,(106597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[174, 217, 11, 22, 254, 253, 251],⟨areaIndex (0,1,8),true,(122969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[175, 218, 12, 23, 10, 16],⟨areaIndex (0,5,8),true,(123957/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[176, 219, 13, 24, 232, 202],⟨areaIndex (2,4,8),false,(102049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[10, 24, 225, 227, 12, 19],⟨areaIndex (0,2,7),true,(138499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 25, 226, 228, 231, 33, 6],⟨areaIndex (3,7,9),true,(145443/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(145443/1000000)⟩, ⟨areaIndex (0,2,7),true,(138499/1000000)⟩, ⟨areaIndex (2,4,8),false,(102049/250000)⟩,
   ⟨areaIndex (0,5,8),true,(123957/500000)⟩, ⟨areaIndex (0,1,8),true,(122969/1000000)⟩, ⟨areaIndex (4,7,8),true,(106597/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(172403/1000000)⟩, ⟨areaIndex (3,8,9),true,(160347/1000000)⟩, ⟨areaIndex (3,7,8),true,(18089/125000)⟩,
   ⟨areaIndex (1,3,8),true,(55209/250000)⟩, ⟨areaIndex (0,2,8),false,(149233/200000)⟩, ⟨areaIndex (1,2,7),true,(63407/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[227, 8],⟨areaIndex (2,3,5),true,(372281/500000)⟩⟩, .regular ⟨.polynomial 26,[228, 6],⟨areaIndex (2,4,5),true,(706447/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 8, 229],⟨areaIndex (0,2,8),true,(201951/500000)⟩⟩, .regular ⟨.polynomial 28,[27, 6, 225],⟨areaIndex (0,3,5),true,(531173/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[226, 11, 221],⟨areaIndex (3,5,9),true,(346347/1000000)⟩⟩, .regular ⟨.polynomial 37,[19, 232, 2, 234, 17],⟨areaIndex (0,2,7),true,(139117/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 233, 33, 235, 18],⟨areaIndex (2,3,7),true,(20103/125000)⟩⟩, .regular ⟨.polynomial 3,[5, 234, 30, 236, 19],⟨areaIndex (2,4,7),true,(146089/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[259, 233, 254, 243, 10],⟨areaIndex (0,3,4),true,(3341/20000)⟩⟩, .regular ⟨.polynomial 32,[23, 231, 5, 25, 188],⟨areaIndex (0,5,8),true,(124569/500000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 232, 26, 236, 189],⟨areaIndex (4,5,8),true,(54027/500000)⟩⟩, .regular ⟨.polynomial 35,[10, 257, 233, 262, 27, 2, 221],⟨areaIndex (2,3,8),true,(237719/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(237719/1000000)⟩, ⟨areaIndex (4,5,8),true,(54027/500000)⟩, ⟨areaIndex (0,5,8),true,(124569/500000)⟩,
   ⟨areaIndex (0,3,4),true,(3341/20000)⟩, ⟨areaIndex (2,4,7),true,(146089/1000000)⟩, ⟨areaIndex (2,3,7),true,(20103/125000)⟩,
   ⟨areaIndex (0,2,7),true,(139117/1000000)⟩, ⟨areaIndex (3,5,9),true,(346347/1000000)⟩, ⟨areaIndex (0,3,5),true,(531173/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(201951/500000)⟩, ⟨areaIndex (2,4,5),true,(706447/1000000)⟩, ⟨areaIndex (2,3,5),true,(372281/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 10,[241, 21, 239, 250, 28, 249, 221],⟨areaIndex (5,7,8),true,(5043/31250)⟩⟩, .regular ⟨.polynomial 11,[271, 5, 250, 264, 179, 248, 221],⟨areaIndex (0,3,7),true,(24271/200000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 30, 239, 28, 260, 13, 219],⟨areaIndex (0,3,8),true,(5981/31250)⟩⟩, .regular ⟨.polynomial 13,[266, 237, 261, 14, 12, 241, 227],⟨areaIndex (2,4,8),true,(37263/200000)⟩⟩,
   .regular ⟨.polynomial 14,[274, 5, 254, 262, 272, 241, 228],⟨areaIndex (1,4,8),true,(98059/1000000)⟩⟩, .regular ⟨.polynomial 34,[11, 23, 244],⟨areaIndex (0,2,8),true,(10113/25000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 8, 240],⟨areaIndex (0,3,5),true,(53353/100000)⟩⟩, .regular ⟨.polynomial 17,[5, 262, 19],⟨areaIndex (0,3,9),true,(179899/500000)⟩⟩,
   .regular ⟨.polynomial 18,[266, 10, 9],⟨areaIndex (0,4,5),true,(28137/62500)⟩⟩, .regular ⟨.polynomial 19,[32, 258, 14],⟨areaIndex (1,2,3),true,(190319/500000)⟩⟩,
   .regular ⟨.polynomial 20,[251, 249, 9],⟨areaIndex (2,5,8),true,(21711/62500)⟩⟩, .regular ⟨.polynomial 21,[245, 31, 10],⟨areaIndex (3,5,7),true,(24943/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(24943/62500)⟩, ⟨areaIndex (2,5,8),true,(21711/62500)⟩, ⟨areaIndex (1,2,3),true,(190319/500000)⟩,
   ⟨areaIndex (0,4,5),true,(28137/62500)⟩, ⟨areaIndex (0,3,9),true,(179899/500000)⟩, ⟨areaIndex (0,3,5),true,(53353/100000)⟩,
   ⟨areaIndex (0,2,8),true,(10113/25000)⟩, ⟨areaIndex (1,4,8),true,(98059/1000000)⟩, ⟨areaIndex (2,4,8),true,(37263/200000)⟩,
   ⟨areaIndex (0,3,8),true,(5981/31250)⟩, ⟨areaIndex (0,3,7),true,(24271/200000)⟩, ⟨areaIndex (5,7,8),true,(5043/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(28137/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[35, 252, 31, 19, 16, 260, 250],⟨areaIndex (3,4,7),true,(108103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[238, 248, 16, 11, 1, 205],⟨areaIndex (2,5,8),false,(566359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[238, 27, 270, 13, 286, 5, 267],⟨areaIndex (1,2,7),true,(15873/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[238, 17, 18, 274, 243, 242],⟨areaIndex (0,2,8),false,(746143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[239, 18, 19, 275, 15, 3, 5],⟨areaIndex (3,7,8),true,(5793/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[240, 19, 20, 276, 10, 254, 25],⟨areaIndex (3,8,9),true,(4013/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[240, 24, 268, 3, 35, 13, 16],⟨areaIndex (0,7,8),true,(86609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[241, 25, 269, 4, 15, 16, 257],⟨areaIndex (4,7,8),true,(106677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[212, 255, 10, 21, 8, 14],⟨areaIndex (0,5,8),true,(250499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[213, 256, 11, 22, 269, 239],⟨areaIndex (2,4,8),false,(40819/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 22, 262, 264, 10, 17],⟨areaIndex (0,2,7),true,(140349/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(140349/1000000)⟩, ⟨areaIndex (2,4,8),false,(40819/100000)⟩, ⟨areaIndex (0,5,8),true,(250499/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(106677/1000000)⟩, ⟨areaIndex (0,7,8),true,(86609/500000)⟩, ⟨areaIndex (3,8,9),true,(4013/25000)⟩,
   ⟨areaIndex (3,7,8),true,(5793/40000)⟩, ⟨areaIndex (0,2,8),false,(746143/1000000)⟩, ⟨areaIndex (1,2,7),true,(15873/125000)⟩,
   ⟨areaIndex (2,5,8),false,(566359/1000000)⟩, ⟨areaIndex (3,4,7),true,(108103/1000000)⟩, ⟨areaIndex (0,2,5),true,(28137/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 23, 263, 265, 268, 31, 5],⟨areaIndex (3,7,9),true,(18211/125000)⟩⟩, .regular ⟨.polynomial 25,[264, 7],⟨areaIndex (2,3,5),true,(29787/40000)⟩⟩,
   .regular ⟨.polynomial 26,[265, 5],⟨areaIndex (2,4,5),true,(706527/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 7, 266],⟨areaIndex (0,2,8),true,(406567/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[25, 6, 262],⟨areaIndex (0,3,5),true,(534891/1000000)⟩⟩, .regular ⟨.polynomial 29,[263, 10, 258],⟨areaIndex (3,5,9),true,(8663/25000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 269, 2, 271, 15],⟨areaIndex (0,2,7),true,(28137/200000)⟩⟩, .regular ⟨.polynomial 2,[5, 270, 31, 272, 16],⟨areaIndex (2,3,7),true,(32263/200000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 271, 28, 273, 17],⟨areaIndex (2,4,7),true,(14661/100000)⟩⟩, .regular ⟨.polynomial 31,[296, 270, 291, 280, 10],⟨areaIndex (0,3,4),true,(167053/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 268, 5, 23, 225],⟨areaIndex (0,5,8),true,(251021/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 269, 24, 273, 226],⟨areaIndex (4,5,8),true,(54031/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(54031/500000)⟩, ⟨areaIndex (0,5,8),true,(251021/1000000)⟩, ⟨areaIndex (0,3,4),true,(167053/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(14661/100000)⟩, ⟨areaIndex (2,3,7),true,(32263/200000)⟩, ⟨areaIndex (0,2,7),true,(28137/200000)⟩,
   ⟨areaIndex (3,5,9),true,(8663/25000)⟩, ⟨areaIndex (0,3,5),true,(534891/1000000)⟩, ⟨areaIndex (0,2,8),true,(406567/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(706527/1000000)⟩, ⟨areaIndex (2,3,5),true,(29787/40000)⟩, ⟨areaIndex (3,7,9),true,(18211/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 35,[10, 294, 270, 299, 25, 2, 258],⟨areaIndex (2,3,8),true,(47547/200000)⟩⟩, .regular ⟨.polynomial 10,[278, 58, 276, 287, 26, 286, 258],⟨areaIndex (5,7,8),true,(161377/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[308, 5, 287, 301, 216, 285, 258],⟨areaIndex (0,3,7),true,(12147/100000)⟩⟩, .regular ⟨.polynomial 12,[5, 28, 276, 26, 297, 13, 256],⟨areaIndex (0,3,8),true,(307/1600)⟩⟩,
   .regular ⟨.polynomial 13,[303, 274, 298, 14, 12, 278, 264],⟨areaIndex (2,4,8),true,(186609/1000000)⟩⟩, .regular ⟨.polynomial 14,[311, 5, 291, 299, 309, 278, 265],⟨areaIndex (1,4,8),true,(4903/50000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 22, 281],⟨areaIndex (0,2,8),true,(406903/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 8, 277],⟨areaIndex (0,3,5),true,(66987/125000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 299, 19],⟨areaIndex (0,3,9),true,(180079/500000)⟩⟩, .regular ⟨.polynomial 18,[303, 10, 9],⟨areaIndex (0,4,5),true,(452083/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[30, 295, 14],⟨areaIndex (1,2,3),true,(381299/1000000)⟩⟩, .regular ⟨.polynomial 20,[288, 286, 9],⟨areaIndex (2,5,8),true,(347377/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(347377/1000000)⟩, ⟨areaIndex (1,2,3),true,(381299/1000000)⟩, ⟨areaIndex (0,4,5),true,(452083/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(180079/500000)⟩, ⟨areaIndex (0,3,5),true,(66987/125000)⟩, ⟨areaIndex (0,2,8),true,(406903/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(4903/50000)⟩, ⟨areaIndex (2,4,8),true,(186609/1000000)⟩, ⟨areaIndex (0,3,8),true,(307/1600)⟩,
   ⟨areaIndex (0,3,7),true,(12147/100000)⟩, ⟨areaIndex (5,7,8),true,(161377/1000000)⟩, ⟨areaIndex (2,3,8),true,(47547/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 21,[282, 30, 10],⟨areaIndex (3,5,7),true,(199601/500000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(452083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[33, 289, 30, 19, 16, 297, 287],⟨areaIndex (3,4,7),true,(27033/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[275, 285, 16, 11, 1, 242],⟨areaIndex (2,5,8),false,(565661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[275, 27, 307, 13, 323, 5, 304],⟨areaIndex (1,2,7),true,(63531/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[275, 17, 18, 311, 280, 279],⟨areaIndex (0,2,8),false,(373067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[276, 18, 19, 312, 15, 3, 5],⟨areaIndex (3,7,8),true,(144877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[277, 19, 20, 313, 10, 291, 25],⟨areaIndex (3,8,9),true,(80297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[277, 24, 305, 3, 72, 13, 16],⟨areaIndex (0,7,8),true,(173633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[278, 25, 306, 4, 15, 16, 294],⟨areaIndex (4,7,8),true,(667/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[249, 292, 10, 21, 329, 328, 326],⟨areaIndex (0,1,8),true,(12297/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[250, 293, 11, 22, 9, 15],⟨areaIndex (0,5,8),true,(629/2500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(629/2500)⟩, ⟨areaIndex (0,1,8),true,(12297/100000)⟩, ⟨areaIndex (4,7,8),true,(667/6250)⟩,
   ⟨areaIndex (0,7,8),true,(173633/1000000)⟩, ⟨areaIndex (3,8,9),true,(80297/500000)⟩, ⟨areaIndex (3,7,8),true,(144877/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(373067/500000)⟩, ⟨areaIndex (1,2,7),true,(63531/500000)⟩, ⟨areaIndex (2,5,8),false,(565661/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(27033/250000)⟩, ⟨areaIndex (0,2,5),true,(452083/1000000)⟩, ⟨areaIndex (3,5,7),true,(199601/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 22, 299, 301, 10, 17],⟨areaIndex (0,2,7),true,(5649/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 23, 300, 302, 305, 31, 5],⟨areaIndex (3,7,9),true,(72897/500000)⟩⟩,
   .regular ⟨.polynomial 25,[301, 7],⟨areaIndex (2,3,5),true,(744727/1000000)⟩⟩, .regular ⟨.polynomial 26,[302, 5],⟨areaIndex (2,4,5),true,(70657/100000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 7, 303],⟨areaIndex (0,2,8),true,(203929/500000)⟩⟩, .regular ⟨.polynomial 28,[25, 5, 299],⟨areaIndex (0,3,5),true,(21459/40000)⟩⟩,
   .regular ⟨.polynomial 38,[300, 11, 28],⟨areaIndex (3,5,7),true,(199627/500000)⟩⟩, .regular ⟨.polynomial 29,[301, 11, 296],⟨areaIndex (3,5,9),true,(173297/500000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 307, 3, 309, 16],⟨areaIndex (0,2,7),true,(70691/500000)⟩⟩, .regular ⟨.polynomial 2,[6, 308, 32, 310, 17],⟨areaIndex (2,3,7),true,(80763/500000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 309, 29, 311, 18],⟨areaIndex (2,4,7),true,(146847/1000000)⟩⟩, .regular ⟨.polynomial 32,[21, 305, 5, 23, 262],⟨areaIndex (0,5,8),true,(125911/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(125911/500000)⟩, ⟨areaIndex (2,4,7),true,(146847/1000000)⟩, ⟨areaIndex (2,3,7),true,(80763/500000)⟩,
   ⟨areaIndex (0,2,7),true,(70691/500000)⟩, ⟨areaIndex (3,5,9),true,(173297/500000)⟩, ⟨areaIndex (3,5,7),true,(199627/500000)⟩,
   ⟨areaIndex (0,3,5),true,(21459/40000)⟩, ⟨areaIndex (0,2,8),true,(203929/500000)⟩, ⟨areaIndex (2,4,5),true,(70657/100000)⟩,
   ⟨areaIndex (2,3,5),true,(744727/1000000)⟩, ⟨areaIndex (3,7,9),true,(72897/500000)⟩, ⟨areaIndex (0,2,7),true,(5649/40000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 5,[8, 306, 24, 310, 263],⟨areaIndex (4,5,8),true,(108067/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 331, 307, 336, 25, 39, 295],⟨areaIndex (2,3,8),true,(118871/500000)⟩⟩,
   .regular ⟨.polynomial 11,[344, 3, 323, 337, 252, 321, 294],⟨areaIndex (0,3,7),true,(60761/500000)⟩⟩, .regular ⟨.polynomial 12,[41, 27, 312, 25, 333, 12, 292],⟨areaIndex (0,3,8),true,(2401/12500)⟩⟩,
   .regular ⟨.polynomial 13,[339, 310, 334, 13, 11, 314, 300],⟨areaIndex (2,4,8),true,(186751/1000000)⟩⟩, .regular ⟨.polynomial 14,[347, 4, 327, 335, 345, 314, 301],⟨areaIndex (1,4,8),true,(98061/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 21, 317],⟨areaIndex (0,2,8),true,(81603/200000)⟩⟩, .regular ⟨.polynomial 16,[3, 7, 313],⟨areaIndex (0,3,5),true,(268451/500000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 335, 18],⟨areaIndex (0,3,9),true,(90079/250000)⟩⟩, .regular ⟨.polynomial 18,[339, 9, 8],⟨areaIndex (0,4,5),true,(452889/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[29, 331, 12],⟨areaIndex (1,2,3),true,(95397/250000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (0,2,5),true,(452889/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(452889/1000000)⟩, ⟨areaIndex (1,2,3),true,(95397/250000)⟩, ⟨areaIndex (0,4,5),true,(452889/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(90079/250000)⟩, ⟨areaIndex (0,3,5),true,(268451/500000)⟩, ⟨areaIndex (0,2,8),true,(81603/200000)⟩,
   ⟨areaIndex (1,4,8),true,(98061/1000000)⟩, ⟨areaIndex (2,4,8),true,(186751/1000000)⟩, ⟨areaIndex (0,3,8),true,(2401/12500)⟩,
   ⟨areaIndex (0,3,7),true,(60761/500000)⟩, ⟨areaIndex (2,3,8),true,(118871/500000)⟩, ⟨areaIndex (4,5,8),true,(108067/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[30, 323, 27, 15, 50, 331, 321],⟨areaIndex (3,4,7),true,(54073/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[309, 319, 13, 9, 1, 276],⟨areaIndex (2,5,8),false,(113073/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[309, 24, 341, 11, 357, 3, 338],⟨areaIndex (1,2,7),true,(15887/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[309, 14, 15, 345, 314, 313],⟨areaIndex (0,2,8),false,(46633/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[310, 15, 16, 346, 13, 3, 21],⟨areaIndex (3,7,8),true,(144901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[311, 16, 17, 347, 8, 325, 21],⟨areaIndex (3,8,9),true,(80313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[311, 20, 339, 3, 31, 11, 14],⟨areaIndex (0,7,8),true,(2716/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[312, 21, 340, 4, 13, 14, 328],⟨areaIndex (4,7,8),true,(106741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[283, 326, 44, 18, 8, 12],⟨areaIndex (0,5,8),true,(63017/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 55, 332, 334, 9, 14],⟨areaIndex (0,2,7),true,(70807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 56, 333, 335, 338, 26, 4],⟨areaIndex (3,7,9),true,(145839/1000000)⟩⟩, .regular ⟨.polynomial 25,[334, 6],⟨areaIndex (2,3,5),true,(744751/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(744751/1000000)⟩, ⟨areaIndex (3,7,9),true,(145839/1000000)⟩, ⟨areaIndex (0,2,7),true,(70807/500000)⟩,
   ⟨areaIndex (0,5,8),true,(63017/250000)⟩, ⟨areaIndex (4,7,8),true,(106741/1000000)⟩, ⟨areaIndex (0,7,8),true,(2716/15625)⟩,
   ⟨areaIndex (3,8,9),true,(80313/500000)⟩, ⟨areaIndex (3,7,8),true,(144901/1000000)⟩, ⟨areaIndex (0,2,8),false,(46633/62500)⟩,
   ⟨areaIndex (1,2,7),true,(15887/125000)⟩, ⟨areaIndex (2,5,8),false,(113073/200000)⟩, ⟨areaIndex (3,4,7),true,(54073/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[335, 4],⟨areaIndex (2,4,5),true,(706591/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 6, 336],⟨areaIndex (0,2,8),true,(204219/500000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 5, 332],⟨areaIndex (0,3,5),true,(134287/250000)⟩⟩, .regular ⟨.polynomial 38,[333, 10, 61],⟨areaIndex (3,5,7),true,(199639/500000)⟩⟩,
   .regular ⟨.polynomial 29,[334, 10, 329],⟨areaIndex (3,5,9),true,(173313/500000)⟩⟩, .regular ⟨.polynomial 37,[17, 340, 3, 342, 15],⟨areaIndex (0,2,7),true,(35421/250000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 341, 28, 343, 16],⟨areaIndex (2,3,7),true,(32323/200000)⟩⟩, .regular ⟨.polynomial 3,[6, 342, 26, 344, 17],⟨areaIndex (2,4,7),true,(2939/20000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 338, 5, 56, 295],⟨areaIndex (0,5,8),true,(126081/500000)⟩⟩, .regular ⟨.polynomial 5,[8, 339, 57, 343, 296],⟨areaIndex (4,5,8),true,(108069/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 364, 340, 369, 58, 72, 328],⟨areaIndex (2,3,8),true,(14859/62500)⟩⟩, .regular ⟨.polynomial 11,[377, 3, 356, 370, 285, 354, 327],⟨areaIndex (0,3,7),true,(24309/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(24309/200000)⟩, ⟨areaIndex (2,3,8),true,(14859/62500)⟩, ⟨areaIndex (4,5,8),true,(108069/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(126081/500000)⟩, ⟨areaIndex (2,4,7),true,(2939/20000)⟩, ⟨areaIndex (2,3,7),true,(32323/200000)⟩,
   ⟨areaIndex (0,2,7),true,(35421/250000)⟩, ⟨areaIndex (3,5,9),true,(173313/500000)⟩, ⟨areaIndex (3,5,7),true,(199639/500000)⟩,
   ⟨areaIndex (0,3,5),true,(134287/250000)⟩, ⟨areaIndex (0,2,8),true,(204219/500000)⟩, ⟨areaIndex (2,4,5),true,(706591/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 12,[74, 60, 345, 24, 366, 12, 325],⟨areaIndex (0,3,8),true,(24021/125000)⟩⟩, .regular ⟨.polynomial 13,[372, 343, 367, 13, 11, 347, 333],⟨areaIndex (2,4,8),true,(93407/500000)⟩⟩,
   .regular ⟨.polynomial 14,[380, 4, 360, 368, 378, 347, 334],⟨areaIndex (1,4,8),true,(49031/500000)⟩⟩, .regular ⟨.polynomial 16,[2, 6, 345],⟨areaIndex (0,3,5),true,(53733/100000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 367, 17],⟨areaIndex (0,3,9),true,(5631/15625)⟩⟩, .regular ⟨.polynomial 18,[371, 8, 7],⟨areaIndex (0,4,5),true,(453231/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[27, 363, 11],⟨areaIndex (1,2,3),true,(381711/1000000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (0,2,5),true,(453231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[28, 355, 25, 14, 82, 363, 353],⟨areaIndex (3,4,7),true,(13519/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[341, 351, 12, 8, 1, 308],⟨areaIndex (2,5,8),false,(282619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[341, 23, 373, 10, 389, 3, 370],⟨areaIndex (1,2,7),true,(127111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[341, 13, 14, 377, 11, 2, 19],⟨areaIndex (3,7,8),true,(144911/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(144911/1000000)⟩, ⟨areaIndex (1,2,7),true,(127111/1000000)⟩, ⟨areaIndex (2,5,8),false,(282619/500000)⟩,
   ⟨areaIndex (3,4,7),true,(13519/125000)⟩, ⟨areaIndex (0,2,5),true,(453231/1000000)⟩, ⟨areaIndex (1,2,3),true,(381711/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(453231/1000000)⟩, ⟨areaIndex (0,3,9),true,(5631/15625)⟩, ⟨areaIndex (0,3,5),true,(53733/100000)⟩,
   ⟨areaIndex (1,4,8),true,(49031/500000)⟩, ⟨areaIndex (2,4,8),true,(93407/500000)⟩, ⟨areaIndex (0,3,8),true,(24021/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[342, 14, 15, 378, 7, 356, 19],⟨areaIndex (3,8,9),true,(502/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[342, 18, 370, 2, 10, 11, 358],⟨areaIndex (4,7,8),true,(427/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[313, 356, 74, 15, 6, 10],⟨areaIndex (0,5,8),true,(252267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 85, 362, 364, 367, 22, 2],⟨areaIndex (3,7,9),true,(72929/500000)⟩⟩,
   .regular ⟨.polynomial 25,[363, 4],⟨areaIndex (2,3,5),true,(744761/1000000)⟩⟩, .regular ⟨.polynomial 26,[364, 3],⟨areaIndex (2,4,5),true,(3533/5000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 3, 360],⟨areaIndex (0,3,5),true,(107487/200000)⟩⟩, .regular ⟨.polynomial 39,[376, 375, 3],⟨areaIndex (1,3,9),true,(165929/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 367, 21, 369, 10],⟨areaIndex (2,3,7),true,(161653/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 363, 2, 81, 320],⟨areaIndex (0,5,8),true,(252307/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 364, 82, 368, 321],⟨areaIndex (4,5,8),true,(10807/100000)⟩⟩, .regular ⟨.polynomial 35,[6, 389, 365, 394, 83, 97, 353],⟨areaIndex (2,3,8),true,(118873/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(118873/500000)⟩, ⟨areaIndex (4,5,8),true,(10807/100000)⟩, ⟨areaIndex (0,5,8),true,(252307/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(161653/1000000)⟩, ⟨areaIndex (1,3,9),true,(165929/500000)⟩, ⟨areaIndex (0,3,5),true,(107487/200000)⟩,
   ⟨areaIndex (2,4,5),true,(3533/5000)⟩, ⟨areaIndex (2,3,5),true,(744761/1000000)⟩, ⟨areaIndex (3,7,9),true,(72929/500000)⟩,
   ⟨areaIndex (0,5,8),true,(252267/1000000)⟩, ⟨areaIndex (4,7,8),true,(427/4000)⟩, ⟨areaIndex (3,8,9),true,(502/3125)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 12,[98, 84, 369, 16, 390, 7, 349],⟨areaIndex (0,3,8),true,(38441/200000)⟩⟩, .regular ⟨.polynomial 16,[0, 3, 367],⟨areaIndex (0,3,5),true,(67189/125000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 383, 5],⟨areaIndex (1,2,3),true,(95441/250000)⟩⟩, .regular ⟨.polynomial 40,[0],⟨areaIndex (1,2,5),true,(95441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[327, 370, 88, 4, 0, 386],⟨areaIndex (1,5,8),true,(141373/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(141373/500000)⟩, ⟨areaIndex (1,2,5),true,(95441/250000)⟩, ⟨areaIndex (1,2,3),true,(95441/250000)⟩,
   ⟨areaIndex (0,3,5),true,(67189/125000)⟩, ⟨areaIndex (0,3,8),true,(38441/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(67189/125000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(165929/500000)⟩, ⟨areaIndex (1,5,8),true,(141373/500000)⟩, ⟨areaIndex (2,4,5),true,(3533/5000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(10807/100000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpmpmStage1
