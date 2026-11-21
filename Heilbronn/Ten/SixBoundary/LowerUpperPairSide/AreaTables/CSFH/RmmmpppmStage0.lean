module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((147761/250000),(881577/1000000)), ((645631/1000000),(907/1000)), ((147761/250000),(881577/1000000)), ((645631/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(28819/50000)), ((27347/200000),(36517/62500)), ((56049/200000),(189147/250000)), ((93453/125000),(1)), ((119863/1000000),(33337/62500))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(80476099743/250000000000)⟩, ⟨areaIndex (2,3,5),false,(236258227/250000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,2,9),false,(39356525603/62500000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (0,1,9),false,(37200399097/50000000000)⟩, ⟨areaIndex (0,1,4),false,(1541688559/2000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(645631/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(60890105241/500000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(58690777851/200000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(1093542163/10000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (80476099743/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (236258227/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (39356525603/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (37200399097/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1541688559/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (645631/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 5]), ((1),[1, 5])] (60890105241/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (58690777851/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1093542163/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 2 4 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 4 2 5 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 9 2 3 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 9 2 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 3 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 3 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 5 1 3 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 7 0 2 4 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,1,3,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,3,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (3,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (4,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,9) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,3,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,4,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (4,5,7) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 0 3 2 5 7 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 0 8 2 3 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 7 8 0 2 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,4,5,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,2,3) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,4,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,2,3,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,3,7) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 8 1 2 3 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,7,8,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 51, 21],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 51, 44],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 27, 21],⟨areaIndex (3,5,7),false,(759033/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 24, 22],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 48, 61, 56, 14],⟨areaIndex (0,2,5),true,(94949/1000000)⟩⟩, .regular ⟨.polynomial 5,[37, 33, 36, 34, 9],⟨areaIndex (1,5,7),true,(30539/250000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 29, 55, 33, 14],⟨areaIndex (2,4,9),true,(109563/1000000)⟩⟩, .regular ⟨.polynomial 7,[29, 24, 28, 25, 5],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 32, 54, 34, 16],⟨areaIndex (3,5,8),true,(101599/1000000)⟩⟩, .regular ⟨.polynomial 9,[53, 29, 52, 31, 16],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 22, 4, 1, 7],⟨areaIndex (1,5,8),true,(2983/31250)⟩⟩, .regular ⟨.polynomial 11,[33, 23, 3, 1, 7],⟨areaIndex (2,5,8),true,(27079/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(27079/250000)⟩, ⟨areaIndex (1,5,8),true,(2983/31250)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩,
   ⟨areaIndex (3,5,8),true,(101599/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (2,4,9),true,(109563/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(30539/250000)⟩, ⟨areaIndex (0,2,5),true,(94949/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(759033/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 58, 0, 60, 32, 59, 20],⟨areaIndex (4,5,8),true,(57449/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 56, 25, 65, 30, 57, 12],⟨areaIndex (2,5,8),true,(119291/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 52, 31, 59, 38, 53, 20],⟨areaIndex (3,7,8),true,(19229/200000)⟩⟩, .regular ⟨.polynomial 15,[36, 53, 32, 57, 35, 54, 21],⟨areaIndex (4,7,8),true,(98279/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 36, 56, 43, 62, 38, 23],⟨areaIndex (3,5,8),true,(115137/1000000)⟩⟩, .regular ⟨.polynomial 17,[63, 10, 55, 44, 62, 37, 24],⟨areaIndex (3,8,9),true,(28087/250000)⟩⟩,
   .regular ⟨.polynomial 18,[51, 4, 32, 54, 48, 44, 18],⟨areaIndex (1,3,8),true,(108113/1000000)⟩⟩, .regular ⟨.polynomial 19,[71, 31, 39, 60, 62, 11, 15],⟨areaIndex (0,2,8),true,(901/6250)⟩⟩,
   .regular ⟨.polynomial 20,[75, 66, 1],⟨areaIndex (0,1,3),true,(294113/1000000)⟩⟩, .regular ⟨.polynomial 21,[29, 1, 67],⟨areaIndex (2,3,8),false,(326743/500000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 60, 4],⟨areaIndex (0,3,9),true,(74587/250000)⟩⟩, .regular ⟨.polynomial 23,[48, 40, 8],⟨areaIndex (2,3,8),true,(56429/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(56429/200000)⟩, ⟨areaIndex (0,3,9),true,(74587/250000)⟩, ⟨areaIndex (2,3,8),false,(326743/500000)⟩,
   ⟨areaIndex (0,1,3),true,(294113/1000000)⟩, ⟨areaIndex (0,2,8),true,(901/6250)⟩, ⟨areaIndex (1,3,8),true,(108113/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(28087/250000)⟩, ⟨areaIndex (3,5,8),true,(115137/1000000)⟩, ⟨areaIndex (4,7,8),true,(98279/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(19229/200000)⟩, ⟨areaIndex (2,5,8),true,(119291/1000000)⟩, ⟨areaIndex (4,5,8),true,(57449/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[45, 41, 8],⟨areaIndex (2,4,8),true,(284279/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 10, 37],⟨areaIndex (3,5,7),true,(152141/500000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 10, 38],⟨areaIndex (4,5,7),true,(306177/1000000)⟩⟩, .regular ⟨.polynomial 27,[64],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 28,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 29,[51],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[39, 58, 69, 86, 78, 63, 43],⟨areaIndex (3,4,7),true,(6487/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[39, 7, 77, 11, 37, 32],⟨areaIndex (2,8,9),false,(128533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[40, 8, 78, 12, 76, 54, 47],⟨areaIndex (4,5,8),true,(31151/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[40, 8, 76, 13, 10, 56, 46],⟨areaIndex (3,8,9),true,(159217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[39, 59, 65, 69, 64, 9, 48],⟨areaIndex (4,7,8),true,(14829/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[38, 2, 24, 65, 66, 4, 9],⟨areaIndex (3,7,8),true,(116457/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(116457/1000000)⟩, ⟨areaIndex (4,7,8),true,(14829/125000)⟩, ⟨areaIndex (3,8,9),true,(159217/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(31151/200000)⟩, ⟨areaIndex (2,8,9),false,(128533/250000)⟩, ⟨areaIndex (3,4,7),true,(6487/62500)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,5,7),true,(306177/1000000)⟩, ⟨areaIndex (3,5,7),true,(152141/500000)⟩, ⟨areaIndex (2,4,8),true,(284279/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 19, 22, 12, 95, 15, 93],⟨areaIndex (0,1,8),true,(2389/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[15, 1, 54, 62, 63, 23],⟨areaIndex (2,5,7),true,(57871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[38, 11, 0, 59, 46, 86, 85],⟨areaIndex (0,3,7),false,(655589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[39, 12, 1, 60, 39],⟨areaIndex (4,5,7),false,(134567/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[40, 7, 26, 15, 40],⟨areaIndex (2,4,8),false,(606531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[0, 6, 58, 62, 93, 21],⟨areaIndex (0,2,7),true,(25703/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 7, 59, 63, 64, 28],⟨areaIndex (2,5,7),true,(62351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[11, 54, 59, 60, 102, 6, 97],⟨areaIndex (0,1,7),true,(131429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 56, 9, 11, 102, 101, 0],⟨areaIndex (0,1,8),true,(25521/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 57, 10, 12, 97, 40, 3],⟨areaIndex (0,2,8),true,(2319/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[6, 58, 11, 13, 68, 3],⟨areaIndex (2,5,8),true,(15599/125000)⟩⟩, .regular ⟨.polynomial 30,[3, 86, 75],⟨areaIndex (0,1,9),true,(317429/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(317429/1000000)⟩, ⟨areaIndex (2,5,8),true,(15599/125000)⟩, ⟨areaIndex (0,2,8),true,(2319/12500)⟩,
   ⟨areaIndex (0,1,8),true,(25521/200000)⟩, ⟨areaIndex (0,1,7),true,(131429/1000000)⟩, ⟨areaIndex (2,5,7),true,(62351/500000)⟩,
   ⟨areaIndex (0,2,7),true,(25703/200000)⟩, ⟨areaIndex (2,4,8),false,(606531/1000000)⟩, ⟨areaIndex (4,5,7),false,(134567/200000)⟩,
   ⟨areaIndex (0,3,7),false,(655589/1000000)⟩, ⟨areaIndex (2,5,7),true,(57871/500000)⟩, ⟨areaIndex (0,1,8),true,(2389/20000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[94, 86, 14],⟨areaIndex (0,3,9),true,(345217/1000000)⟩⟩, .regular ⟨.polynomial 32,[74, 66, 13],⟨areaIndex (2,3,8),true,(302457/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[50, 3, 17],⟨areaIndex (2,4,8),false,(60103/100000)⟩⟩, .regular ⟨.polynomial 34,[72, 68, 16],⟨areaIndex (2,4,8),true,(38079/125000)⟩⟩,
   .regular ⟨.polynomial 35,[19, 17, 64],⟨areaIndex (4,5,7),true,(367387/1000000)⟩⟩, .regular ⟨.polynomial 7,[75, 70, 74, 6, 2],⟨areaIndex (2,5,7),true,(25339/200000)⟩⟩,
   .regular ⟨.polynomial 36,[111, 76, 98, 26, 57],⟨areaIndex (0,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 37,[1, 101, 67, 108, 72, 102, 16],⟨areaIndex (2,5,8),true,(64807/500000)⟩⟩,
   .regular ⟨.polynomial 38,[83, 96, 71, 10, 78, 102, 27],⟨areaIndex (0,4,8),true,(25581/250000)⟩⟩, .regular ⟨.polynomial 16,[104, 5, 97, 84, 103, 79, 64],⟨areaIndex (3,5,8),true,(117841/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[91, 2, 72, 30, 88, 84, 58],⟨areaIndex (1,3,8),true,(126607/1000000)⟩⟩, .regular ⟨.polynomial 39,[111, 71, 103, 76, 4, 24, 59],⟨areaIndex (0,7,8),true,(19367/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(19367/200000)⟩, ⟨areaIndex (1,3,8),true,(126607/1000000)⟩, ⟨areaIndex (3,5,8),true,(117841/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(25581/250000)⟩, ⟨areaIndex (2,5,8),true,(64807/500000)⟩, ⟨areaIndex (0,2,5),true,(25661/250000)⟩,
   ⟨areaIndex (2,5,7),true,(25339/200000)⟩, ⟨areaIndex (4,5,7),true,(367387/1000000)⟩, ⟨areaIndex (2,4,8),true,(38079/125000)⟩,
   ⟨areaIndex (2,4,8),false,(60103/100000)⟩, ⟨areaIndex (2,3,8),true,(302457/1000000)⟩, ⟨areaIndex (0,3,9),true,(345217/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[15, 106, 1],⟨areaIndex (0,1,3),true,(86803/250000)⟩⟩, .regular ⟨.polynomial 40,[107, 1, 25],⟨areaIndex (0,3,7),true,(76573/250000)⟩⟩,
   .regular ⟨.polynomial 41,[62, 83, 8],⟨areaIndex (4,5,7),false,(330941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[73, 93, 6, 18, 1, 94, 32],⟨areaIndex (3,7,8),true,(120519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[72, 14, 110, 18, 71, 91],⟨areaIndex (2,4,8),false,(290613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[73, 15, 111, 19, 71, 66],⟨areaIndex (2,8,9),false,(249919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[73, 14, 9, 20, 17, 89, 79],⟨areaIndex (3,8,9),true,(90077/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[72, 92, 98, 102, 97, 15, 81],⟨areaIndex (4,7,8),true,(121359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[39, 10, 12, 18, 127, 7, 125],⟨areaIndex (0,1,8),true,(129327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[69, 16, 15, 90, 40, 84],⟨areaIndex (3,5,7),false,(133521/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[5, 2, 87, 91, 122, 24],⟨areaIndex (0,2,7),true,(140729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[6, 3, 88, 92, 93, 15],⟨areaIndex (2,5,7),true,(131783/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(131783/1000000)⟩, ⟨areaIndex (0,2,7),true,(140729/1000000)⟩, ⟨areaIndex (3,5,7),false,(133521/200000)⟩,
   ⟨areaIndex (0,1,8),true,(129327/1000000)⟩, ⟨areaIndex (4,7,8),true,(121359/1000000)⟩, ⟨areaIndex (3,8,9),true,(90077/500000)⟩,
   ⟨areaIndex (2,8,9),false,(249919/500000)⟩, ⟨areaIndex (2,4,8),false,(290613/500000)⟩, ⟨areaIndex (3,7,8),true,(120519/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(330941/500000)⟩, ⟨areaIndex (0,3,7),true,(76573/250000)⟩, ⟨areaIndex (0,1,3),true,(86803/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[6, 83, 88, 89, 131, 3, 24],⟨areaIndex (0,1,7),true,(35379/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 85, 9, 15, 12, 130, 0],⟨areaIndex (0,1,8),true,(8561/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[11, 86, 6, 41, 126, 19, 3],⟨areaIndex (0,2,8),true,(24337/125000)⟩⟩, .regular ⟨.polynomial 42,[15, 92],⟨areaIndex (0,2,4),true,(139337/200000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 115, 104],⟨areaIndex (0,1,9),true,(81879/250000)⟩⟩, .regular ⟨.polynomial 43,[85, 2, 123],⟨areaIndex (2,3,8),false,(12059/20000)⟩⟩,
   .regular ⟨.polynomial 0,[85, 7, 99],⟨areaIndex (0,4,7),false,(80981/125000)⟩⟩, .regular ⟨.polynomial 31,[125, 117, 12],⟨areaIndex (0,3,9),true,(183077/500000)⟩⟩,
   .regular ⟨.polynomial 32,[105, 97, 16],⟨areaIndex (2,3,8),true,(306519/1000000)⟩⟩, .regular ⟨.polynomial 3,[81, 102, 9],⟨areaIndex (4,5,7),false,(328397/500000)⟩⟩,
   .regular ⟨.polynomial 34,[103, 99, 14],⟨areaIndex (2,4,8),true,(307359/1000000)⟩⟩, .regular ⟨.polynomial 35,[50, 15, 95],⟨areaIndex (4,5,7),true,(185057/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(185057/500000)⟩, ⟨areaIndex (2,4,8),true,(307359/1000000)⟩, ⟨areaIndex (4,5,7),false,(328397/500000)⟩,
   ⟨areaIndex (2,3,8),true,(306519/1000000)⟩, ⟨areaIndex (0,3,9),true,(183077/500000)⟩, ⟨areaIndex (0,4,7),false,(80981/125000)⟩,
   ⟨areaIndex (2,3,8),false,(12059/20000)⟩, ⟨areaIndex (0,1,9),true,(81879/250000)⟩, ⟨areaIndex (0,2,4),true,(139337/200000)⟩,
   ⟨areaIndex (0,2,8),true,(24337/125000)⟩, ⟨areaIndex (0,1,8),true,(8561/62500)⟩, ⟨areaIndex (0,1,7),true,(35379/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[12, 27, 96, 8, 101, 128, 5],⟨areaIndex (2,5,8),true,(5367/40000)⟩⟩, .regular ⟨.polynomial 38,[112, 125, 100, 10, 107, 131, 56],⟨areaIndex (0,4,8),true,(20653/200000)⟩⟩,
   .regular ⟨.polynomial 16,[133, 3, 126, 113, 132, 108, 93],⟨areaIndex (3,5,8),true,(7383/62500)⟩⟩, .regular ⟨.polynomial 18,[120, 2, 101, 59, 117, 113, 87],⟨areaIndex (1,3,8),true,(2549/20000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 100, 132, 105, 33, 20, 88],⟨areaIndex (0,7,8),true,(24359/250000)⟩⟩, .regular ⟨.polynomial 20,[15, 135, 1],⟨areaIndex (0,1,3),true,(178713/500000)⟩⟩,
   .regular ⟨.polynomial 40,[136, 1, 26],⟨areaIndex (0,3,7),true,(62191/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[101, 121, 5, 17, 0, 122, 60],⟨areaIndex (3,7,8),true,(121213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[100, 11, 138, 17, 99, 119],⟨areaIndex (2,4,8),false,(142731/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[101, 12, 139, 18, 99, 94],⟨areaIndex (2,8,9),false,(496667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[101, 11, 8, 19, 14, 117, 107],⟨areaIndex (3,8,9),true,(94117/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[100, 120, 126, 130, 125, 12, 109],⟨areaIndex (4,7,8),true,(4869/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(4869/40000)⟩, ⟨areaIndex (3,8,9),true,(94117/500000)⟩, ⟨areaIndex (2,8,9),false,(496667/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(142731/250000)⟩, ⟨areaIndex (3,7,8),true,(121213/1000000)⟩, ⟨areaIndex (0,3,7),true,(62191/200000)⟩,
   ⟨areaIndex (0,1,3),true,(178713/500000)⟩, ⟨areaIndex (0,7,8),true,(24359/250000)⟩, ⟨areaIndex (1,3,8),true,(2549/20000)⟩,
   ⟨areaIndex (3,5,8),true,(7383/62500)⟩, ⟨areaIndex (0,4,8),true,(20653/200000)⟩, ⟨areaIndex (2,5,8),true,(5367/40000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[67, 9, 11, 15, 68, 128],⟨areaIndex (1,5,8),true,(131847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[19, 5, 114, 122, 69, 129, 0],⟨areaIndex (1,5,7),true,(60169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[98, 14, 26, 119, 69, 113],⟨areaIndex (3,5,7),false,(661833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[6, 3, 116, 120, 23, 24],⟨areaIndex (0,2,7),true,(363/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[7, 4, 117, 121, 122, 15],⟨areaIndex (2,5,7),true,(16863/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[7, 112, 117, 118, 160, 27, 24],⟨areaIndex (0,1,7),true,(145147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 114, 10, 15, 12, 159, 0],⟨areaIndex (0,1,8),true,(17433/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 115, 11, 16, 135, 5],⟨areaIndex (1,5,8),true,(1671/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[22, 116, 8, 71, 28, 49, 4],⟨areaIndex (0,2,8),true,(3937/20000)⟩⟩, .regular ⟨.polynomial 44,[16, 122],⟨areaIndex (0,2,3),true,(348643/500000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 123],⟨areaIndex (0,2,4),true,(348643/500000)⟩⟩, .regular ⟨.polynomial 30,[5, 146, 135],⟨areaIndex (0,1,9),true,(331147/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(331147/1000000)⟩, ⟨areaIndex (0,2,4),true,(348643/500000)⟩, ⟨areaIndex (0,2,3),true,(348643/500000)⟩,
   ⟨areaIndex (0,2,8),true,(3937/20000)⟩, ⟨areaIndex (1,5,8),true,(1671/12500)⟩, ⟨areaIndex (0,1,8),true,(17433/125000)⟩,
   ⟨areaIndex (0,1,7),true,(145147/1000000)⟩, ⟨areaIndex (2,5,7),true,(16863/125000)⟩, ⟨areaIndex (0,2,7),true,(363/2500)⟩,
   ⟨areaIndex (3,5,7),false,(661833/1000000)⟩, ⟨areaIndex (1,5,7),true,(60169/250000)⟩, ⟨areaIndex (1,5,8),true,(131847/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[116, 3, 154],⟨areaIndex (2,3,8),false,(150199/250000)⟩⟩, .regular ⟨.polynomial 0,[116, 9, 130],⟨areaIndex (0,4,7),false,(643377/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[156, 148, 15],⟨areaIndex (0,3,9),true,(187117/500000)⟩⟩, .regular ⟨.polynomial 3,[111, 132, 10],⟨areaIndex (4,5,7),false,(653673/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[133, 129, 16],⟨areaIndex (2,4,8),true,(12309/40000)⟩⟩, .regular ⟨.polynomial 35,[80, 17, 125],⟨areaIndex (4,5,7),true,(4631/12500)⟩⟩,
   .regular ⟨.polynomial 45,[8, 135, 14, 141, 121],⟨areaIndex (2,3,7),true,(93063/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 132, 10, 136, 22],⟨areaIndex (0,2,7),true,(145649/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 30, 128, 9, 133, 160, 6],⟨areaIndex (2,5,8),true,(8493/62500)⟩⟩, .regular ⟨.polynomial 38,[144, 157, 132, 12, 139, 163, 88],⟨areaIndex (0,4,8),true,(51743/500000)⟩⟩,
   .regular ⟨.polynomial 16,[165, 5, 158, 145, 164, 140, 125],⟨areaIndex (3,5,8),true,(118167/1000000)⟩⟩, .regular ⟨.polynomial 18,[152, 2, 133, 91, 149, 145, 119],⟨areaIndex (1,3,8),true,(127767/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(127767/1000000)⟩, ⟨areaIndex (3,5,8),true,(118167/1000000)⟩, ⟨areaIndex (0,4,8),true,(51743/500000)⟩,
   ⟨areaIndex (2,5,8),true,(8493/62500)⟩, ⟨areaIndex (0,2,7),true,(145649/1000000)⟩, ⟨areaIndex (2,3,7),true,(93063/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(4631/12500)⟩, ⟨areaIndex (2,4,8),true,(12309/40000)⟩, ⟨areaIndex (4,5,7),false,(653673/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(187117/500000)⟩, ⟨areaIndex (0,4,7),false,(643377/1000000)⟩, ⟨areaIndex (2,3,8),false,(150199/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[13, 132, 164, 137, 65, 24, 120],⟨areaIndex (0,7,8),true,(48771/500000)⟩⟩, .regular ⟨.polynomial 20,[18, 167, 1],⟨areaIndex (0,1,3),true,(360231/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[168, 1, 30],⟨areaIndex (0,3,7),true,(62351/200000)⟩⟩, .regular ⟨.polynomial 47,[5, 2, 27],⟨areaIndex (0,4,7),true,(322753/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[159, 155, 9],⟨areaIndex (1,2,3),true,(279063/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 142, 33],⟨areaIndex (2,3,8),true,(76819/250000)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (1,2,5),true,(279063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[137, 157, 9, 24, 4, 158, 96],⟨areaIndex (3,7,8),true,(1896/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[136, 2, 174, 23, 135, 155],⟨areaIndex (2,4,8),false,(113701/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[137, 3, 175, 24, 135, 130],⟨areaIndex (2,8,9),false,(247961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[137, 151, 6, 14, 138, 178],⟨areaIndex (0,3,7),false,(25259/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[138, 152, 7, 15, 25, 158],⟨areaIndex (2,3,7),true,(93123/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(93123/1000000)⟩, ⟨areaIndex (0,3,7),false,(25259/40000)⟩, ⟨areaIndex (2,8,9),false,(247961/500000)⟩,
   ⟨areaIndex (2,4,8),false,(113701/200000)⟩, ⟨areaIndex (3,7,8),true,(1896/15625)⟩, ⟨areaIndex (1,2,5),true,(279063/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(76819/250000)⟩, ⟨areaIndex (1,2,3),true,(279063/1000000)⟩, ⟨areaIndex (0,4,7),true,(322753/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(62351/200000)⟩, ⟨areaIndex (0,1,3),true,(360231/1000000)⟩, ⟨areaIndex (0,7,8),true,(48771/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[139, 19, 14, 27, 21, 155, 145],⟨areaIndex (3,8,9),true,(2987/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[138, 1, 164, 168, 163, 20, 147],⟨areaIndex (4,7,8),true,(60887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[25, 6, 151, 2, 7, 166, 30],⟨areaIndex (1,5,7),true,(24229/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[135, 21, 34, 156, 106, 150],⟨areaIndex (3,5,7),false,(658293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[7, 2, 153, 157, 29, 31],⟨areaIndex (0,2,7),true,(36567/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[8, 3, 154, 158, 159, 20],⟨areaIndex (2,5,7),true,(67879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[8, 149, 154, 155, 197, 35, 30],⟨areaIndex (0,1,7),true,(36593/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 151, 11, 20, 17, 196, 0],⟨areaIndex (0,1,8),true,(140333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 152, 12, 21, 172, 5],⟨areaIndex (1,5,8),true,(134703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[29, 153, 7, 108, 34, 86, 4],⟨areaIndex (0,2,8),true,(4941/25000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 159],⟨areaIndex (0,2,3),true,(43587/62500)⟩⟩, .regular ⟨.polynomial 42,[22, 160],⟨areaIndex (0,2,4),true,(43587/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(43587/62500)⟩, ⟨areaIndex (0,2,3),true,(43587/62500)⟩, ⟨areaIndex (0,2,8),true,(4941/25000)⟩,
   ⟨areaIndex (1,5,8),true,(134703/1000000)⟩, ⟨areaIndex (0,1,8),true,(140333/1000000)⟩, ⟨areaIndex (0,1,7),true,(36593/250000)⟩,
   ⟨areaIndex (2,5,7),true,(67879/500000)⟩, ⟨areaIndex (0,2,7),true,(36567/250000)⟩, ⟨areaIndex (3,5,7),false,(658293/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(24229/100000)⟩, ⟨areaIndex (4,7,8),true,(60887/500000)⟩, ⟨areaIndex (3,8,9),true,(2987/15625)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[5, 183, 172],⟨areaIndex (0,1,9),true,(83093/250000)⟩⟩, .regular ⟨.polynomial 43,[153, 3, 191],⟨areaIndex (2,3,8),false,(300003/500000)⟩⟩,
   .regular ⟨.polynomial 31,[192, 184, 13],⟨areaIndex (0,3,9),true,(23573/62500)⟩⟩, .regular ⟨.polynomial 3,[147, 168, 9],⟨areaIndex (4,5,7),false,(652819/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[169, 165, 14],⟨areaIndex (2,4,8),true,(153887/500000)⟩⟩, .regular ⟨.polynomial 35,[116, 15, 161],⟨areaIndex (4,5,7),true,(370529/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 171, 13, 177, 157],⟨areaIndex (2,3,7),true,(46609/500000)⟩⟩, .regular ⟨.polynomial 46,[7, 168, 9, 172, 22],⟨areaIndex (0,2,7),true,(29283/200000)⟩⟩,
   .regular ⟨.polynomial 36,[209, 174, 196, 25, 155],⟨areaIndex (0,2,5),true,(102651/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 199, 165, 10, 170, 200, 22],⟨areaIndex (2,5,8),true,(68199/500000)⟩⟩,
   .regular ⟨.polynomial 38,[181, 194, 169, 12, 176, 200, 125],⟨areaIndex (0,4,8),true,(103567/1000000)⟩⟩, .regular ⟨.polynomial 16,[202, 6, 195, 182, 201, 177, 162],⟨areaIndex (3,5,8),true,(29543/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(29543/250000)⟩, ⟨areaIndex (0,4,8),true,(103567/1000000)⟩, ⟨areaIndex (2,5,8),true,(68199/500000)⟩,
   ⟨areaIndex (0,2,5),true,(102651/1000000)⟩, ⟨areaIndex (0,2,7),true,(29283/200000)⟩, ⟨areaIndex (2,3,7),true,(46609/500000)⟩,
   ⟨areaIndex (4,5,7),true,(370529/1000000)⟩, ⟨areaIndex (2,4,8),true,(153887/500000)⟩, ⟨areaIndex (4,5,7),false,(652819/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(23573/62500)⟩, ⟨areaIndex (2,3,8),false,(300003/500000)⟩, ⟨areaIndex (0,1,9),true,(83093/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[189, 2, 170, 29, 186, 182, 156],⟨areaIndex (1,3,8),true,(31967/250000)⟩⟩, .regular ⟨.polynomial 39,[13, 169, 201, 174, 4, 23, 157],⟨areaIndex (0,7,8),true,(2439/25000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 204, 1],⟨areaIndex (0,1,3),true,(361201/1000000)⟩⟩, .regular ⟨.polynomial 40,[205, 1, 31],⟨areaIndex (0,3,7),true,(9747/31250)⟩⟩,
   .regular ⟨.polynomial 47,[5, 2, 26],⟨areaIndex (0,4,7),true,(322901/1000000)⟩⟩, .regular ⟨.polynomial 48,[196, 192, 10],⟨areaIndex (1,2,3),true,(139609/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 179, 34],⟨areaIndex (2,3,8),true,(153781/500000)⟩⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (1,2,5),true,(139609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[174, 194, 9, 24, 4, 195, 133],⟨areaIndex (3,7,8),true,(60687/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[173, 2, 211, 23, 172, 192],⟨areaIndex (2,4,8),false,(283809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[174, 3, 212, 24, 172, 167],⟨areaIndex (2,8,9),false,(495649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[174, 188, 6, 15, 175, 215],⟨areaIndex (0,3,7),false,(630607/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(630607/1000000)⟩, ⟨areaIndex (2,8,9),false,(495649/1000000)⟩, ⟨areaIndex (2,4,8),false,(283809/500000)⟩,
   ⟨areaIndex (3,7,8),true,(60687/500000)⟩, ⟨areaIndex (1,2,5),true,(139609/500000)⟩, ⟨areaIndex (2,3,8),true,(153781/500000)⟩,
   ⟨areaIndex (1,2,3),true,(139609/500000)⟩, ⟨areaIndex (0,4,7),true,(322901/1000000)⟩, ⟨areaIndex (0,3,7),true,(9747/31250)⟩,
   ⟨areaIndex (0,1,3),true,(361201/1000000)⟩, ⟨areaIndex (0,7,8),true,(2439/25000)⟩, ⟨areaIndex (1,3,8),true,(31967/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[175, 189, 7, 16, 25, 195],⟨areaIndex (2,3,7),true,(93237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[176, 20, 14, 27, 22, 192, 182],⟨areaIndex (3,8,9),true,(12013/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[175, 1, 201, 205, 200, 21, 184],⟨areaIndex (4,7,8),true,(6089/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[25, 6, 188, 2, 7, 203, 30],⟨areaIndex (1,5,7),true,(243129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[172, 22, 34, 193, 143, 187],⟨areaIndex (3,5,7),false,(164331/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[7, 2, 190, 194, 29, 31],⟨areaIndex (0,2,7),true,(36661/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[8, 3, 191, 195, 196, 20],⟨areaIndex (2,5,7),true,(68027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[8, 186, 191, 192, 234, 35, 30],⟨areaIndex (0,1,7),true,(29359/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 188, 11, 20, 17, 233, 0],⟨areaIndex (0,1,8),true,(17577/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 189, 12, 21, 209, 5],⟨areaIndex (1,5,8),true,(67527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[30, 190, 7, 145, 34, 25, 4],⟨areaIndex (0,2,8),true,(197873/1000000)⟩⟩, .regular ⟨.polynomial 44,[21, 196],⟨areaIndex (0,2,3),true,(69741/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(69741/100000)⟩, ⟨areaIndex (0,2,8),true,(197873/1000000)⟩, ⟨areaIndex (1,5,8),true,(67527/500000)⟩,
   ⟨areaIndex (0,1,8),true,(17577/125000)⟩, ⟨areaIndex (0,1,7),true,(29359/200000)⟩, ⟨areaIndex (2,5,7),true,(68027/500000)⟩,
   ⟨areaIndex (0,2,7),true,(36661/250000)⟩, ⟨areaIndex (3,5,7),false,(164331/250000)⟩, ⟨areaIndex (1,5,7),true,(243129/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6089/50000)⟩, ⟨areaIndex (3,8,9),true,(12013/62500)⟩, ⟨areaIndex (2,3,7),true,(93237/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[22, 197],⟨areaIndex (0,2,4),true,(69741/100000)⟩⟩, .regular ⟨.polynomial 30,[5, 220, 209],⟨areaIndex (0,1,9),true,(66559/200000)⟩⟩,
   .regular ⟨.polynomial 43,[190, 3, 228],⟨areaIndex (2,3,8),false,(599773/1000000)⟩⟩, .regular ⟨.polynomial 31,[229, 221, 13],⟨areaIndex (0,3,9),true,(11819/31250)⟩⟩,
   .regular ⟨.polynomial 3,[184, 205, 9],⟨areaIndex (4,5,7),false,(652523/1000000)⟩⟩, .regular ⟨.polynomial 34,[206, 202, 14],⟨areaIndex (2,4,8),true,(15389/50000)⟩⟩,
   .regular ⟨.polynomial 35,[153, 15, 198],⟨areaIndex (4,5,7),true,(74107/200000)⟩⟩, .regular ⟨.polynomial 45,[7, 208, 13, 214, 194],⟨areaIndex (2,3,7),true,(9327/100000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 205, 9, 209, 22],⟨areaIndex (0,2,7),true,(29337/200000)⟩⟩, .regular ⟨.polynomial 36,[246, 211, 233, 25, 192],⟨areaIndex (0,2,5),true,(102667/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 236, 202, 10, 207, 237, 22],⟨areaIndex (2,5,8),true,(17079/125000)⟩⟩, .regular ⟨.polynomial 38,[218, 231, 206, 12, 213, 237, 162],⟨areaIndex (0,4,8),true,(103591/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(103591/1000000)⟩, ⟨areaIndex (2,5,8),true,(17079/125000)⟩, ⟨areaIndex (0,2,5),true,(102667/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(29337/200000)⟩, ⟨areaIndex (2,3,7),true,(9327/100000)⟩, ⟨areaIndex (4,5,7),true,(74107/200000)⟩,
   ⟨areaIndex (2,4,8),true,(15389/50000)⟩, ⟨areaIndex (4,5,7),false,(652523/1000000)⟩, ⟨areaIndex (0,3,9),true,(11819/31250)⟩,
   ⟨areaIndex (2,3,8),false,(599773/1000000)⟩, ⟨areaIndex (0,1,9),true,(66559/200000)⟩, ⟨areaIndex (0,2,4),true,(69741/100000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[239, 6, 232, 219, 238, 214, 199],⟨areaIndex (3,5,8),true,(118173/1000000)⟩⟩, .regular ⟨.polynomial 18,[226, 2, 207, 29, 223, 219, 193],⟨areaIndex (1,3,8),true,(127927/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 206, 238, 211, 4, 23, 194],⟨areaIndex (0,7,8),true,(24391/250000)⟩⟩, .regular ⟨.polynomial 20,[18, 241, 1],⟨areaIndex (0,1,3),true,(361543/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[242, 1, 31],⟨areaIndex (0,3,7),true,(155969/500000)⟩⟩, .regular ⟨.polynomial 47,[5, 2, 26],⟨areaIndex (0,4,7),true,(64587/200000)⟩⟩,
   .regular ⟨.polynomial 48,[233, 229, 10],⟨areaIndex (1,2,3),true,(27927/100000)⟩⟩, .regular ⟨.polynomial 23,[11, 216, 34],⟨areaIndex (2,3,8),true,(76911/250000)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (1,2,5),true,(27927/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[211, 231, 9, 24, 4, 232, 170],⟨areaIndex (3,7,8),true,(60691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[210, 2, 248, 23, 209, 229],⟨areaIndex (2,4,8),false,(141839/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[211, 3, 249, 24, 209, 204],⟨areaIndex (2,8,9),false,(495569/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(495569/1000000)⟩, ⟨areaIndex (2,4,8),false,(141839/250000)⟩, ⟨areaIndex (3,7,8),true,(60691/500000)⟩,
   ⟨areaIndex (1,2,5),true,(27927/100000)⟩, ⟨areaIndex (2,3,8),true,(76911/250000)⟩, ⟨areaIndex (1,2,3),true,(27927/100000)⟩,
   ⟨areaIndex (0,4,7),true,(64587/200000)⟩, ⟨areaIndex (0,3,7),true,(155969/500000)⟩, ⟨areaIndex (0,1,3),true,(361543/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(24391/250000)⟩, ⟨areaIndex (1,3,8),true,(127927/1000000)⟩, ⟨areaIndex (3,5,8),true,(118173/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[211, 225, 6, 15, 212, 252],⟨areaIndex (0,3,7),false,(6303/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[212, 226, 7, 16, 25, 232],⟨areaIndex (2,3,7),true,(23319/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[213, 20, 14, 27, 22, 229, 219],⟨areaIndex (3,8,9),true,(192573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[212, 1, 238, 242, 237, 21, 221],⟨areaIndex (4,7,8),true,(121781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[25, 6, 225, 2, 7, 240, 30],⟨areaIndex (1,5,7),true,(243409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[209, 22, 34, 230, 180, 224],⟨areaIndex (3,5,7),false,(164247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[7, 2, 227, 231, 29, 31],⟨areaIndex (0,2,7),true,(146753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[8, 3, 228, 232, 233, 20],⟨areaIndex (2,5,7),true,(27231/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[8, 223, 228, 229, 271, 35, 30],⟨areaIndex (0,1,7),true,(18367/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 225, 11, 20, 17, 270, 0],⟨areaIndex (0,1,8),true,(28143/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 226, 12, 21, 246, 5],⟨areaIndex (1,5,8),true,(67587/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[30, 227, 7, 182, 34, 25, 4],⟨areaIndex (0,2,8),true,(39591/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(39591/200000)⟩, ⟨areaIndex (1,5,8),true,(67587/500000)⟩, ⟨areaIndex (0,1,8),true,(28143/200000)⟩,
   ⟨areaIndex (0,1,7),true,(18367/125000)⟩, ⟨areaIndex (2,5,7),true,(27231/200000)⟩, ⟨areaIndex (0,2,7),true,(146753/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(164247/250000)⟩, ⟨areaIndex (1,5,7),true,(243409/1000000)⟩, ⟨areaIndex (4,7,8),true,(121781/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(192573/1000000)⟩, ⟨areaIndex (2,3,7),true,(23319/250000)⟩, ⟨areaIndex (0,3,7),false,(6303/10000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 44,[21, 233],⟨areaIndex (0,2,3),true,(348707/500000)⟩⟩, .regular ⟨.polynomial 42,[22, 234],⟨areaIndex (0,2,4),true,(348707/500000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 257, 246],⟨areaIndex (0,1,9),true,(41617/125000)⟩⟩, .regular ⟨.polynomial 43,[227, 3, 265],⟨areaIndex (2,3,8),false,(599691/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[266, 258, 13],⟨areaIndex (0,3,9),true,(378573/1000000)⟩⟩, .regular ⟨.polynomial 3,[221, 242, 9],⟨areaIndex (4,5,7),false,(326211/500000)⟩⟩,
   .regular ⟨.polynomial 34,[243, 239, 14],⟨areaIndex (2,4,8),true,(307781/1000000)⟩⟩, .regular ⟨.polynomial 35,[190, 15, 235],⟨areaIndex (4,5,7),true,(46317/125000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 245, 13, 251, 231],⟨areaIndex (2,3,7),true,(18657/200000)⟩⟩, .regular ⟨.polynomial 46,[7, 242, 9, 246, 22],⟨areaIndex (0,2,7),true,(146767/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[283, 248, 270, 25, 229],⟨areaIndex (0,2,5),true,(6417/62500)⟩⟩, .regular ⟨.polynomial 37,[15, 273, 239, 10, 244, 274, 22],⟨areaIndex (2,5,8),true,(68357/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(68357/500000)⟩, ⟨areaIndex (0,2,5),true,(6417/62500)⟩, ⟨areaIndex (0,2,7),true,(146767/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(18657/200000)⟩, ⟨areaIndex (4,5,7),true,(46317/125000)⟩, ⟨areaIndex (2,4,8),true,(307781/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(326211/500000)⟩, ⟨areaIndex (0,3,9),true,(378573/1000000)⟩, ⟨areaIndex (2,3,8),false,(599691/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(41617/125000)⟩, ⟨areaIndex (0,2,4),true,(348707/500000)⟩, ⟨areaIndex (0,2,3),true,(348707/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 38,[255, 268, 243, 12, 250, 274, 199],⟨areaIndex (0,4,8),true,(103599/1000000)⟩⟩, .regular ⟨.polynomial 18,[262, 1, 243, 28, 259, 255, 229],⟨areaIndex (1,3,8),true,(31987/250000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 242, 274, 247, 3, 22, 230],⟨areaIndex (0,7,8),true,(48783/500000)⟩⟩, .regular ⟨.polynomial 20,[17, 277, 1],⟨areaIndex (0,1,3),true,(361663/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[278, 1, 30],⟨areaIndex (0,3,7),true,(77987/250000)⟩⟩, .regular ⟨.polynomial 47,[4, 2, 25],⟨areaIndex (0,4,7),true,(161473/500000)⟩⟩,
   .regular ⟨.polynomial 48,[269, 265, 9],⟨areaIndex (1,2,3),true,(55857/200000)⟩⟩, .regular ⟨.polynomial 23,[10, 252, 33],⟨areaIndex (2,3,8),true,(307667/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (1,2,5),true,(55857/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[247, 267, 8, 23, 4, 268, 206],⟨areaIndex (3,7,8),true,(24277/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[246, 2, 284, 22, 245, 265],⟨areaIndex (2,4,8),false,(17727/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[247, 3, 285, 23, 245, 240],⟨areaIndex (2,8,9),false,(24777/50000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(24777/50000)⟩, ⟨areaIndex (2,4,8),false,(17727/31250)⟩, ⟨areaIndex (3,7,8),true,(24277/200000)⟩,
   ⟨areaIndex (1,2,5),true,(55857/200000)⟩, ⟨areaIndex (2,3,8),true,(307667/1000000)⟩, ⟨areaIndex (1,2,3),true,(55857/200000)⟩,
   ⟨areaIndex (0,4,7),true,(161473/500000)⟩, ⟨areaIndex (0,3,7),true,(77987/250000)⟩, ⟨areaIndex (0,1,3),true,(361663/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(48783/500000)⟩, ⟨areaIndex (1,3,8),true,(31987/250000)⟩, ⟨areaIndex (0,4,8),true,(103599/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[247, 261, 6, 14, 248, 288],⟨areaIndex (0,3,7),false,(630207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[248, 262, 7, 15, 24, 268],⟨areaIndex (2,3,7),true,(93287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[249, 19, 13, 26, 21, 265, 255],⟨areaIndex (3,8,9),true,(1927/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[23, 5, 260, 1, 6, 275, 28],⟨areaIndex (1,5,7),true,(48701/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[244, 20, 32, 265, 215, 259],⟨areaIndex (3,5,7),false,(328437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[6, 37, 262, 266, 27, 29],⟨areaIndex (0,2,7),true,(146791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[7, 38, 263, 267, 268, 18],⟨areaIndex (2,5,7),true,(136191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[7, 258, 263, 264, 306, 33, 28],⟨areaIndex (0,1,7),true,(18373/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 260, 10, 55, 16, 305, 0],⟨areaIndex (0,1,8),true,(140749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 261, 11, 56, 281, 5],⟨areaIndex (1,5,8),true,(27043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[28, 262, 42, 217, 32, 23, 4],⟨areaIndex (0,2,8),true,(98991/500000)⟩⟩, .regular ⟨.polynomial 44,[20, 268],⟨areaIndex (0,2,3),true,(87177/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(87177/125000)⟩, ⟨areaIndex (0,2,8),true,(98991/500000)⟩, ⟨areaIndex (1,5,8),true,(27043/200000)⟩,
   ⟨areaIndex (0,1,8),true,(140749/1000000)⟩, ⟨areaIndex (0,1,7),true,(18373/125000)⟩, ⟨areaIndex (2,5,7),true,(136191/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(146791/1000000)⟩, ⟨areaIndex (3,5,7),false,(328437/500000)⟩, ⟨areaIndex (1,5,7),true,(48701/200000)⟩,
   ⟨areaIndex (3,8,9),true,(1927/10000)⟩, ⟨areaIndex (2,3,7),true,(93287/1000000)⟩, ⟨areaIndex (0,3,7),false,(630207/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 42,[21, 269],⟨areaIndex (0,2,4),true,(87177/125000)⟩⟩, .regular ⟨.polynomial 30,[5, 292, 281],⟨areaIndex (0,1,9),true,(41623/125000)⟩⟩,
   .regular ⟨.polynomial 43,[262, 3, 300],⟨areaIndex (2,3,8),false,(37479/62500)⟩⟩, .regular ⟨.polynomial 49,[301, 24, 17],⟨areaIndex (0,3,7),true,(311951/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[302, 294, 13],⟨areaIndex (0,3,9),true,(3787/10000)⟩⟩, .regular ⟨.polynomial 3,[257, 278, 10],⟨areaIndex (4,5,7),false,(326193/500000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 279, 12, 285, 265],⟨areaIndex (2,3,7),true,(9329/100000)⟩⟩, .regular ⟨.polynomial 46,[6, 276, 8, 280, 20],⟨areaIndex (0,2,7),true,(29359/200000)⟩⟩,
   .regular ⟨.polynomial 36,[317, 282, 304, 23, 263],⟨areaIndex (0,2,5),true,(51337/500000)⟩⟩, .regular ⟨.polynomial 37,[14, 307, 273, 9, 278, 308, 20],⟨areaIndex (2,5,8),true,(136739/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[289, 302, 277, 11, 284, 308, 233],⟨areaIndex (0,4,8),true,(51801/500000)⟩⟩, .regular ⟨.polynomial 18,[296, 1, 277, 26, 293, 289, 263],⟨areaIndex (1,3,8),true,(63977/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(63977/500000)⟩, ⟨areaIndex (0,4,8),true,(51801/500000)⟩, ⟨areaIndex (2,5,8),true,(136739/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(51337/500000)⟩, ⟨areaIndex (0,2,7),true,(29359/200000)⟩, ⟨areaIndex (2,3,7),true,(9329/100000)⟩,
   ⟨areaIndex (4,5,7),false,(326193/500000)⟩, ⟨areaIndex (0,3,9),true,(3787/10000)⟩, ⟨areaIndex (0,3,7),true,(311951/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(37479/62500)⟩, ⟨areaIndex (0,1,9),true,(41623/125000)⟩, ⟨areaIndex (0,2,4),true,(87177/125000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 20,[15, 310, 0],⟨areaIndex (0,1,3),true,(361703/1000000)⟩⟩, .regular ⟨.polynomial 47,[2, 34, 57],⟨areaIndex (0,4,7),true,(322949/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[301, 297, 7],⟨areaIndex (1,2,3),true,(27929/100000)⟩⟩, .regular ⟨.polynomial 23,[8, 284, 29],⟨areaIndex (2,3,8),true,(12307/40000)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (1,2,5),true,(27929/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[279, 299, 6, 20, 13, 300, 238],⟨areaIndex (3,7,8),true,(60693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[278, 2, 316, 19, 277, 297],⟨areaIndex (2,4,8),false,(283617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[279, 3, 317, 20, 277, 272],⟨areaIndex (2,8,9),false,(495531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[279, 293, 6, 12, 280, 320],⟨areaIndex (0,3,7),false,(25207/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[280, 294, 7, 13, 21, 300],⟨areaIndex (2,3,7),true,(93291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[281, 51, 11, 23, 17, 297, 287],⟨areaIndex (3,8,9),true,(38549/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[20, 5, 292, 1, 6, 307, 25],⟨areaIndex (1,5,7),true,(243537/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(243537/1000000)⟩, ⟨areaIndex (3,8,9),true,(38549/200000)⟩, ⟨areaIndex (2,3,7),true,(93291/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(25207/40000)⟩, ⟨areaIndex (2,8,9),false,(495531/1000000)⟩, ⟨areaIndex (2,4,8),false,(283617/500000)⟩,
   ⟨areaIndex (3,7,8),true,(60693/500000)⟩, ⟨areaIndex (1,2,5),true,(27929/100000)⟩, ⟨areaIndex (2,3,8),true,(12307/40000)⟩,
   ⟨areaIndex (1,2,3),true,(27929/100000)⟩, ⟨areaIndex (0,4,7),true,(322949/1000000)⟩, ⟨areaIndex (0,1,3),true,(361703/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[276, 52, 29, 297, 247, 291],⟨areaIndex (3,5,7),false,(656833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[6, 69, 294, 298, 24, 26],⟨areaIndex (0,2,7),true,(146803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[7, 70, 295, 299, 300, 16],⟨areaIndex (2,5,7),true,(68101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[7, 290, 295, 296, 338, 30, 25],⟨areaIndex (0,1,7),true,(147/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 292, 10, 87, 15, 337, 0],⟨areaIndex (0,1,8),true,(3519/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 293, 11, 88, 313, 5],⟨areaIndex (1,5,8),true,(135229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[24, 294, 74, 249, 29, 21, 4],⟨areaIndex (0,2,8),true,(24749/125000)⟩⟩, .regular ⟨.polynomial 30,[3, 322, 311],⟨areaIndex (0,1,9),true,(333/1000)⟩⟩,
   .regular ⟨.polynomial 43,[292, 1, 330],⟨areaIndex (2,3,8),false,(299827/500000)⟩⟩, .regular ⟨.polynomial 49,[331, 54, 15],⟨areaIndex (0,3,7),true,(19497/62500)⟩⟩,
   .regular ⟨.polynomial 31,[332, 324, 11],⟨areaIndex (0,3,9),true,(75749/200000)⟩⟩, .regular ⟨.polynomial 3,[287, 308, 8],⟨areaIndex (4,5,7),false,(5219/8000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(5219/8000)⟩, ⟨areaIndex (0,3,9),true,(75749/200000)⟩, ⟨areaIndex (0,3,7),true,(19497/62500)⟩,
   ⟨areaIndex (2,3,8),false,(299827/500000)⟩, ⟨areaIndex (0,1,9),true,(333/1000)⟩, ⟨areaIndex (0,2,8),true,(24749/125000)⟩,
   ⟨areaIndex (1,5,8),true,(135229/1000000)⟩, ⟨areaIndex (0,1,8),true,(3519/25000)⟩, ⟨areaIndex (0,1,7),true,(147/1000)⟩,
   ⟨areaIndex (2,5,7),true,(68101/500000)⟩, ⟨areaIndex (0,2,7),true,(146803/1000000)⟩, ⟨areaIndex (3,5,7),false,(656833/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 45,[36, 309, 10, 315, 295],⟨areaIndex (2,3,7),true,(23323/250000)⟩⟩, .regular ⟨.polynomial 36,[346, 311, 333, 20, 292],⟨areaIndex (0,2,5),true,(4107/40000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 336, 302, 38, 307, 337, 17],⟨areaIndex (2,5,8),true,(34187/250000)⟩⟩, .regular ⟨.polynomial 38,[318, 331, 306, 8, 313, 337, 262],⟨areaIndex (0,4,8),true,(103603/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[327, 323, 3],⟨areaIndex (1,2,3),true,(69823/250000)⟩⟩, .regular ⟨.polynomial 23,[4, 310, 23],⟨areaIndex (2,3,8),true,(153839/500000)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (1,2,5),true,(69823/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[303, 1, 341, 12, 302, 322],⟨areaIndex (2,4,8),false,(567223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[304, 2, 342, 13, 302, 297],⟨areaIndex (2,8,9),false,(61941/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[304, 74, 5, 14, 10, 320, 310],⟨areaIndex (3,8,9),true,(4819/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[13, 28, 315, 9, 3, 330, 16],⟨areaIndex (1,5,7),true,(243549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[299, 75, 20, 320, 270, 314],⟨areaIndex (3,5,7),false,(32841/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(32841/50000)⟩, ⟨areaIndex (1,5,7),true,(243549/1000000)⟩, ⟨areaIndex (3,8,9),true,(4819/25000)⟩,
   ⟨areaIndex (2,8,9),false,(61941/125000)⟩, ⟨areaIndex (2,4,8),false,(567223/1000000)⟩, ⟨areaIndex (1,2,5),true,(69823/250000)⟩,
   ⟨areaIndex (2,3,8),true,(153839/500000)⟩, ⟨areaIndex (1,2,3),true,(69823/250000)⟩, ⟨areaIndex (0,4,8),true,(103603/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(34187/250000)⟩, ⟨areaIndex (0,2,5),true,(4107/40000)⟩, ⟨areaIndex (2,3,7),true,(23323/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[4, 92, 317, 321, 47, 17],⟨areaIndex (0,2,7),true,(18351/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 93, 318, 322, 323, 10],⟨areaIndex (2,5,7),true,(68103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[5, 313, 318, 319, 361, 21, 18],⟨areaIndex (0,1,7),true,(73503/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 315, 33, 110, 335, 4],⟨areaIndex (1,5,8),true,(67617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 316, 96, 271, 51, 14, 3],⟨areaIndex (0,2,8),true,(39599/200000)⟩⟩, .regular ⟨.polynomial 30,[2, 344, 333],⟨areaIndex (0,1,9),true,(166503/500000)⟩⟩,
   .regular ⟨.polynomial 43,[314, 1, 352],⟨areaIndex (2,3,8),false,(599651/1000000)⟩⟩, .regular ⟨.polynomial 31,[353, 345, 9],⟨areaIndex (0,3,9),true,(9469/25000)⟩⟩,
   .regular ⟨.polynomial 3,[308, 329, 6],⟨areaIndex (4,5,7),false,(652371/1000000)⟩⟩, .regular ⟨.polynomial 45,[57, 330, 8, 336, 316],⟨areaIndex (2,3,7),true,(93293/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 322, 342, 327, 15, 40, 281],⟨areaIndex (1,7,8),true,(16527/125000)⟩⟩, .regular ⟨.polynomial 48,[346, 342, 1],⟨areaIndex (1,2,3),true,(279293/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(279293/1000000)⟩, ⟨areaIndex (1,7,8),true,(16527/125000)⟩, ⟨areaIndex (2,3,7),true,(93293/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(652371/1000000)⟩, ⟨areaIndex (0,3,9),true,(9469/25000)⟩, ⟨areaIndex (2,3,8),false,(599651/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(166503/500000)⟩, ⟨areaIndex (0,2,8),true,(39599/200000)⟩, ⟨areaIndex (1,5,8),true,(67617/500000)⟩,
   ⟨areaIndex (0,1,7),true,(73503/500000)⟩, ⟨areaIndex (2,5,7),true,(68103/500000)⟩, ⟨areaIndex (0,2,7),true,(18351/125000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 51,[1, 340, 323],⟨areaIndex (1,8,9),true,(39777/125000)⟩⟩, .regular ⟨.polynomial 23,[3, 330, 43],⟨areaIndex (2,3,8),true,(307679/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (1,2,5),true,(279293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[323, 1, 361, 10, 322, 342],⟨areaIndex (2,4,8),false,(567219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[9, 46, 333, 6, 1, 348, 12],⟨areaIndex (1,5,7),true,(243553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[317, 93, 15, 338, 288, 332],⟨areaIndex (3,5,7),false,(41051/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[2, 110, 335, 339, 65, 13],⟨areaIndex (0,2,7),true,(146809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 331, 49, 126, 351, 2],⟨areaIndex (1,5,8),true,(27047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[11, 332, 112, 287, 67, 30, 1],⟨areaIndex (0,2,8),true,(49499/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(49499/250000)⟩, ⟨areaIndex (1,5,8),true,(27047/200000)⟩, ⟨areaIndex (0,2,7),true,(146809/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(41051/62500)⟩, ⟨areaIndex (1,5,7),true,(243553/1000000)⟩, ⟨areaIndex (2,4,8),false,(567219/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(279293/1000000)⟩, ⟨areaIndex (2,3,8),true,(307679/1000000)⟩, ⟨areaIndex (1,8,9),true,(39777/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(166503/500000)⟩, ⟨areaIndex (0,2,3),true,(87177/125000)⟩,
   ⟨areaIndex (0,2,8),true,(49499/250000)⟩, ⟨areaIndex (0,3,7),true,(19497/62500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(9469/25000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(27047/200000)⟩, ⟨areaIndex (1,8,9),true,(39777/125000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(307781/1000000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmpppmStage0
