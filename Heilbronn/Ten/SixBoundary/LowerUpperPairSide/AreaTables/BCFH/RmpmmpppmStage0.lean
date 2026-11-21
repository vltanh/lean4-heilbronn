module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(337403/500000)), ((21139/200000),(201211/500000)), ((145207/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((145207/250000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((338053/1000000),(749083/1000000)), ((65833/500000),(54853/100000)), ((61063/250000),(146627/200000)), ((51533/125000),(884291/1000000)), ((738759/1000000),(1)), ((119863/1000000),(135207/200000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(137921139989/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(236495749/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(38630340773/40000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(606345418887/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(74717448507/125000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(439751444969/500000000000)⟩, ⟨areaIndex (0,1,9),false,(337650288319/500000000000)⟩, ⟨areaIndex (0,1,4),false,(72575866893/100000000000)⟩,
   ⟨areaIndex (0,1,2),false,(130892457223/250000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(54062459383/500000000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(50282551493/125000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (137921139989/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (236495749/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (38630340773/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (606345418887/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (74717448507/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (439751444969/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (337650288319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (72575866893/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (130892457223/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (54062459383/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (50282551493/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 1 2 4 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 2 1 3 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 7 0 2 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 8 0 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 1 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,1,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (4,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,3,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 0 7 2 3 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 5 0 1 4 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 1 3 4 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 5 1 3 4 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 3 5 2 4 7 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,3,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,4,5,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,2,3) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,2,4) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,2,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,2,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (0,1,9) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 31, 17],⟨areaIndex (1,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[57, 45, 55, 51, 15],⟨areaIndex (0,2,5),true,(100847/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 34, 54, 36, 5],⟨areaIndex (0,1,3),true,(201953/1000000)⟩⟩, .regular ⟨.polynomial 3,[29, 25, 28, 27, 3],⟨areaIndex (2,4,7),true,(53067/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 23, 51, 36, 10],⟨areaIndex (0,3,9),true,(19919/125000)⟩⟩, .regular ⟨.polynomial 5,[55, 36, 48, 45, 19],⟨areaIndex (2,4,8),true,(124681/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 24, 40, 29, 8],⟨areaIndex (1,5,8),true,(2959/15625)⟩⟩, .regular ⟨.polynomial 7,[33, 25, 30, 28, 9],⟨areaIndex (4,5,8),true,(11957/125000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 64, 31, 63, 2, 62, 9],⟨areaIndex (0,1,8),true,(111541/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 57, 29, 65, 40, 60, 20],⟨areaIndex (1,3,8),true,(103827/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[34, 0, 32, 44, 33, 43, 18],⟨areaIndex (5,7,8),true,(33129/250000)⟩⟩, .regular ⟨.polynomial 11,[40, 64, 58, 49, 61, 44, 23],⟨areaIndex (1,4,7),true,(7213/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(7213/62500)⟩, ⟨areaIndex (5,7,8),true,(33129/250000)⟩, ⟨areaIndex (1,3,8),true,(103827/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(111541/1000000)⟩, ⟨areaIndex (4,5,8),true,(11957/125000)⟩, ⟨areaIndex (1,5,8),true,(2959/15625)⟩,
   ⟨areaIndex (2,4,8),true,(124681/1000000)⟩, ⟨areaIndex (0,3,9),true,(19919/125000)⟩, ⟨areaIndex (2,4,7),true,(53067/500000)⟩,
   ⟨areaIndex (0,1,3),true,(201953/1000000)⟩, ⟨areaIndex (0,2,5),true,(100847/1000000)⟩, ⟨areaIndex (1,5,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[63, 43, 41, 3, 59, 49, 23],⟨areaIndex (1,3,8),true,(36429/250000)⟩⟩, .regular ⟨.polynomial 13,[47, 35, 31, 51, 0, 37, 12],⟨areaIndex (2,3,7),true,(28237/250000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 3, 35, 36, 42, 30, 15],⟨areaIndex (3,7,8),true,(100823/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 58, 46],⟨areaIndex (0,1,4),true,(297541/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 49, 2],⟨areaIndex (1,2,3),true,(74737/250000)⟩⟩, .regular ⟨.polynomial 17,[55, 5, 13],⟨areaIndex (1,2,4),true,(157271/500000)⟩⟩,
   .regular ⟨.polynomial 18,[42, 40, 7],⟨areaIndex (2,5,8),true,(79629/250000)⟩⟩, .regular ⟨.polynomial 19,[37, 4, 8],⟨areaIndex (3,5,7),true,(326339/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 36, 9],⟨areaIndex (4,5,7),true,(80293/250000)⟩⟩, .regular ⟨.polynomial 21,[47],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(74737/250000)⟩⟩, .regular ⟨.polynomial 23,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(74737/250000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (4,5,7),true,(80293/250000)⟩, ⟨areaIndex (3,5,7),true,(326339/1000000)⟩, ⟨areaIndex (2,5,8),true,(79629/250000)⟩,
   ⟨areaIndex (1,2,4),true,(157271/500000)⟩, ⟨areaIndex (1,2,3),true,(74737/250000)⟩, ⟨areaIndex (0,1,4),true,(297541/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(100823/1000000)⟩, ⟨areaIndex (2,3,7),true,(28237/250000)⟩, ⟨areaIndex (1,3,8),true,(36429/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[50],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[39, 56, 68, 16, 81, 36],⟨areaIndex (0,2,8),false,(643727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[40, 57, 69, 17, 41, 33],⟨areaIndex (1,2,8),false,(20129/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[41, 58, 70, 18, 77, 9],⟨areaIndex (2,4,8),true,(32309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[42, 59, 71, 19, 26, 5, 29],⟨areaIndex (2,5,8),false,(604413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[43, 60, 72, 20, 24, 61, 48],⟨areaIndex (3,8,9),true,(15667/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[43, 60, 71, 83, 77, 65, 49],⟨areaIndex (3,4,7),true,(128253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[5, 53, 73, 80, 81, 3],⟨areaIndex (2,4,7),true,(118933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[42, 52, 75, 77, 85, 65, 20],⟨areaIndex (1,7,8),true,(48243/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[41, 19, 66, 71, 17, 83, 80],⟨areaIndex (0,4,7),true,(337629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[42, 20, 67, 72, 25, 82, 79],⟨areaIndex (0,7,8),true,(60471/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[43, 21, 68, 73, 66, 7, 55],⟨areaIndex (4,7,8),true,(19571/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(19571/200000)⟩, ⟨areaIndex (0,7,8),true,(60471/500000)⟩, ⟨areaIndex (0,4,7),true,(337629/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(48243/500000)⟩, ⟨areaIndex (2,4,7),true,(118933/1000000)⟩, ⟨areaIndex (3,4,7),true,(128253/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(15667/125000)⟩, ⟨areaIndex (2,5,8),false,(604413/1000000)⟩, ⟨areaIndex (2,4,8),true,(32309/250000)⟩,
   ⟨areaIndex (1,2,8),false,(20129/31250)⟩, ⟨areaIndex (0,2,8),false,(643727/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[9, 58, 3, 74, 68, 63, 6],⟨areaIndex (3,7,9),true,(124523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[41, 29, 30, 68, 20, 66, 65],⟨areaIndex (2,3,8),true,(19873/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[42, 30, 31, 69, 71, 7, 18],⟨areaIndex (3,7,8),true,(31297/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[15, 57, 20, 1, 37, 85],⟨areaIndex (0,5,8),true,(54159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[16, 58, 21, 2, 17, 74],⟨areaIndex (1,5,8),true,(121743/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[17, 59, 22, 3, 67, 62],⟨areaIndex (4,5,8),true,(103819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[43, 21, 66, 10, 98, 26, 96],⟨areaIndex (0,1,7),true,(114577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[44, 22, 67, 11, 44],⟨areaIndex (4,5,7),false,(167411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[45, 2, 25, 16, 100, 28, 98],⟨areaIndex (0,1,8),true,(166901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[16, 34, 67, 69, 73, 7],⟨areaIndex (2,3,7),true,(68681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 35, 10, 4, 75, 74, 0],⟨areaIndex (2,3,8),true,(51367/250000)⟩⟩, .regular ⟨.polynomial 25,[69, 11],⟨areaIndex (0,2,4),true,(139541/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(139541/200000)⟩, ⟨areaIndex (2,3,8),true,(51367/250000)⟩, ⟨areaIndex (2,3,7),true,(68681/500000)⟩,
   ⟨areaIndex (0,1,8),true,(166901/1000000)⟩, ⟨areaIndex (4,5,7),false,(167411/250000)⟩, ⟨areaIndex (0,1,7),true,(114577/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(103819/1000000)⟩, ⟨areaIndex (1,5,8),true,(121743/500000)⟩, ⟨areaIndex (0,5,8),true,(54159/500000)⟩,
   ⟨areaIndex (3,7,8),true,(31297/250000)⟩, ⟨areaIndex (2,3,8),true,(19873/100000)⟩, ⟨areaIndex (3,7,9),true,(124523/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[70, 9],⟨areaIndex (2,3,5),true,(362519/500000)⟩⟩, .regular ⟨.polynomial 27,[71, 13],⟨areaIndex (2,4,5),true,(139541/200000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 93, 81],⟨areaIndex (0,1,4),true,(352901/1000000)⟩⟩, .regular ⟨.polynomial 29,[100, 16, 73],⟨areaIndex (0,2,8),true,(153471/500000)⟩⟩,
   .regular ⟨.polynomial 30,[97, 12, 70],⟨areaIndex (0,3,5),true,(147159/500000)⟩⟩, .regular ⟨.polynomial 31,[91, 20, 75],⟨areaIndex (1,2,8),true,(141243/500000)⟩⟩,
   .regular ⟨.polynomial 32,[87, 84, 17],⟨areaIndex (1,3,9),true,(310523/1000000)⟩⟩, .regular ⟨.polynomial 33,[31, 9, 79],⟨areaIndex (3,5,7),false,(338319/500000)⟩⟩,
   .regular ⟨.polynomial 34,[74, 17, 45],⟨areaIndex (3,5,7),true,(21919/62500)⟩⟩, .regular ⟨.polynomial 35,[8, 79, 10, 81, 28],⟨areaIndex (2,3,7),true,(5727/40000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 80, 30, 82, 29],⟨areaIndex (2,4,7),true,(3181/25000)⟩⟩, .regular ⟨.polynomial 36,[110, 78, 106, 86, 34],⟨areaIndex (0,3,9),true,(207049/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(207049/1000000)⟩, ⟨areaIndex (2,4,7),true,(3181/25000)⟩, ⟨areaIndex (2,3,7),true,(5727/40000)⟩,
   ⟨areaIndex (3,5,7),true,(21919/62500)⟩, ⟨areaIndex (3,5,7),false,(338319/500000)⟩, ⟨areaIndex (1,3,9),true,(310523/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(141243/500000)⟩, ⟨areaIndex (0,3,5),true,(147159/500000)⟩, ⟨areaIndex (0,2,8),true,(153471/500000)⟩,
   ⟨areaIndex (0,1,4),true,(352901/1000000)⟩, ⟨areaIndex (2,4,5),true,(139541/200000)⟩, ⟨areaIndex (2,3,5),true,(362519/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[114, 11, 7, 37, 65],⟨areaIndex (0,2,5),true,(156957/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 79, 8, 42, 37],⟨areaIndex (0,5,8),true,(2389/20000)⟩⟩,
   .regular ⟨.polynomial 39,[39, 5, 96, 86, 38],⟨areaIndex (1,5,7),true,(35547/200000)⟩⟩, .regular ⟨.polynomial 7,[13, 81, 44, 84, 39],⟨areaIndex (4,5,8),true,(104199/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[93, 105, 83, 113, 91, 30, 42],⟨areaIndex (0,3,7),true,(41717/250000)⟩⟩, .regular ⟨.polynomial 10,[89, 52, 87, 99, 46, 98, 73],⟨areaIndex (5,7,8),true,(5737/40000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 47, 97, 5, 109, 43, 67],⟨areaIndex (0,1,8),true,(87799/500000)⟩⟩, .regular ⟨.polynomial 42,[102, 91, 36, 44, 100, 17, 43],⟨areaIndex (1,4,7),true,(130523/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[103, 49, 88, 45, 99, 19, 69],⟨areaIndex (1,3,8),true,(166909/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 87, 33, 20, 91, 90, 13],⟨areaIndex (2,4,8),true,(1081/8000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 113, 101],⟨areaIndex (0,1,4),true,(180799/500000)⟩⟩, .regular ⟨.polynomial 45,[116, 9, 89],⟨areaIndex (0,3,5),true,(6109/20000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(6109/20000)⟩, ⟨areaIndex (0,1,4),true,(180799/500000)⟩, ⟨areaIndex (2,4,8),true,(1081/8000)⟩,
   ⟨areaIndex (1,3,8),true,(166909/1000000)⟩, ⟨areaIndex (1,4,7),true,(130523/1000000)⟩, ⟨areaIndex (0,1,8),true,(87799/500000)⟩,
   ⟨areaIndex (5,7,8),true,(5737/40000)⟩, ⟨areaIndex (0,3,7),true,(41717/250000)⟩, ⟨areaIndex (4,5,8),true,(104199/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(35547/200000)⟩, ⟨areaIndex (0,5,8),true,(2389/20000)⟩, ⟨areaIndex (0,2,5),true,(156957/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[110, 105, 14],⟨areaIndex (1,2,3),true,(13167/40000)⟩⟩, .regular ⟨.polynomial 46,[74, 14, 97],⟨areaIndex (4,5,7),false,(661337/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[98, 96, 8],⟨areaIndex (2,5,8),true,(13177/40000)⟩⟩, .regular ⟨.polynomial 19,[93, 36, 9],⟨areaIndex (3,5,7),true,(361613/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 40, 10],⟨areaIndex (4,5,7),true,(345479/1000000)⟩⟩, .regular ⟨.polynomial 21,[27],⟨areaIndex (2,4,9),false,(60459/200000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(13167/40000)⟩⟩, .regular ⟨.polynomial 24,[29],⟨areaIndex (2,3,4),false,(60459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[94, 111, 123, 13, 19, 1, 81],⟨areaIndex (2,5,8),false,(11867/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[95, 112, 124, 14, 21, 26, 100],⟨areaIndex (3,8,9),true,(2117/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[91, 100, 20, 127, 39, 115, 19],⟨areaIndex (1,7,8),true,(104233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[91, 25, 116, 121, 12, 35, 130],⟨areaIndex (0,4,7),true,(352149/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(352149/1000000)⟩, ⟨areaIndex (1,7,8),true,(104233/1000000)⟩, ⟨areaIndex (3,8,9),true,(2117/15625)⟩,
   ⟨areaIndex (2,5,8),false,(11867/20000)⟩, ⟨areaIndex (2,3,4),false,(60459/200000)⟩, ⟨areaIndex (1,2,5),true,(13167/40000)⟩,
   ⟨areaIndex (2,4,9),false,(60459/200000)⟩, ⟨areaIndex (4,5,7),true,(345479/1000000)⟩, ⟨areaIndex (3,5,7),true,(361613/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(13177/40000)⟩, ⟨areaIndex (4,5,7),false,(661337/1000000)⟩, ⟨areaIndex (1,2,3),true,(13167/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[92, 26, 117, 122, 17, 32, 129],⟨areaIndex (0,7,8),true,(138709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[93, 27, 118, 123, 116, 15, 105],⟨areaIndex (4,7,8),true,(24661/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[59, 108, 3, 124, 31, 113, 4],⟨areaIndex (3,7,9),true,(6527/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[91, 23, 46, 118, 14, 116, 38],⟨areaIndex (2,3,8),true,(103663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[92, 24, 47, 119, 121, 57, 12],⟨areaIndex (3,7,8),true,(131073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[65, 107, 14, 1, 28, 17],⟨areaIndex (0,5,8),true,(63517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[66, 108, 15, 2, 11, 124],⟨areaIndex (1,5,8),true,(2031/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[67, 109, 16, 3, 41, 112],⟨areaIndex (4,5,8),true,(105317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[93, 15, 116, 33, 148, 21, 146],⟨areaIndex (0,1,7),true,(24267/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[94, 16, 117, 34, 45, 32],⟨areaIndex (0,2,7),true,(1504/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[95, 2, 19, 24, 150, 23, 148],⟨areaIndex (0,1,8),true,(24171/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[14, 29, 117, 119, 16, 41],⟨areaIndex (1,2,7),true,(9587/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(9587/100000)⟩, ⟨areaIndex (0,1,8),true,(24171/125000)⟩, ⟨areaIndex (0,2,7),true,(1504/15625)⟩,
   ⟨areaIndex (0,1,7),true,(24267/200000)⟩, ⟨areaIndex (4,5,8),true,(105317/1000000)⟩, ⟨areaIndex (1,5,8),true,(2031/8000)⟩,
   ⟨areaIndex (0,5,8),true,(63517/500000)⟩, ⟨areaIndex (3,7,8),true,(131073/1000000)⟩, ⟨areaIndex (2,3,8),true,(103663/500000)⟩,
   ⟨areaIndex (3,7,9),true,(6527/50000)⟩, ⟨areaIndex (4,7,8),true,(24661/250000)⟩, ⟨areaIndex (0,7,8),true,(138709/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[15, 30, 118, 120, 47, 8],⟨areaIndex (2,3,7),true,(18267/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 31, 119, 121, 47, 27],⟨areaIndex (2,4,7),true,(26107/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 32, 12, 6, 127, 49, 1],⟨areaIndex (2,3,8),true,(106659/500000)⟩⟩, .regular ⟨.polynomial 25,[121, 13],⟨areaIndex (0,2,4),true,(349247/500000)⟩⟩,
   .regular ⟨.polynomial 26,[122, 11],⟨areaIndex (2,3,5),true,(730923/1000000)⟩⟩, .regular ⟨.polynomial 27,[123, 15],⟨areaIndex (2,4,5),true,(349247/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 145, 133],⟨areaIndex (0,1,4),true,(47421/125000)⟩⟩, .regular ⟨.polynomial 47,[9, 38, 6],⟨areaIndex (0,2,3),true,(20463/50000)⟩⟩,
   .regular ⟨.polynomial 30,[149, 14, 122],⟨areaIndex (0,3,5),true,(156517/500000)⟩⟩, .regular ⟨.polynomial 48,[9, 37, 7],⟨areaIndex (1,2,4),true,(5577/15625)⟩⟩,
   .regular ⟨.polynomial 31,[10, 23, 128],⟨areaIndex (1,2,8),true,(293103/1000000)⟩⟩, .regular ⟨.polynomial 32,[140, 137, 20],⟨areaIndex (1,3,9),true,(15827/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(15827/50000)⟩, ⟨areaIndex (1,2,8),true,(293103/1000000)⟩, ⟨areaIndex (1,2,4),true,(5577/15625)⟩,
   ⟨areaIndex (0,3,5),true,(156517/500000)⟩, ⟨areaIndex (0,2,3),true,(20463/50000)⟩, ⟨areaIndex (0,1,4),true,(47421/125000)⟩,
   ⟨areaIndex (2,4,5),true,(349247/500000)⟩, ⟨areaIndex (2,3,5),true,(730923/1000000)⟩, ⟨areaIndex (0,2,4),true,(349247/500000)⟩,
   ⟨areaIndex (2,3,8),true,(106659/500000)⟩, ⟨areaIndex (2,4,7),true,(26107/200000)⟩, ⟨areaIndex (2,3,7),true,(18267/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[84, 11, 132],⟨areaIndex (3,5,7),false,(83483/125000)⟩⟩, .regular ⟨.polynomial 34,[127, 20, 43],⟨areaIndex (3,5,7),true,(183749/500000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 134, 49, 12, 111],⟨areaIndex (0,2,7),true,(48463/500000)⟩⟩, .regular ⟨.polynomial 50,[32, 133, 4, 135, 30],⟨areaIndex (1,2,7),true,(48767/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 134, 13, 136, 31],⟨areaIndex (2,3,7),true,(147997/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 135, 43, 137, 32],⟨areaIndex (2,4,7),true,(130659/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 133, 161, 141, 34],⟨areaIndex (0,3,9),true,(10587/50000)⟩⟩, .regular ⟨.polynomial 51,[12, 144, 162, 9, 126],⟨areaIndex (1,3,4),true,(2049/12500)⟩⟩,
   .regular ⟨.polynomial 37,[170, 15, 11, 37, 121],⟨areaIndex (0,2,5),true,(43179/250000)⟩⟩, .regular ⟨.polynomial 38,[0, 135, 12, 42, 93],⟨areaIndex (0,5,8),true,(32851/250000)⟩⟩,
   .regular ⟨.polynomial 39,[39, 8, 152, 142, 94],⟨areaIndex (1,5,7),true,(97759/500000)⟩⟩, .regular ⟨.polynomial 7,[17, 137, 44, 140, 95],⟨areaIndex (4,5,8),true,(52699/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(52699/500000)⟩, ⟨areaIndex (1,5,7),true,(97759/500000)⟩, ⟨areaIndex (0,5,8),true,(32851/250000)⟩,
   ⟨areaIndex (0,2,5),true,(43179/250000)⟩, ⟨areaIndex (1,3,4),true,(2049/12500)⟩, ⟨areaIndex (0,3,9),true,(10587/50000)⟩,
   ⟨areaIndex (2,4,7),true,(130659/1000000)⟩, ⟨areaIndex (2,3,7),true,(147997/1000000)⟩, ⟨areaIndex (1,2,7),true,(48767/500000)⟩,
   ⟨areaIndex (0,2,7),true,(48463/500000)⟩, ⟨areaIndex (3,5,7),true,(183749/500000)⟩, ⟨areaIndex (3,5,7),false,(83483/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[149, 161, 139, 9, 147, 36, 42],⟨areaIndex (0,3,7),true,(43647/250000)⟩⟩, .regular ⟨.polynomial 10,[145, 52, 143, 155, 46, 154, 129],⟨areaIndex (5,7,8),true,(147727/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[19, 47, 153, 5, 165, 43, 123],⟨areaIndex (0,1,8),true,(97353/500000)⟩⟩, .regular ⟨.polynomial 42,[7, 147, 92, 44, 156, 21, 99],⟨areaIndex (1,4,7),true,(67487/500000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 49, 144, 45, 155, 23, 125],⟨areaIndex (1,3,8),true,(34617/200000)⟩⟩, .regular ⟨.polynomial 44,[11, 143, 39, 24, 147, 146, 16],⟨areaIndex (2,4,8),true,(69551/500000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 169, 157],⟨areaIndex (0,1,4),true,(190353/500000)⟩⟩, .regular ⟨.polynomial 52,[16, 42, 149],⟨areaIndex (0,2,8),true,(65727/200000)⟩⟩,
   .regular ⟨.polynomial 45,[173, 10, 146],⟨areaIndex (0,3,5),true,(79351/250000)⟩⟩, .regular ⟨.polynomial 16,[17, 162, 16],⟨areaIndex (1,2,3),true,(338531/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 47, 152],⟨areaIndex (1,2,8),true,(294767/1000000)⟩⟩, .regular ⟨.polynomial 46,[132, 17, 155],⟨areaIndex (4,5,7),false,(328959/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(328959/500000)⟩, ⟨areaIndex (1,2,8),true,(294767/1000000)⟩, ⟨areaIndex (1,2,3),true,(338531/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(79351/250000)⟩, ⟨areaIndex (0,2,8),true,(65727/200000)⟩, ⟨areaIndex (0,1,4),true,(190353/500000)⟩,
   ⟨areaIndex (2,4,8),true,(69551/500000)⟩, ⟨areaIndex (1,3,8),true,(34617/200000)⟩, ⟨areaIndex (1,4,7),true,(67487/500000)⟩,
   ⟨areaIndex (0,1,8),true,(97353/500000)⟩, ⟨areaIndex (5,7,8),true,(147727/1000000)⟩, ⟨areaIndex (0,3,7),true,(43647/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[156, 154, 10],⟨areaIndex (2,5,8),true,(333727/1000000)⟩⟩, .regular ⟨.polynomial 19,[151, 44, 11],⟨areaIndex (3,5,7),true,(1859/5000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 48, 12],⟨areaIndex (4,5,7),true,(351769/1000000)⟩⟩, .regular ⟨.polynomial 21,[33],⟨areaIndex (2,4,9),false,(150753/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(338531/1000000)⟩⟩, .regular ⟨.polynomial 24,[35],⟨areaIndex (2,3,4),false,(150753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[152, 169, 181, 15, 21, 1, 139],⟨areaIndex (2,5,8),false,(147533/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[153, 170, 182, 16, 24, 31, 158],⟨areaIndex (3,8,9),true,(6843/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[153, 170, 181, 47, 187, 24, 159],⟨areaIndex (3,4,7),true,(64191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[150, 159, 23, 186, 48, 174, 22],⟨areaIndex (1,7,8),true,(53413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[150, 29, 175, 30, 15, 42, 189],⟨areaIndex (0,4,7),true,(356903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[151, 30, 176, 31, 20, 15, 188],⟨areaIndex (0,7,8),true,(29253/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(29253/200000)⟩, ⟨areaIndex (0,4,7),true,(356903/1000000)⟩, ⟨areaIndex (1,7,8),true,(53413/500000)⟩,
   ⟨areaIndex (3,4,7),true,(64191/500000)⟩, ⟨areaIndex (3,8,9),true,(6843/50000)⟩, ⟨areaIndex (2,5,8),false,(147533/250000)⟩,
   ⟨areaIndex (2,3,4),false,(150753/500000)⟩, ⟨areaIndex (1,2,5),true,(338531/1000000)⟩, ⟨areaIndex (2,4,9),false,(150753/500000)⟩,
   ⟨areaIndex (4,5,7),true,(351769/1000000)⟩, ⟨areaIndex (3,5,7),true,(1859/5000)⟩, ⟨areaIndex (2,5,8),true,(333727/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[152, 31, 177, 32, 175, 18, 164],⟨areaIndex (4,7,8),true,(99177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[118, 167, 3, 33, 37, 172, 5],⟨areaIndex (3,7,9),true,(32979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[150, 26, 55, 177, 179, 5, 12],⟨areaIndex (3,7,8),true,(663/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[123, 165, 14, 48, 30, 18],⟨areaIndex (0,5,8),true,(134497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[124, 166, 15, 49, 11, 182],⟨areaIndex (1,5,8),true,(257709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[125, 167, 16, 50, 47, 170],⟨areaIndex (4,5,8),true,(105839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[151, 15, 174, 36, 206, 23, 204],⟨areaIndex (0,1,7),true,(2467/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[152, 16, 175, 37, 51, 34],⟨areaIndex (0,2,7),true,(24821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[153, 2, 19, 26, 208, 25, 206],⟨areaIndex (0,1,8),true,(201913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[14, 31, 175, 177, 16, 22],⟨areaIndex (1,2,7),true,(49901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[15, 32, 176, 178, 53, 55],⟨areaIndex (2,3,7),true,(37201/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 33, 177, 179, 53, 29],⟨areaIndex (2,4,7),true,(65999/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(65999/500000)⟩, ⟨areaIndex (2,3,7),true,(37201/250000)⟩, ⟨areaIndex (1,2,7),true,(49901/500000)⟩,
   ⟨areaIndex (0,1,8),true,(201913/1000000)⟩, ⟨areaIndex (0,2,7),true,(24821/250000)⟩, ⟨areaIndex (0,1,7),true,(2467/20000)⟩,
   ⟨areaIndex (4,5,8),true,(105839/1000000)⟩, ⟨areaIndex (1,5,8),true,(257709/1000000)⟩, ⟨areaIndex (0,5,8),true,(134497/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(663/5000)⟩, ⟨areaIndex (3,7,9),true,(32979/250000)⟩, ⟨areaIndex (4,7,8),true,(99177/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 34, 11, 6, 185, 55, 1],⟨areaIndex (2,3,8),true,(5391/25000)⟩⟩, .regular ⟨.polynomial 25,[179, 12],⟨areaIndex (0,2,4),true,(699027/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[180, 11],⟨areaIndex (2,3,5),true,(14649/20000)⟩⟩, .regular ⟨.polynomial 27,[181, 14],⟨areaIndex (2,4,5),true,(699027/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 203, 191],⟨areaIndex (0,1,4),true,(387913/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 40, 6],⟨areaIndex (0,2,3),true,(105669/250000)⟩⟩,
   .regular ⟨.polynomial 30,[207, 14, 180],⟨areaIndex (0,3,5),true,(320497/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 39, 7],⟨areaIndex (1,2,4),true,(183387/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 22, 186],⟨areaIndex (1,2,8),true,(74907/250000)⟩⟩, .regular ⟨.polynomial 32,[198, 195, 19],⟨areaIndex (1,3,9),true,(79479/250000)⟩⟩,
   .regular ⟨.polynomial 33,[142, 11, 190],⟨areaIndex (3,5,7),false,(166299/250000)⟩⟩, .regular ⟨.polynomial 34,[185, 20, 45],⟨areaIndex (3,5,7),true,(373327/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(373327/1000000)⟩, ⟨areaIndex (3,5,7),false,(166299/250000)⟩, ⟨areaIndex (1,3,9),true,(79479/250000)⟩,
   ⟨areaIndex (1,2,8),true,(74907/250000)⟩, ⟨areaIndex (1,2,4),true,(183387/500000)⟩, ⟨areaIndex (0,3,5),true,(320497/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(105669/250000)⟩, ⟨areaIndex (0,1,4),true,(387913/1000000)⟩, ⟨areaIndex (2,4,5),true,(699027/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(14649/20000)⟩, ⟨areaIndex (0,2,4),true,(699027/1000000)⟩, ⟨areaIndex (2,3,8),true,(5391/25000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 49,[10, 192, 51, 12, 169],⟨areaIndex (0,2,7),true,(49801/500000)⟩⟩, .regular ⟨.polynomial 50,[32, 191, 4, 193, 30],⟨areaIndex (1,2,7),true,(12571/125000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 192, 13, 194, 31],⟨areaIndex (2,3,7),true,(149411/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 193, 45, 195, 32],⟨areaIndex (2,4,7),true,(66041/500000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 191, 219, 199, 34],⟨areaIndex (0,3,9),true,(216433/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 202, 220, 9, 184],⟨areaIndex (1,3,4),true,(21023/125000)⟩⟩,
   .regular ⟨.polynomial 37,[228, 15, 11, 37, 179],⟨areaIndex (0,2,5),true,(178369/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 193, 12, 42, 151],⟨areaIndex (0,5,8),true,(68107/500000)⟩⟩,
   .regular ⟨.polynomial 39,[39, 8, 210, 200, 152],⟨areaIndex (1,5,7),true,(50371/250000)⟩⟩, .regular ⟨.polynomial 7,[17, 195, 44, 198, 153],⟨areaIndex (4,5,8),true,(52947/500000)⟩⟩,
   .regular ⟨.polynomial 40,[207, 219, 197, 9, 205, 35, 42],⟨areaIndex (0,3,7),true,(177337/1000000)⟩⟩, .regular ⟨.polynomial 10,[203, 54, 201, 213, 46, 212, 187],⟨areaIndex (5,7,8),true,(149131/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(149131/1000000)⟩, ⟨areaIndex (0,3,7),true,(177337/1000000)⟩, ⟨areaIndex (4,5,8),true,(52947/500000)⟩,
   ⟨areaIndex (1,5,7),true,(50371/250000)⟩, ⟨areaIndex (0,5,8),true,(68107/500000)⟩, ⟨areaIndex (0,2,5),true,(178369/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(21023/125000)⟩, ⟨areaIndex (0,3,9),true,(216433/1000000)⟩, ⟨areaIndex (2,4,7),true,(66041/500000)⟩,
   ⟨areaIndex (2,3,7),true,(149411/1000000)⟩, ⟨areaIndex (1,2,7),true,(12571/125000)⟩, ⟨areaIndex (0,2,7),true,(49801/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[6, 204, 39, 43, 213, 20, 156],⟨areaIndex (1,4,7),true,(136837/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 48, 201, 44, 212, 22, 182],⟨areaIndex (1,3,8),true,(176647/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 200, 37, 23, 204, 203, 15],⟨areaIndex (2,4,8),true,(2198/15625)⟩⟩, .regular ⟨.polynomial 52,[14, 39, 205],⟨areaIndex (0,2,8),true,(338867/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[229, 8, 202],⟨areaIndex (0,3,5),true,(161107/500000)⟩⟩, .regular ⟨.polynomial 16,[15, 218, 14],⟨areaIndex (1,2,3),true,(342979/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 44, 208],⟨areaIndex (1,2,8),true,(150197/500000)⟩⟩, .regular ⟨.polynomial 46,[188, 15, 211],⟨areaIndex (4,5,7),false,(131299/200000)⟩⟩,
   .regular ⟨.polynomial 18,[212, 210, 8],⟨areaIndex (2,5,8),true,(335131/1000000)⟩⟩, .regular ⟨.polynomial 19,[207, 42, 9],⟨areaIndex (3,5,7),true,(374731/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 45, 10],⟨areaIndex (4,5,7),true,(177101/500000)⟩⟩, .regular ⟨.polynomial 21,[31],⟨areaIndex (2,4,9),false,(300973/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(300973/1000000)⟩, ⟨areaIndex (4,5,7),true,(177101/500000)⟩, ⟨areaIndex (3,5,7),true,(374731/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(335131/1000000)⟩, ⟨areaIndex (4,5,7),false,(131299/200000)⟩, ⟨areaIndex (1,2,8),true,(150197/500000)⟩,
   ⟨areaIndex (1,2,3),true,(342979/1000000)⟩, ⟨areaIndex (0,3,5),true,(161107/500000)⟩, ⟨areaIndex (0,2,8),true,(338867/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(2198/15625)⟩, ⟨areaIndex (1,3,8),true,(176647/1000000)⟩, ⟨areaIndex (1,4,7),true,(136837/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(342979/1000000)⟩⟩, .regular ⟨.polynomial 24,[33],⟨areaIndex (2,3,4),false,(300973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[208, 225, 237, 41, 19, 1, 195],⟨areaIndex (2,5,8),false,(588837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[209, 226, 238, 42, 22, 29, 214],⟨areaIndex (3,8,9),true,(68819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[209, 226, 237, 45, 243, 22, 215],⟨areaIndex (3,4,7),true,(128969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[206, 215, 21, 242, 46, 230, 20],⟨areaIndex (1,7,8),true,(107669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[206, 27, 231, 28, 37, 40, 245],⟨areaIndex (0,4,7),true,(358733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[207, 28, 232, 29, 46, 15, 244],⟨areaIndex (0,7,8),true,(29879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[208, 29, 233, 30, 231, 17, 220],⟨areaIndex (4,7,8),true,(24847/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[174, 223, 3, 31, 35, 228, 5],⟨areaIndex (3,7,9),true,(132443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[206, 24, 53, 233, 235, 5, 12],⟨areaIndex (3,7,8),true,(26647/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[179, 221, 14, 46, 28, 18],⟨areaIndex (0,5,8),true,(27469/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(27469/200000)⟩, ⟨areaIndex (3,7,8),true,(26647/200000)⟩, ⟨areaIndex (3,7,9),true,(132443/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(24847/250000)⟩, ⟨areaIndex (0,7,8),true,(29879/200000)⟩, ⟨areaIndex (0,4,7),true,(358733/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(107669/1000000)⟩, ⟨areaIndex (3,4,7),true,(128969/1000000)⟩, ⟨areaIndex (3,8,9),true,(68819/500000)⟩,
   ⟨areaIndex (2,5,8),false,(588837/1000000)⟩, ⟨areaIndex (2,3,4),false,(300973/1000000)⟩, ⟨areaIndex (1,2,5),true,(342979/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[180, 222, 15, 47, 11, 238],⟨areaIndex (1,5,8),true,(259103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[181, 223, 16, 48, 45, 226],⟨areaIndex (4,5,8),true,(53019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[207, 15, 230, 34, 262, 45, 260],⟨areaIndex (0,1,7),true,(124111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[208, 16, 231, 35, 49, 32],⟨areaIndex (0,2,7),true,(50233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[209, 2, 19, 25, 264, 47, 262],⟨areaIndex (0,1,8),true,(205111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[14, 29, 231, 233, 16, 22],⟨areaIndex (1,2,7),true,(101613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[15, 30, 232, 234, 51, 53],⟨areaIndex (2,3,7),true,(149739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 31, 233, 235, 51, 28],⟨areaIndex (2,4,7),true,(6631/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 32, 11, 6, 241, 53, 1],⟨areaIndex (2,3,8),true,(216439/1000000)⟩⟩, .regular ⟨.polynomial 25,[235, 12],⟨areaIndex (0,2,4),true,(349619/500000)⟩⟩,
   .regular ⟨.polynomial 26,[236, 11],⟨areaIndex (2,3,5),true,(146617/200000)⟩⟩, .regular ⟨.polynomial 27,[237, 14],⟨areaIndex (2,4,5),true,(349619/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(349619/500000)⟩, ⟨areaIndex (2,3,5),true,(146617/200000)⟩, ⟨areaIndex (0,2,4),true,(349619/500000)⟩,
   ⟨areaIndex (2,3,8),true,(216439/1000000)⟩, ⟨areaIndex (2,4,7),true,(6631/50000)⟩, ⟨areaIndex (2,3,7),true,(149739/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(101613/1000000)⟩, ⟨areaIndex (0,1,8),true,(205111/1000000)⟩, ⟨areaIndex (0,2,7),true,(50233/500000)⟩,
   ⟨areaIndex (0,1,7),true,(124111/1000000)⟩, ⟨areaIndex (4,5,8),true,(53019/500000)⟩, ⟨areaIndex (1,5,8),true,(259103/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[7, 259, 247],⟨areaIndex (0,1,4),true,(391111/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 38, 6],⟨areaIndex (0,2,3),true,(213771/500000)⟩⟩,
   .regular ⟨.polynomial 30,[263, 14, 236],⟨areaIndex (0,3,5),true,(64669/200000)⟩⟩, .regular ⟨.polynomial 48,[9, 38, 7],⟨areaIndex (1,2,4),true,(37107/100000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 22, 242],⟨areaIndex (1,2,8),true,(151141/500000)⟩⟩, .regular ⟨.polynomial 32,[254, 251, 19],⟨areaIndex (1,3,9),true,(318443/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[198, 11, 246],⟨areaIndex (3,5,7),false,(664261/1000000)⟩⟩, .regular ⟨.polynomial 34,[241, 20, 43],⟨areaIndex (3,5,7),true,(187683/500000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 248, 49, 12, 225],⟨areaIndex (0,2,7),true,(100597/1000000)⟩⟩, .regular ⟨.polynomial 50,[32, 247, 4, 249, 30],⟨areaIndex (1,2,7),true,(101911/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 248, 13, 250, 31],⟨areaIndex (2,3,7),true,(74983/500000)⟩⟩, .regular ⟨.polynomial 3,[11, 249, 44, 251, 32],⟨areaIndex (2,4,7),true,(66327/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(66327/500000)⟩, ⟨areaIndex (2,3,7),true,(74983/500000)⟩, ⟨areaIndex (1,2,7),true,(101911/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(100597/1000000)⟩, ⟨areaIndex (3,5,7),true,(187683/500000)⟩, ⟨areaIndex (3,5,7),false,(664261/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(318443/1000000)⟩, ⟨areaIndex (1,2,8),true,(151141/500000)⟩, ⟨areaIndex (1,2,4),true,(37107/100000)⟩,
   ⟨areaIndex (0,3,5),true,(64669/200000)⟩, ⟨areaIndex (0,2,3),true,(213771/500000)⟩, ⟨areaIndex (0,1,4),true,(391111/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[10, 247, 275, 255, 34],⟨areaIndex (0,3,9),true,(218319/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 258, 276, 9, 240],⟨areaIndex (1,3,4),true,(169973/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[284, 15, 11, 37, 235],⟨areaIndex (0,2,5),true,(36171/200000)⟩⟩, .regular ⟨.polynomial 38,[0, 249, 12, 42, 207],⟨areaIndex (0,5,8),true,(69009/500000)⟩⟩,
   .regular ⟨.polynomial 39,[39, 8, 266, 256, 208],⟨areaIndex (1,5,7),true,(102043/500000)⟩⟩, .regular ⟨.polynomial 7,[17, 251, 44, 254, 209],⟨areaIndex (4,5,8),true,(106059/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[263, 275, 253, 9, 261, 35, 42],⟨areaIndex (0,3,7),true,(44631/250000)⟩⟩, .regular ⟨.polynomial 10,[259, 53, 257, 269, 46, 268, 243],⟨areaIndex (5,7,8),true,(37449/250000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 260, 39, 43, 269, 20, 212],⟨areaIndex (1,4,7),true,(68947/500000)⟩⟩, .regular ⟨.polynomial 43,[7, 48, 257, 44, 268, 22, 238],⟨areaIndex (1,3,8),true,(44533/250000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 256, 37, 23, 260, 259, 15],⟨areaIndex (2,4,8),true,(70639/500000)⟩⟩, .regular ⟨.polynomial 52,[14, 39, 261],⟨areaIndex (0,2,8),true,(21437/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(21437/62500)⟩, ⟨areaIndex (2,4,8),true,(70639/500000)⟩, ⟨areaIndex (1,3,8),true,(44533/250000)⟩,
   ⟨areaIndex (1,4,7),true,(68947/500000)⟩, ⟨areaIndex (5,7,8),true,(37449/250000)⟩, ⟨areaIndex (0,3,7),true,(44631/250000)⟩,
   ⟨areaIndex (4,5,8),true,(106059/1000000)⟩, ⟨areaIndex (1,5,7),true,(102043/500000)⟩, ⟨areaIndex (0,5,8),true,(69009/500000)⟩,
   ⟨areaIndex (0,2,5),true,(36171/200000)⟩, ⟨areaIndex (1,3,4),true,(169973/1000000)⟩, ⟨areaIndex (0,3,9),true,(218319/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 45,[285, 8, 258],⟨areaIndex (0,3,5),true,(162009/500000)⟩⟩, .regular ⟨.polynomial 16,[15, 274, 14],⟨areaIndex (1,2,3),true,(344877/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 44, 264],⟨areaIndex (1,2,8),true,(15129/50000)⟩⟩, .regular ⟨.polynomial 46,[244, 15, 267],⟨areaIndex (4,5,7),false,(655923/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[268, 266, 8],⟨areaIndex (2,5,8),true,(83949/250000)⟩⟩, .regular ⟨.polynomial 19,[263, 42, 9],⟨areaIndex (3,5,7),true,(376031/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 45, 10],⟨areaIndex (4,5,7),true,(355243/1000000)⟩⟩, .regular ⟨.polynomial 21,[31],⟨areaIndex (2,4,9),false,(150381/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(344877/1000000)⟩⟩, .regular ⟨.polynomial 24,[33],⟨areaIndex (2,3,4),false,(150381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[264, 281, 293, 41, 19, 1, 251],⟨areaIndex (2,5,8),false,(147069/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[265, 282, 294, 42, 22, 29, 270],⟨areaIndex (3,8,9),true,(137947/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(137947/1000000)⟩, ⟨areaIndex (2,5,8),false,(147069/250000)⟩, ⟨areaIndex (2,3,4),false,(150381/500000)⟩,
   ⟨areaIndex (1,2,5),true,(344877/1000000)⟩, ⟨areaIndex (2,4,9),false,(150381/500000)⟩, ⟨areaIndex (4,5,7),true,(355243/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(376031/1000000)⟩, ⟨areaIndex (2,5,8),true,(83949/250000)⟩, ⟨areaIndex (4,5,7),false,(655923/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(15129/50000)⟩, ⟨areaIndex (1,2,3),true,(344877/1000000)⟩, ⟨areaIndex (0,3,5),true,(162009/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[265, 282, 293, 45, 299, 22, 271],⟨areaIndex (3,4,7),true,(25843/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[262, 271, 21, 298, 46, 286, 20],⟨areaIndex (1,7,8),true,(4321/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[262, 27, 287, 28, 37, 40, 301],⟨areaIndex (0,4,7),true,(17977/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[263, 28, 288, 29, 46, 15, 300],⟨areaIndex (0,7,8),true,(75363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[264, 29, 289, 30, 287, 17, 276],⟨areaIndex (4,7,8),true,(99469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[230, 279, 3, 31, 35, 284, 5],⟨areaIndex (3,7,9),true,(132661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[262, 24, 53, 289, 291, 5, 12],⟨areaIndex (3,7,8),true,(133501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[235, 277, 14, 46, 28, 18],⟨areaIndex (0,5,8),true,(17313/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[236, 278, 15, 47, 11, 294],⟨areaIndex (1,5,8),true,(129871/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[237, 279, 16, 48, 45, 282],⟨areaIndex (4,5,8),true,(6633/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[263, 15, 286, 34, 318, 45, 316],⟨areaIndex (0,1,7),true,(3889/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[264, 16, 287, 35, 49, 32],⟨areaIndex (0,2,7),true,(50489/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(50489/500000)⟩, ⟨areaIndex (0,1,7),true,(3889/31250)⟩, ⟨areaIndex (4,5,8),true,(6633/62500)⟩,
   ⟨areaIndex (1,5,8),true,(129871/500000)⟩, ⟨areaIndex (0,5,8),true,(17313/125000)⟩, ⟨areaIndex (3,7,8),true,(133501/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(132661/1000000)⟩, ⟨areaIndex (4,7,8),true,(99469/1000000)⟩, ⟨areaIndex (0,7,8),true,(75363/500000)⟩,
   ⟨areaIndex (0,4,7),true,(17977/50000)⟩, ⟨areaIndex (1,7,8),true,(4321/40000)⟩, ⟨areaIndex (3,4,7),true,(25843/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[265, 2, 19, 25, 320, 47, 318],⟨areaIndex (0,1,8),true,(206551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[14, 29, 287, 289, 16, 22],⟨areaIndex (1,2,7),true,(20471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[15, 30, 288, 290, 51, 53],⟨areaIndex (2,3,7),true,(150109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 31, 289, 291, 51, 28],⟨areaIndex (2,4,7),true,(33219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 32, 11, 6, 297, 53, 1],⟨areaIndex (2,3,8),true,(216761/1000000)⟩⟩, .regular ⟨.polynomial 25,[291, 12],⟨areaIndex (0,2,4),true,(699319/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[292, 11],⟨areaIndex (2,3,5),true,(733351/1000000)⟩⟩, .regular ⟨.polynomial 27,[293, 14],⟨areaIndex (2,4,5),true,(699319/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 315, 303],⟨areaIndex (0,1,4),true,(392551/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 38, 6],⟨areaIndex (0,2,3),true,(429611/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[319, 14, 292],⟨areaIndex (0,3,5),true,(40563/125000)⟩⟩, .regular ⟨.polynomial 48,[9, 38, 7],⟨areaIndex (1,2,4),true,(597/1600)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(597/1600)⟩, ⟨areaIndex (0,3,5),true,(40563/125000)⟩, ⟨areaIndex (0,2,3),true,(429611/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(392551/1000000)⟩, ⟨areaIndex (2,4,5),true,(699319/1000000)⟩, ⟨areaIndex (2,3,5),true,(733351/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(699319/1000000)⟩, ⟨areaIndex (2,3,8),true,(216761/1000000)⟩, ⟨areaIndex (2,4,7),true,(33219/250000)⟩,
   ⟨areaIndex (2,3,7),true,(150109/1000000)⟩, ⟨areaIndex (1,2,7),true,(20471/200000)⟩, ⟨areaIndex (0,1,8),true,(206551/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 31,[10, 22, 298],⟨areaIndex (1,2,8),true,(15169/50000)⟩⟩, .regular ⟨.polynomial 32,[310, 307, 19],⟨areaIndex (1,3,9),true,(318661/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[254, 11, 302],⟨areaIndex (3,5,7),false,(663891/1000000)⟩⟩, .regular ⟨.polynomial 34,[297, 20, 43],⟨areaIndex (3,5,7),true,(376297/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 304, 49, 12, 281],⟨areaIndex (0,2,7),true,(12629/125000)⟩⟩, .regular ⟨.polynomial 50,[32, 303, 4, 305, 30],⟨areaIndex (1,2,7),true,(51241/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 304, 13, 306, 31],⟨areaIndex (2,3,7),true,(75101/500000)⟩⟩, .regular ⟨.polynomial 3,[11, 305, 44, 307, 32],⟨areaIndex (2,4,7),true,(132889/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 303, 331, 311, 34],⟨areaIndex (0,3,9),true,(27389/125000)⟩⟩, .regular ⟨.polynomial 51,[12, 314, 332, 9, 296],⟨areaIndex (1,3,4),true,(170817/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[340, 15, 11, 37, 291],⟨areaIndex (0,2,5),true,(181903/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 305, 12, 42, 263],⟨areaIndex (0,5,8),true,(138791/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(138791/1000000)⟩, ⟨areaIndex (0,2,5),true,(181903/1000000)⟩, ⟨areaIndex (1,3,4),true,(170817/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(27389/125000)⟩, ⟨areaIndex (2,4,7),true,(132889/1000000)⟩, ⟨areaIndex (2,3,7),true,(75101/500000)⟩,
   ⟨areaIndex (1,2,7),true,(51241/500000)⟩, ⟨areaIndex (0,2,7),true,(12629/125000)⟩, ⟨areaIndex (3,5,7),true,(376297/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(663891/1000000)⟩, ⟨areaIndex (1,3,9),true,(318661/1000000)⟩, ⟨areaIndex (1,2,8),true,(15169/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[39, 8, 322, 312, 264],⟨areaIndex (1,5,7),true,(8209/40000)⟩⟩, .regular ⟨.polynomial 7,[17, 307, 44, 310, 265],⟨areaIndex (4,5,8),true,(13267/125000)⟩⟩,
   .regular ⟨.polynomial 40,[319, 331, 309, 9, 317, 35, 42],⟨areaIndex (0,3,7),true,(179033/1000000)⟩⟩, .regular ⟨.polynomial 10,[315, 53, 313, 325, 46, 324, 299],⟨areaIndex (5,7,8),true,(37521/250000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 316, 39, 43, 325, 20, 268],⟨areaIndex (1,4,7),true,(8647/62500)⟩⟩, .regular ⟨.polynomial 43,[7, 48, 313, 44, 324, 22, 294],⟨areaIndex (1,3,8),true,(17881/100000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 312, 37, 23, 316, 315, 15],⟨areaIndex (2,4,8),true,(141519/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 39, 317],⟨areaIndex (0,2,8),true,(172379/500000)⟩⟩,
   .regular ⟨.polynomial 45,[341, 8, 314],⟨areaIndex (0,3,5),true,(324791/1000000)⟩⟩, .regular ⟨.polynomial 16,[15, 330, 14],⟨areaIndex (1,2,3),true,(86421/250000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 44, 320],⟨areaIndex (1,2,8),true,(303507/1000000)⟩⟩, .regular ⟨.polynomial 46,[300, 15, 323],⟨areaIndex (4,5,7),false,(81961/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(81961/125000)⟩, ⟨areaIndex (1,2,8),true,(303507/1000000)⟩, ⟨areaIndex (1,2,3),true,(86421/250000)⟩,
   ⟨areaIndex (0,3,5),true,(324791/1000000)⟩, ⟨areaIndex (0,2,8),true,(172379/500000)⟩, ⟨areaIndex (2,4,8),true,(141519/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(17881/100000)⟩, ⟨areaIndex (1,4,7),true,(8647/62500)⟩, ⟨areaIndex (5,7,8),true,(37521/250000)⟩,
   ⟨areaIndex (0,3,7),true,(179033/1000000)⟩, ⟨areaIndex (4,5,8),true,(13267/125000)⟩, ⟨areaIndex (1,5,7),true,(8209/40000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 18,[324, 322, 8],⟨areaIndex (2,5,8),true,(84021/250000)⟩⟩, .regular ⟨.polynomial 19,[319, 42, 9],⟨areaIndex (3,5,7),true,(75317/200000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 45, 10],⟨areaIndex (4,5,7),true,(355689/1000000)⟩⟩, .regular ⟨.polynomial 21,[31],⟨areaIndex (2,4,9),false,(300681/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(86421/250000)⟩⟩, .regular ⟨.polynomial 24,[33],⟨areaIndex (2,3,4),false,(300681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[320, 337, 349, 41, 19, 1, 307],⟨areaIndex (2,5,8),false,(294019/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[321, 338, 350, 42, 22, 29, 326],⟨areaIndex (3,8,9),true,(34519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[321, 338, 349, 45, 355, 22, 327],⟨areaIndex (3,4,7),true,(129331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[318, 327, 21, 354, 46, 342, 20],⟨areaIndex (1,7,8),true,(108181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[318, 27, 343, 28, 37, 40, 357],⟨areaIndex (0,4,7),true,(3599/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[319, 28, 344, 29, 46, 15, 356],⟨areaIndex (0,7,8),true,(9457/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(9457/62500)⟩, ⟨areaIndex (0,4,7),true,(3599/10000)⟩, ⟨areaIndex (1,7,8),true,(108181/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(129331/1000000)⟩, ⟨areaIndex (3,8,9),true,(34519/250000)⟩, ⟨areaIndex (2,5,8),false,(294019/500000)⟩,
   ⟨areaIndex (2,3,4),false,(300681/1000000)⟩, ⟨areaIndex (1,2,5),true,(86421/250000)⟩, ⟨areaIndex (2,4,9),false,(300681/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(355689/1000000)⟩, ⟨areaIndex (3,5,7),true,(75317/200000)⟩, ⟨areaIndex (2,5,8),true,(84021/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[320, 29, 345, 30, 343, 17, 332],⟨areaIndex (4,7,8),true,(99501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[286, 335, 3, 31, 35, 340, 5],⟨areaIndex (3,7,9),true,(8297/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[318, 24, 53, 345, 347, 5, 12],⟨areaIndex (3,7,8),true,(6681/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[291, 333, 14, 46, 28, 18],⟨areaIndex (0,5,8),true,(139001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[292, 334, 15, 47, 11, 350],⟨areaIndex (1,5,8),true,(260017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[293, 335, 16, 48, 45, 338],⟨areaIndex (4,5,8),true,(21233/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[319, 15, 342, 34, 374, 45, 372],⟨areaIndex (0,1,7),true,(623/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[320, 16, 343, 35, 49, 32],⟨areaIndex (0,2,7),true,(101193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[321, 2, 19, 25, 376, 47, 374],⟨areaIndex (0,1,8),true,(207197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[14, 29, 343, 345, 16, 22],⟨areaIndex (1,2,7),true,(102671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[15, 30, 344, 346, 51, 53],⟨areaIndex (2,3,7),true,(150263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 31, 345, 347, 51, 28],⟨areaIndex (2,4,7),true,(132981/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(132981/1000000)⟩, ⟨areaIndex (2,3,7),true,(150263/1000000)⟩, ⟨areaIndex (1,2,7),true,(102671/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(207197/1000000)⟩, ⟨areaIndex (0,2,7),true,(101193/1000000)⟩, ⟨areaIndex (0,1,7),true,(623/5000)⟩,
   ⟨areaIndex (4,5,8),true,(21233/200000)⟩, ⟨areaIndex (1,5,8),true,(260017/1000000)⟩, ⟨areaIndex (0,5,8),true,(139001/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(6681/50000)⟩, ⟨areaIndex (3,7,9),true,(8297/62500)⟩, ⟨areaIndex (4,7,8),true,(99501/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 32, 11, 6, 353, 53, 1],⟨areaIndex (2,3,8),true,(216893/1000000)⟩⟩, .regular ⟨.polynomial 25,[347, 12],⟨areaIndex (0,2,4),true,(699351/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[348, 11],⟨areaIndex (2,3,5),true,(73347/100000)⟩⟩, .regular ⟨.polynomial 27,[349, 14],⟨areaIndex (2,4,5),true,(699351/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 371, 359],⟨areaIndex (0,1,4),true,(393197/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 38, 6],⟨areaIndex (0,2,3),true,(430489/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[375, 14, 348],⟨areaIndex (0,3,5),true,(325001/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 38, 7],⟨areaIndex (1,2,4),true,(93501/250000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 22, 354],⟨areaIndex (1,2,8),true,(75963/250000)⟩⟩, .regular ⟨.polynomial 32,[366, 363, 19],⟨areaIndex (1,3,9),true,(9961/31250)⟩⟩,
   .regular ⟨.polynomial 33,[310, 11, 358],⟨areaIndex (3,5,7),false,(663737/1000000)⟩⟩, .regular ⟨.polynomial 34,[353, 20, 43],⟨areaIndex (3,5,7),true,(5886/15625)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(5886/15625)⟩, ⟨areaIndex (3,5,7),false,(663737/1000000)⟩, ⟨areaIndex (1,3,9),true,(9961/31250)⟩,
   ⟨areaIndex (1,2,8),true,(75963/250000)⟩, ⟨areaIndex (1,2,4),true,(93501/250000)⟩, ⟨areaIndex (0,3,5),true,(325001/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(430489/1000000)⟩, ⟨areaIndex (0,1,4),true,(393197/1000000)⟩, ⟨areaIndex (2,4,5),true,(699351/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(73347/100000)⟩, ⟨areaIndex (0,2,4),true,(699351/1000000)⟩, ⟨areaIndex (2,3,8),true,(216893/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 49,[10, 360, 49, 12, 337],⟨areaIndex (0,2,7),true,(20243/200000)⟩⟩, .regular ⟨.polynomial 50,[32, 359, 4, 361, 30],⟨areaIndex (1,2,7),true,(51363/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 360, 13, 362, 31],⟨areaIndex (2,3,7),true,(75151/500000)⟩⟩, .regular ⟨.polynomial 3,[11, 361, 44, 363, 32],⟨areaIndex (2,4,7),true,(66493/500000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 359, 387, 367, 34],⟨areaIndex (0,3,9),true,(219443/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 370, 388, 9, 352],⟨areaIndex (1,3,4),true,(85591/500000)⟩⟩,
   .regular ⟨.polynomial 37,[396, 15, 11, 37, 347],⟨areaIndex (0,2,5),true,(11397/62500)⟩⟩, .regular ⟨.polynomial 38,[0, 361, 12, 42, 319],⟨areaIndex (0,5,8),true,(34781/250000)⟩⟩,
   .regular ⟨.polynomial 39,[39, 8, 378, 368, 320],⟨areaIndex (1,5,7),true,(41143/200000)⟩⟩, .regular ⟨.polynomial 7,[17, 363, 44, 366, 321],⟨areaIndex (4,5,8),true,(106169/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[375, 387, 365, 9, 373, 35, 42],⟨areaIndex (0,3,7),true,(179249/1000000)⟩⟩, .regular ⟨.polynomial 10,[371, 53, 369, 381, 46, 380, 355],⟨areaIndex (5,7,8),true,(75107/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(75107/500000)⟩, ⟨areaIndex (0,3,7),true,(179249/1000000)⟩, ⟨areaIndex (4,5,8),true,(106169/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(41143/200000)⟩, ⟨areaIndex (0,5,8),true,(34781/250000)⟩, ⟨areaIndex (0,2,5),true,(11397/62500)⟩,
   ⟨areaIndex (1,3,4),true,(85591/500000)⟩, ⟨areaIndex (0,3,9),true,(219443/1000000)⟩, ⟨areaIndex (2,4,7),true,(66493/500000)⟩,
   ⟨areaIndex (2,3,7),true,(75151/500000)⟩, ⟨areaIndex (1,2,7),true,(51363/500000)⟩, ⟨areaIndex (0,2,7),true,(20243/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 42,[6, 372, 39, 43, 381, 20, 324],⟨areaIndex (1,4,7),true,(17319/125000)⟩⟩, .regular ⟨.polynomial 43,[7, 48, 369, 44, 380, 22, 350],⟨areaIndex (1,3,8),true,(89551/500000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 368, 37, 23, 372, 371, 15],⟨areaIndex (2,4,8),true,(70809/500000)⟩⟩, .regular ⟨.polynomial 52,[14, 39, 373],⟨areaIndex (0,2,8),true,(345527/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[397, 8, 370],⟨areaIndex (0,3,5),true,(81281/250000)⟩⟩, .regular ⟨.polynomial 16,[15, 386, 14],⟨areaIndex (1,2,3),true,(86507/250000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 44, 376],⟨areaIndex (1,2,8),true,(303907/1000000)⟩⟩, .regular ⟨.polynomial 46,[356, 15, 379],⟨areaIndex (4,5,7),false,(655591/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[380, 378, 8],⟨areaIndex (2,5,8),true,(168107/500000)⟩⟩, .regular ⟨.polynomial 19,[375, 42, 9],⟨areaIndex (3,5,7),true,(188417/500000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 45, 10],⟨areaIndex (4,5,7),true,(88971/250000)⟩⟩, .regular ⟨.polynomial 21,[31],⟨areaIndex (2,4,9),false,(300649/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(300649/1000000)⟩, ⟨areaIndex (4,5,7),true,(88971/250000)⟩, ⟨areaIndex (3,5,7),true,(188417/500000)⟩,
   ⟨areaIndex (2,5,8),true,(168107/500000)⟩, ⟨areaIndex (4,5,7),false,(655591/1000000)⟩, ⟨areaIndex (1,2,8),true,(303907/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(86507/250000)⟩, ⟨areaIndex (0,3,5),true,(81281/250000)⟩, ⟨areaIndex (0,2,8),true,(345527/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70809/500000)⟩, ⟨areaIndex (1,3,8),true,(89551/500000)⟩, ⟨areaIndex (1,4,7),true,(17319/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(86507/250000)⟩⟩, .regular ⟨.polynomial 24,[33],⟨areaIndex (2,3,4),false,(300649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[376, 393, 405, 41, 19, 1, 363],⟨areaIndex (2,5,8),false,(18373/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[377, 394, 406, 42, 22, 29, 382],⟨areaIndex (3,8,9),true,(13813/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[377, 394, 405, 45, 411, 22, 383],⟨areaIndex (3,4,7),true,(64691/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[374, 383, 21, 410, 46, 398, 20],⟨areaIndex (1,7,8),true,(108249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[374, 27, 399, 28, 37, 40, 413],⟨areaIndex (0,4,7),true,(360061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[375, 28, 400, 29, 46, 15, 412],⟨areaIndex (0,7,8),true,(37893/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[376, 29, 401, 30, 399, 17, 388],⟨areaIndex (4,7,8),true,(19903/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[342, 391, 3, 31, 35, 396, 5],⟨areaIndex (3,7,9),true,(132791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[374, 24, 53, 401, 403, 5, 12],⟨areaIndex (3,7,8),true,(133673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[347, 389, 14, 46, 28, 18],⟨areaIndex (0,5,8),true,(139217/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(139217/1000000)⟩, ⟨areaIndex (3,7,8),true,(133673/1000000)⟩, ⟨areaIndex (3,7,9),true,(132791/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(19903/200000)⟩, ⟨areaIndex (0,7,8),true,(37893/250000)⟩, ⟨areaIndex (0,4,7),true,(360061/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(108249/1000000)⟩, ⟨areaIndex (3,4,7),true,(64691/500000)⟩, ⟨areaIndex (3,8,9),true,(13813/100000)⟩,
   ⟨areaIndex (2,5,8),false,(18373/31250)⟩, ⟨areaIndex (2,3,4),false,(300649/1000000)⟩, ⟨areaIndex (1,2,5),true,(86507/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[348, 390, 15, 47, 11, 406],⟨areaIndex (1,5,8),true,(260139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[349, 391, 16, 48, 45, 394],⟨areaIndex (4,5,8),true,(53091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[375, 15, 398, 34, 430, 45, 428],⟨areaIndex (0,1,7),true,(31167/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[376, 16, 399, 35, 49, 32],⟨areaIndex (0,2,7),true,(25321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[377, 2, 19, 25, 432, 47, 430],⟨areaIndex (0,1,8),true,(3242/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[14, 29, 399, 401, 16, 22],⟨areaIndex (1,2,7),true,(102807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[15, 30, 400, 402, 51, 53],⟨areaIndex (2,3,7),true,(18791/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 31, 401, 403, 51, 28],⟨areaIndex (2,4,7),true,(4157/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 32, 11, 6, 409, 53, 1],⟨areaIndex (2,3,8),true,(216951/1000000)⟩⟩, .regular ⟨.polynomial 25,[403, 12],⟨areaIndex (0,2,4),true,(139873/200000)⟩⟩,
   .regular ⟨.polynomial 26,[404, 11],⟨areaIndex (2,3,5),true,(733523/1000000)⟩⟩, .regular ⟨.polynomial 27,[405, 14],⟨areaIndex (2,4,5),true,(139873/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(139873/200000)⟩, ⟨areaIndex (2,3,5),true,(733523/1000000)⟩, ⟨areaIndex (0,2,4),true,(139873/200000)⟩,
   ⟨areaIndex (2,3,8),true,(216951/1000000)⟩, ⟨areaIndex (2,4,7),true,(4157/31250)⟩, ⟨areaIndex (2,3,7),true,(18791/125000)⟩,
   ⟨areaIndex (1,2,7),true,(102807/1000000)⟩, ⟨areaIndex (0,1,8),true,(3242/15625)⟩, ⟨areaIndex (0,2,7),true,(25321/250000)⟩,
   ⟨areaIndex (0,1,7),true,(31167/250000)⟩, ⟨areaIndex (4,5,8),true,(53091/500000)⟩, ⟨areaIndex (1,5,8),true,(260139/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 28,[7, 427, 415],⟨areaIndex (0,1,4),true,(24593/62500)⟩⟩, .regular ⟨.polynomial 47,[9, 38, 6],⟨areaIndex (0,2,3),true,(430861/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[431, 14, 404],⟨areaIndex (0,3,5),true,(325217/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 38, 7],⟨areaIndex (1,2,4),true,(374383/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 22, 410],⟨areaIndex (1,2,8),true,(38007/125000)⟩⟩, .regular ⟨.polynomial 32,[422, 419, 19],⟨areaIndex (1,3,9),true,(318791/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[366, 11, 414],⟨areaIndex (3,5,7),false,(82959/125000)⟩⟩, .regular ⟨.polynomial 34,[409, 20, 43],⟨areaIndex (3,5,7),true,(376887/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 416, 49, 12, 393],⟨areaIndex (0,2,7),true,(101293/1000000)⟩⟩, .regular ⟨.polynomial 50,[32, 415, 4, 417, 30],⟨areaIndex (1,2,7),true,(10283/100000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 416, 13, 418, 31],⟨areaIndex (2,3,7),true,(75173/500000)⟩⟩, .regular ⟨.polynomial 3,[11, 417, 44, 419, 32],⟨areaIndex (2,4,7),true,(133027/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(133027/1000000)⟩, ⟨areaIndex (2,3,7),true,(75173/500000)⟩, ⟨areaIndex (1,2,7),true,(10283/100000)⟩,
   ⟨areaIndex (0,2,7),true,(101293/1000000)⟩, ⟨areaIndex (3,5,7),true,(376887/1000000)⟩, ⟨areaIndex (3,5,7),false,(82959/125000)⟩,
   ⟨areaIndex (1,3,9),true,(318791/1000000)⟩, ⟨areaIndex (1,2,8),true,(38007/125000)⟩, ⟨areaIndex (1,2,4),true,(374383/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(325217/1000000)⟩, ⟨areaIndex (0,2,3),true,(430861/1000000)⟩, ⟨areaIndex (0,1,4),true,(24593/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 36,[10, 415, 443, 423, 34],⟨areaIndex (0,3,9),true,(219581/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 426, 444, 9, 408],⟨areaIndex (1,3,4),true,(171341/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[452, 15, 11, 37, 403],⟨areaIndex (0,2,5),true,(91273/500000)⟩⟩, .regular ⟨.polynomial 38,[0, 417, 12, 42, 375],⟨areaIndex (0,5,8),true,(139271/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[39, 8, 434, 424, 376],⟨areaIndex (1,5,7),true,(25741/125000)⟩⟩, .regular ⟨.polynomial 7,[17, 419, 44, 422, 377],⟨areaIndex (4,5,8),true,(106183/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[431, 443, 421, 9, 429, 35, 42],⟨areaIndex (0,3,7),true,(89671/500000)⟩⟩, .regular ⟨.polynomial 10,[427, 53, 425, 437, 46, 436, 411],⟨areaIndex (5,7,8),true,(15027/100000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 428, 39, 43, 437, 20, 380],⟨areaIndex (1,4,7),true,(69319/500000)⟩⟩, .regular ⟨.polynomial 43,[7, 48, 425, 44, 436, 22, 406],⟨areaIndex (1,3,8),true,(17923/100000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 424, 37, 23, 428, 427, 15],⟨areaIndex (2,4,8),true,(141661/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 39, 429],⟨areaIndex (0,2,8),true,(69173/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(69173/200000)⟩, ⟨areaIndex (2,4,8),true,(141661/1000000)⟩, ⟨areaIndex (1,3,8),true,(17923/100000)⟩,
   ⟨areaIndex (1,4,7),true,(69319/500000)⟩, ⟨areaIndex (5,7,8),true,(15027/100000)⟩, ⟨areaIndex (0,3,7),true,(89671/500000)⟩,
   ⟨areaIndex (4,5,8),true,(106183/1000000)⟩, ⟨areaIndex (1,5,7),true,(25741/125000)⟩, ⟨areaIndex (0,5,8),true,(139271/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(91273/500000)⟩, ⟨areaIndex (1,3,4),true,(171341/1000000)⟩, ⟨areaIndex (0,3,9),true,(219581/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 45,[453, 8, 426],⟨areaIndex (0,3,5),true,(325271/1000000)⟩⟩, .regular ⟨.polynomial 16,[15, 442, 14],⟨areaIndex (1,2,3),true,(5409/15625)⟩⟩,
   .regular ⟨.polynomial 53,[16, 44, 432],⟨areaIndex (1,2,8),true,(304079/1000000)⟩⟩, .regular ⟨.polynomial 46,[412, 15, 435],⟨areaIndex (4,5,7),false,(13111/20000)⟩⟩,
   .regular ⟨.polynomial 18,[436, 434, 8],⟨areaIndex (2,5,8),true,(33627/100000)⟩⟩, .regular ⟨.polynomial 19,[431, 42, 9],⟨areaIndex (3,5,7),true,(376943/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 45, 10],⟨areaIndex (4,5,7),true,(5562/15625)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(5409/15625)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (2,3,4),false,(60127/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[431, 448, 460, 40, 18, 1, 418],⟨areaIndex (2,5,8),false,(146973/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[432, 449, 461, 41, 21, 28, 437],⟨areaIndex (3,8,9),true,(138153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[432, 449, 460, 44, 466, 21, 438],⟨areaIndex (3,4,7),true,(32351/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(32351/250000)⟩, ⟨areaIndex (3,8,9),true,(138153/1000000)⟩, ⟨areaIndex (2,5,8),false,(146973/250000)⟩,
   ⟨areaIndex (2,3,4),false,(60127/200000)⟩, ⟨areaIndex (1,2,5),true,(5409/15625)⟩, ⟨areaIndex (4,5,7),true,(5562/15625)⟩,
   ⟨areaIndex (3,5,7),true,(376943/1000000)⟩, ⟨areaIndex (2,5,8),true,(33627/100000)⟩, ⟨areaIndex (4,5,7),false,(13111/20000)⟩,
   ⟨areaIndex (1,2,8),true,(304079/1000000)⟩, ⟨areaIndex (1,2,3),true,(5409/15625)⟩, ⟨areaIndex (0,3,5),true,(325271/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[429, 438, 20, 465, 45, 453, 19],⟨areaIndex (1,7,8),true,(54139/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[429, 26, 454, 27, 44, 13, 466],⟨areaIndex (0,7,8),true,(151687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[430, 27, 455, 28, 453, 15, 442],⟨areaIndex (4,7,8),true,(311/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[396, 445, 2, 29, 33, 450, 4],⟨areaIndex (3,7,9),true,(16601/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[428, 22, 51, 455, 457, 4, 10],⟨areaIndex (3,7,8),true,(2089/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[401, 443, 12, 44, 26, 16],⟨areaIndex (0,5,8),true,(139311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[402, 444, 13, 45, 10, 460],⟨areaIndex (1,5,8),true,(8131/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[403, 445, 14, 46, 43, 448],⟨areaIndex (4,5,8),true,(106189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[429, 13, 452, 32, 484, 43, 482],⟨areaIndex (0,1,7),true,(124699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[430, 14, 453, 33, 47, 30],⟨areaIndex (0,2,7),true,(101323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[431, 2, 17, 23, 486, 45, 484],⟨areaIndex (0,1,8),true,(103809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[13, 27, 453, 455, 15, 20],⟨areaIndex (1,2,7),true,(20573/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(20573/200000)⟩, ⟨areaIndex (0,1,8),true,(103809/500000)⟩, ⟨areaIndex (0,2,7),true,(101323/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(124699/1000000)⟩, ⟨areaIndex (4,5,8),true,(106189/1000000)⟩, ⟨areaIndex (1,5,8),true,(8131/31250)⟩,
   ⟨areaIndex (0,5,8),true,(139311/1000000)⟩, ⟨areaIndex (3,7,8),true,(2089/15625)⟩, ⟨areaIndex (3,7,9),true,(16601/125000)⟩,
   ⟨areaIndex (4,7,8),true,(311/3125)⟩, ⟨areaIndex (0,7,8),true,(151687/1000000)⟩, ⟨areaIndex (1,7,8),true,(54139/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 28, 454, 456, 49, 51],⟨areaIndex (2,3,7),true,(150357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 29, 455, 457, 49, 26],⟨areaIndex (2,4,7),true,(133043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[22, 30, 11, 6, 463, 51, 1],⟨areaIndex (2,3,8),true,(8679/40000)⟩⟩, .regular ⟨.polynomial 25,[457, 12],⟨areaIndex (0,2,4),true,(69937/100000)⟩⟩,
   .regular ⟨.polynomial 26,[458, 11],⟨areaIndex (2,3,5),true,(366773/500000)⟩⟩, .regular ⟨.polynomial 27,[459, 14],⟨areaIndex (2,4,5),true,(69937/100000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 481, 469],⟨areaIndex (0,1,4),true,(196809/500000)⟩⟩, .regular ⟨.polynomial 47,[9, 36, 6],⟨areaIndex (0,2,3),true,(215511/500000)⟩⟩,
   .regular ⟨.polynomial 30,[485, 14, 458],⟨areaIndex (0,3,5),true,(325311/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 36, 7],⟨areaIndex (1,2,4),true,(187273/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 21, 464],⟨areaIndex (1,2,8),true,(304143/1000000)⟩⟩, .regular ⟨.polynomial 32,[476, 473, 19],⟨areaIndex (1,3,9),true,(39851/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(39851/125000)⟩, ⟨areaIndex (1,2,8),true,(304143/1000000)⟩, ⟨areaIndex (1,2,4),true,(187273/500000)⟩,
   ⟨areaIndex (0,3,5),true,(325311/1000000)⟩, ⟨areaIndex (0,2,3),true,(215511/500000)⟩, ⟨areaIndex (0,1,4),true,(196809/500000)⟩,
   ⟨areaIndex (2,4,5),true,(69937/100000)⟩, ⟨areaIndex (2,3,5),true,(366773/500000)⟩, ⟨areaIndex (0,2,4),true,(69937/100000)⟩,
   ⟨areaIndex (2,3,8),true,(8679/40000)⟩, ⟨areaIndex (2,4,7),true,(133043/1000000)⟩, ⟨areaIndex (2,3,7),true,(150357/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 33,[420, 11, 468],⟨areaIndex (3,5,7),false,(663643/1000000)⟩⟩, .regular ⟨.polynomial 34,[463, 20, 41],⟨areaIndex (3,5,7),true,(188483/500000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 470, 47, 12, 447],⟨areaIndex (0,2,7),true,(101327/1000000)⟩⟩, .regular ⟨.polynomial 50,[31, 469, 4, 471, 29],⟨areaIndex (1,2,7),true,(823/8000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 470, 13, 472, 30],⟨areaIndex (2,3,7),true,(30073/200000)⟩⟩, .regular ⟨.polynomial 3,[11, 471, 42, 473, 31],⟨areaIndex (2,4,7),true,(33261/250000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 469, 497, 477, 33],⟨areaIndex (0,3,9),true,(219641/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 480, 498, 9, 462],⟨areaIndex (1,3,4),true,(17141/100000)⟩⟩,
   .regular ⟨.polynomial 37,[506, 15, 11, 36, 457],⟨areaIndex (0,2,5),true,(182629/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 471, 12, 40, 429],⟨areaIndex (0,5,8),true,(69667/500000)⟩⟩,
   .regular ⟨.polynomial 39,[38, 8, 488, 478, 430],⟨areaIndex (1,5,7),true,(10301/50000)⟩⟩, .regular ⟨.polynomial 7,[17, 473, 42, 476, 431],⟨areaIndex (4,5,8),true,(10619/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(10619/100000)⟩, ⟨areaIndex (1,5,7),true,(10301/50000)⟩, ⟨areaIndex (0,5,8),true,(69667/500000)⟩,
   ⟨areaIndex (0,2,5),true,(182629/1000000)⟩, ⟨areaIndex (1,3,4),true,(17141/100000)⟩, ⟨areaIndex (0,3,9),true,(219641/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(33261/250000)⟩, ⟨areaIndex (2,3,7),true,(30073/200000)⟩, ⟨areaIndex (1,2,7),true,(823/8000)⟩,
   ⟨areaIndex (0,2,7),true,(101327/1000000)⟩, ⟨areaIndex (3,5,7),true,(188483/500000)⟩, ⟨areaIndex (3,5,7),false,(663643/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 10,[480, 50, 478, 490, 43, 489, 464],⟨areaIndex (5,7,8),true,(30059/200000)⟩⟩, .regular ⟨.polynomial 43,[5, 44, 477, 41, 488, 20, 458],⟨areaIndex (1,3,8),true,(35857/200000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 476, 35, 21, 480, 479, 13],⟨areaIndex (2,4,8),true,(141679/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 37, 481],⟨areaIndex (0,2,8),true,(173007/500000)⟩⟩,
   .regular ⟨.polynomial 45,[505, 6, 478],⟨areaIndex (0,3,5),true,(162667/500000)⟩⟩, .regular ⟨.polynomial 16,[13, 494, 12],⟨areaIndex (1,2,3),true,(1082/3125)⟩⟩,
   .regular ⟨.polynomial 53,[14, 41, 484],⟨areaIndex (1,2,8),true,(304153/1000000)⟩⟩, .regular ⟨.polynomial 46,[464, 13, 487],⟨areaIndex (4,5,7),false,(655533/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[488, 486, 7],⟨areaIndex (2,5,8),true,(67259/200000)⟩⟩, .regular ⟨.polynomial 19,[483, 40, 8],⟨areaIndex (3,5,7),true,(376991/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 43, 9],⟨areaIndex (4,5,7),true,(71201/200000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(1082/3125)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(1082/3125)⟩, ⟨areaIndex (4,5,7),true,(71201/200000)⟩, ⟨areaIndex (3,5,7),true,(376991/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(67259/200000)⟩, ⟨areaIndex (4,5,7),false,(655533/1000000)⟩, ⟨areaIndex (1,2,8),true,(304153/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(1082/3125)⟩, ⟨areaIndex (0,3,5),true,(162667/500000)⟩, ⟨areaIndex (0,2,8),true,(173007/500000)⟩,
   ⟨areaIndex (2,4,8),true,(141679/1000000)⟩, ⟨areaIndex (1,3,8),true,(35857/200000)⟩, ⟨areaIndex (5,7,8),true,(30059/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[482, 499, 511, 37, 15, 0, 469],⟨areaIndex (2,5,8),false,(293937/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[483, 500, 512, 38, 18, 25, 488],⟨areaIndex (3,8,9),true,(138163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[483, 500, 511, 41, 517, 18, 489],⟨areaIndex (3,4,7),true,(129413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[480, 489, 17, 516, 42, 504, 16],⟨areaIndex (1,7,8),true,(108291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[480, 23, 505, 24, 41, 12, 517],⟨areaIndex (0,7,8),true,(75869/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[481, 24, 506, 25, 504, 14, 493],⟨areaIndex (4,7,8),true,(99523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[447, 496, 2, 26, 30, 501, 4],⟨areaIndex (3,7,9),true,(26563/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[479, 19, 48, 506, 508, 4, 9],⟨areaIndex (3,7,8),true,(66853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[452, 494, 11, 41, 23, 15],⟨areaIndex (0,5,8),true,(17419/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[453, 495, 12, 42, 39, 498],⟨areaIndex (4,5,8),true,(6637/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[479, 11, 502, 28, 534, 39, 532],⟨areaIndex (0,1,7),true,(124713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[480, 1, 14, 20, 535, 40, 533],⟨areaIndex (0,1,8),true,(51919/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(51919/250000)⟩, ⟨areaIndex (0,1,7),true,(124713/1000000)⟩, ⟨areaIndex (4,5,8),true,(6637/62500)⟩,
   ⟨areaIndex (0,5,8),true,(17419/125000)⟩, ⟨areaIndex (3,7,8),true,(66853/500000)⟩, ⟨areaIndex (3,7,9),true,(26563/200000)⟩,
   ⟨areaIndex (4,7,8),true,(99523/1000000)⟩, ⟨areaIndex (0,7,8),true,(75869/500000)⟩, ⟨areaIndex (1,7,8),true,(108291/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(129413/1000000)⟩, ⟨areaIndex (3,8,9),true,(138163/1000000)⟩, ⟨areaIndex (2,5,8),false,(293937/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[11, 23, 502, 504, 12, 17],⟨areaIndex (1,2,7),true,(10289/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[12, 24, 503, 505, 44, 46],⟨areaIndex (2,3,7),true,(150369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[13, 25, 504, 506, 44, 23],⟨areaIndex (2,4,7),true,(133051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[19, 26, 9, 5, 512, 46, 1],⟨areaIndex (2,3,8),true,(43397/200000)⟩⟩,
   .regular ⟨.polynomial 25,[506, 10],⟨areaIndex (0,2,4),true,(699373/1000000)⟩⟩, .regular ⟨.polynomial 26,[507, 9],⟨areaIndex (2,3,5),true,(183389/250000)⟩⟩,
   .regular ⟨.polynomial 27,[508, 12],⟨areaIndex (2,4,5),true,(699373/1000000)⟩⟩, .regular ⟨.polynomial 54,[8, 528, 517],⟨areaIndex (0,1,9),true,(310713/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[533, 11, 506],⟨areaIndex (0,3,5),true,(40669/125000)⟩⟩, .regular ⟨.polynomial 31,[8, 17, 511],⟨areaIndex (1,2,8),true,(304181/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[523, 520, 15],⟨areaIndex (1,3,9),true,(63763/200000)⟩⟩, .regular ⟨.polynomial 33,[467, 9, 515],⟨areaIndex (3,5,7),false,(663631/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(663631/1000000)⟩, ⟨areaIndex (1,3,9),true,(63763/200000)⟩, ⟨areaIndex (1,2,8),true,(304181/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(40669/125000)⟩, ⟨areaIndex (0,1,9),true,(310713/1000000)⟩, ⟨areaIndex (2,4,5),true,(699373/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(183389/250000)⟩, ⟨areaIndex (0,2,4),true,(699373/1000000)⟩, ⟨areaIndex (2,3,8),true,(43397/200000)⟩,
   ⟨areaIndex (2,4,7),true,(133051/1000000)⟩, ⟨areaIndex (2,3,7),true,(150369/1000000)⟩, ⟨areaIndex (1,2,7),true,(10289/100000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 49,[7, 516, 39, 9, 493],⟨areaIndex (0,2,7),true,(101341/1000000)⟩⟩, .regular ⟨.polynomial 50,[25, 515, 3, 517, 24],⟨areaIndex (1,2,7),true,(51447/500000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 516, 10, 518, 25],⟨areaIndex (2,3,7),true,(37593/250000)⟩⟩, .regular ⟨.polynomial 3,[8, 517, 36, 519, 26],⟨areaIndex (2,4,7),true,(33263/250000)⟩⟩,
   .regular ⟨.polynomial 37,[550, 10, 7, 28, 501],⟨areaIndex (0,2,5),true,(91333/500000)⟩⟩, .regular ⟨.polynomial 38,[0, 515, 8, 32, 473],⟨areaIndex (0,5,8),true,(69681/500000)⟩⟩,
   .regular ⟨.polynomial 10,[522, 40, 520, 532, 33, 531, 506],⟨areaIndex (5,7,8),true,(75153/500000)⟩⟩, .regular ⟨.polynomial 44,[3, 517, 25, 13, 521, 520, 7],⟨areaIndex (2,4,8),true,(141687/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 27, 522],⟨areaIndex (0,2,8),true,(346079/1000000)⟩⟩, .regular ⟨.polynomial 45,[546, 3, 519],⟨areaIndex (0,3,5),true,(162681/500000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 535, 7],⟨areaIndex (1,2,3),true,(173133/500000)⟩⟩, .regular ⟨.polynomial 53,[9, 31, 525],⟨areaIndex (1,2,8),true,(60837/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(60837/200000)⟩, ⟨areaIndex (1,2,3),true,(173133/500000)⟩, ⟨areaIndex (0,3,5),true,(162681/500000)⟩,
   ⟨areaIndex (0,2,8),true,(346079/1000000)⟩, ⟨areaIndex (2,4,8),true,(141687/1000000)⟩, ⟨areaIndex (5,7,8),true,(75153/500000)⟩,
   ⟨areaIndex (0,5,8),true,(69681/500000)⟩, ⟨areaIndex (0,2,5),true,(91333/500000)⟩, ⟨areaIndex (2,4,7),true,(33263/250000)⟩,
   ⟨areaIndex (2,3,7),true,(37593/250000)⟩, ⟨areaIndex (1,2,7),true,(51447/500000)⟩, ⟨areaIndex (0,2,7),true,(101341/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 18,[528, 526, 5],⟨areaIndex (2,5,8),true,(168153/500000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(173133/500000)⟩⟩,
   .regular ⟨.polynomial 24,[19],⟨areaIndex (2,3,4),false,(300627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[521, 538, 550, 27, 10, 1, 508],⟨areaIndex (2,5,8),false,(293933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[484, 526, 3, 24, 2, 542],⟨areaIndex (1,5,8),true,(10409/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 10, 531, 533, 3, 5],⟨areaIndex (1,2,7),true,(1029/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 11, 532, 534, 23, 10],⟨areaIndex (2,4,7),true,(26611/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(26611/200000)⟩, ⟨areaIndex (1,2,7),true,(1029/10000)⟩, ⟨areaIndex (1,5,8),true,(10409/40000)⟩,
   ⟨areaIndex (2,5,8),false,(293933/500000)⟩, ⟨areaIndex (2,3,4),false,(300627/1000000)⟩, ⟨areaIndex (1,2,5),true,(173133/500000)⟩,
   ⟨areaIndex (2,5,8),true,(168153/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(310713/1000000)⟩, ⟨areaIndex (0,2,8),true,(346079/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(162681/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(1029/10000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(63763/200000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(10409/40000)⟩, ⟨areaIndex (2,3,4),false,(300627/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(26611/200000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpppmStage0
