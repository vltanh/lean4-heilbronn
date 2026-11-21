module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((421369/1000000),(907/1000)), ((119863/1000000),(793217/1000000)), ((21133/200000),(17069/25000)), ((10339/31250),(907/1000)), ((71/100),(1)), ((119863/1000000),(186569/250000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(72702751619/125000000000)⟩, ⟨areaIndex (2,4,9),false,(41815510319/62500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩, ⟨areaIndex (1,8,9),false,(10139462791/12500000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(52297248381/125000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(53040259221/125000000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(41800444489/125000000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (72702751619/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (41815510319/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169472157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (10139462791/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (161282235907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (52297248381/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (53040259221/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (41800444489/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 1 3 2 4 5 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 2 4 0 1 3 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 4 0 7 8 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 4 1 3 5 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,1,3,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (1,4,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def terms9 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation15 : Relation := .fan (0,1,3) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (1,4,5) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,3,4) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,8,9) 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 3 0 2 4 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 7 0 2 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 7 0 2 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 7 1 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 0 2 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 8 0 2 3 4

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,3,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .six 0 7 2 3 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 8 0 3 4 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,4,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (4,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 8 2 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   clause9_holds S hbox hs,
   clause10_holds S hbox hs,
   clause11_holds S hbox hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[52, 23, 48, 31, 2],⟨areaIndex (0,3,4),true,(12133/62500)⟩⟩, .regular ⟨.polynomial 1,[38, 18, 36, 20, 1],⟨areaIndex (1,5,8),true,(112459/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[32, 19, 29, 21, 2],⟨areaIndex (2,5,8),true,(7349/62500)⟩⟩, .regular ⟨.polynomial 3,[30, 39, 21, 46, 29, 40, 9],⟨areaIndex (2,5,7),true,(29417/250000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 30, 40, 56, 54, 46, 7],⟨areaIndex (0,1,7),true,(96911/1000000)⟩⟩, .regular ⟨.polynomial 5,[18, 57, 49, 31, 50, 30, 6],⟨areaIndex (0,7,8),true,(6137/62500)⟩⟩,
   .regular ⟨.polynomial 6,[43, 32, 26, 48, 42, 33, 9],⟨areaIndex (1,5,7),true,(5723/50000)⟩⟩, .regular ⟨.polynomial 7,[2, 57, 43],⟨areaIndex (0,1,3),true,(282911/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 6, 25],⟨areaIndex (1,4,5),true,(298459/1000000)⟩⟩, .regular ⟨.polynomial 9,[1],⟨areaIndex (0,3,4),false,(717089/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[34],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 11,[27],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(717089/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(298459/1000000)⟩, ⟨areaIndex (0,1,3),true,(282911/1000000)⟩, ⟨areaIndex (1,5,7),true,(5723/50000)⟩,
   ⟨areaIndex (0,7,8),true,(6137/62500)⟩, ⟨areaIndex (0,1,7),true,(96911/1000000)⟩, ⟨areaIndex (2,5,7),true,(29417/250000)⟩,
   ⟨areaIndex (2,5,8),true,(7349/62500)⟩, ⟨areaIndex (1,5,8),true,(112459/1000000)⟩, ⟨areaIndex (0,3,4),true,(12133/62500)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 13,[36],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[26, 43, 64, 65, 62, 41, 37],⟨areaIndex (4,5,7),true,(283013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[24, 32, 61, 62, 23, 22],⟨areaIndex (0,8,9),false,(154929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[25, 33, 62, 63, 8, 54, 53],⟨areaIndex (1,3,8),true,(148443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[26, 34, 63, 64, 12, 51, 10],⟨areaIndex (1,7,8),true,(2401/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[27, 35, 64, 65, 69, 44, 14],⟨areaIndex (2,7,8),true,(23989/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[3, 32, 64, 13, 18, 41, 40],⟨areaIndex (3,4,7),true,(5257/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[26, 0, 54, 56, 59, 48, 44],⟨areaIndex (2,7,9),true,(2289/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[25, 34, 53, 3, 59, 43, 42],⟨areaIndex (3,4,7),true,(4573/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[25, 0, 48, 51, 79, 14, 77],⟨areaIndex (0,1,7),true,(12427/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[26, 1, 49, 52, 63, 6, 56],⟨areaIndex (1,7,8),true,(120971/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(120971/1000000)⟩, ⟨areaIndex (0,1,7),true,(12427/100000)⟩, ⟨areaIndex (3,4,7),true,(4573/40000)⟩,
   ⟨areaIndex (2,7,9),true,(2289/20000)⟩, ⟨areaIndex (3,4,7),true,(5257/50000)⟩, ⟨areaIndex (2,7,8),true,(23989/250000)⟩,
   ⟨areaIndex (1,7,8),true,(2401/25000)⟩, ⟨areaIndex (1,3,8),true,(148443/500000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩,
   ⟨areaIndex (4,5,7),true,(283013/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[13, 41, 21, 49, 25, 12],⟨areaIndex (2,8,9),false,(77441/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 38, 4, 6, 56, 47, 46],⟨areaIndex (3,4,7),true,(120921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[26, 43, 45, 48, 18, 81, 80],⟨areaIndex (0,1,8),true,(25889/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, true⟩,[27, 44, 46, 49, 33, 32],⟨areaIndex (1,3,8),false,(401231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[28, 45, 47, 50, 65, 19],⟨areaIndex (1,5,8),true,(115571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[29, 46, 48, 51, 32, 15],⟨areaIndex (2,3,8),false,(598821/1000000)⟩⟩,
   .support 14 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [22, 36] ⟨areaIndex (0,1,4),true,(39891/250000)⟩, .regular ⟨.polynomial 15,[8, 81, 67],⟨areaIndex (0,1,3),true,(31027/100000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 3, 49],⟨areaIndex (1,4,5),true,(301571/1000000)⟩⟩, .regular ⟨.polynomial 17,[62, 59, 7],⟨areaIndex (2,3,4),true,(306921/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 13, 47],⟨areaIndex (2,8,9),true,(151703/500000)⟩⟩, .regular ⟨.polynomial 19,[87, 20, 83, 61, 24],⟨areaIndex (0,4,7),true,(669/4000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(669/4000)⟩, ⟨areaIndex (2,8,9),true,(151703/500000)⟩, ⟨areaIndex (2,3,4),true,(306921/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(301571/1000000)⟩, ⟨areaIndex (0,1,3),true,(31027/100000)⟩, ⟨areaIndex (0,1,4),true,(39891/250000)⟩,
   ⟨areaIndex (2,3,8),false,(598821/1000000)⟩, ⟨areaIndex (1,5,8),true,(115571/1000000)⟩, ⟨areaIndex (1,3,8),false,(401231/500000)⟩,
   ⟨areaIndex (0,1,8),true,(25889/200000)⟩, ⟨areaIndex (3,4,7),true,(120921/1000000)⟩, ⟨areaIndex (2,8,9),false,(77441/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[23, 59, 84, 66, 25],⟨areaIndex (0,3,5),true,(269859/1000000)⟩⟩, .regular ⟨.polynomial 1,[74, 54, 4, 56, 37],⟨areaIndex (1,5,8),true,(29017/250000)⟩⟩,
   .regular ⟨.polynomial 21,[90, 74, 64, 6, 2, 81, 44],⟨areaIndex (0,2,7),true,(18727/200000)⟩⟩, .regular ⟨.polynomial 3,[66, 75, 24, 82, 65, 76, 45],⟨areaIndex (2,5,7),true,(118131/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[67, 90, 88, 69, 27, 14, 51],⟨areaIndex (3,5,7),true,(50571/500000)⟩⟩, .regular ⟨.polynomial 23,[94, 26, 4, 67, 28, 15, 27],⟨areaIndex (0,4,7),true,(38223/200000)⟩⟩,
   .regular ⟨.polynomial 24,[85, 27, 79, 68, 83, 16, 28],⟨areaIndex (1,4,7),true,(53417/500000)⟩⟩, .regular ⟨.polynomial 25,[96, 60, 73, 90, 30, 65, 53],⟨areaIndex (2,4,8),true,(103169/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[97, 61, 10, 90, 96, 63, 34],⟨areaIndex (2,5,8),true,(119357/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 95, 74],⟨areaIndex (0,2,3),true,(55927/200000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 91, 61],⟨areaIndex (0,4,9),true,(75423/200000)⟩⟩, .regular ⟨.polynomial 29,[83, 4, 21],⟨areaIndex (1,3,4),true,(64151/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(64151/200000)⟩, ⟨areaIndex (0,4,9),true,(75423/200000)⟩, ⟨areaIndex (0,2,3),true,(55927/200000)⟩,
   ⟨areaIndex (2,5,8),true,(119357/1000000)⟩, ⟨areaIndex (2,4,8),true,(103169/1000000)⟩, ⟨areaIndex (1,4,7),true,(53417/500000)⟩,
   ⟨areaIndex (0,4,7),true,(38223/200000)⟩, ⟨areaIndex (3,5,7),true,(50571/500000)⟩, ⟨areaIndex (2,5,7),true,(118131/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(18727/200000)⟩, ⟨areaIndex (1,5,8),true,(29017/250000)⟩, ⟨areaIndex (0,3,5),true,(269859/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 8,[81, 10, 65],⟨areaIndex (1,4,5),true,(75517/250000)⟩⟩, .regular ⟨.polynomial 9,[17],⟨areaIndex (0,3,4),false,(68973/100000)⟩⟩,
   .regular ⟨.polynomial 30,[16],⟨areaIndex (2,4,5),false,(693079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[60, 68, 97, 98, 19, 3, 88],⟨areaIndex (1,3,8),true,(81299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[61, 69, 98, 99, 13, 78, 12],⟨areaIndex (2,7,8),true,(12011/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[62, 70, 99, 100, 103, 27, 12],⟨areaIndex (3,7,8),true,(48661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[26, 0, 30, 90, 93, 82, 19],⟨areaIndex (2,7,9),true,(14673/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[58, 29, 81, 84, 42, 18, 103],⟨areaIndex (0,5,7),true,(272743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[59, 30, 82, 85, 97, 93, 7],⟨areaIndex (1,5,7),true,(5223/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[60, 31, 83, 86, 97, 5, 90],⟨areaIndex (1,7,8),true,(24971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[28, 4, 5, 87, 115, 26, 31],⟨areaIndex (0,1,7),true,(133523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[8, 76, 14, 15, 60, 47],⟨areaIndex (2,8,9),false,(615307/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(615307/1000000)⟩, ⟨areaIndex (0,1,7),true,(133523/1000000)⟩, ⟨areaIndex (1,7,8),true,(24971/200000)⟩,
   ⟨areaIndex (1,5,7),true,(5223/31250)⟩, ⟨areaIndex (0,5,7),true,(272743/1000000)⟩, ⟨areaIndex (2,7,9),true,(14673/125000)⟩,
   ⟨areaIndex (3,7,8),true,(48661/500000)⟩, ⟨areaIndex (2,7,8),true,(12011/125000)⟩, ⟨areaIndex (1,3,8),true,(81299/250000)⟩,
   ⟨areaIndex (2,4,5),false,(693079/1000000)⟩, ⟨areaIndex (0,3,4),false,(68973/100000)⟩, ⟨areaIndex (1,4,5),true,(75517/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 73, 5, 7, 26, 82, 81],⟨areaIndex (3,4,7),true,(31333/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[61, 78, 80, 83, 29, 30, 115],⟨areaIndex (0,1,8),true,(8649/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[62, 79, 81, 84, 99, 13],⟨areaIndex (1,5,8),true,(29037/250000)⟩⟩, .support 14 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [31, 69] ⟨areaIndex (0,1,4),true,(87497/500000)⟩,
   .regular ⟨.polynomial 15,[5, 114, 100],⟨areaIndex (0,1,3),true,(319523/1000000)⟩⟩, .regular ⟨.polynomial 16,[98, 2, 82],⟨areaIndex (1,4,5),true,(75537/250000)⟩⟩,
   .regular ⟨.polynomial 17,[95, 92, 5],⟨areaIndex (2,3,4),true,(77833/250000)⟩⟩, .regular ⟨.polynomial 18,[14, 12, 80],⟨areaIndex (2,8,9),true,(38309/125000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 91, 116, 98, 17],⟨areaIndex (0,3,5),true,(28073/100000)⟩⟩, .regular ⟨.polynomial 1,[106, 86, 3, 88, 69],⟨areaIndex (1,5,8),true,(363/3125)⟩⟩,
   .regular ⟨.polynomial 31,[3, 14, 93, 31, 97, 120, 56],⟨areaIndex (0,4,7),true,(194893/1000000)⟩⟩, .regular ⟨.polynomial 21,[123, 107, 97, 6, 0, 114, 77],⟨areaIndex (0,2,7),true,(9789/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(9789/100000)⟩, ⟨areaIndex (0,4,7),true,(194893/1000000)⟩, ⟨areaIndex (1,5,8),true,(363/3125)⟩,
   ⟨areaIndex (0,3,5),true,(28073/100000)⟩, ⟨areaIndex (2,8,9),true,(38309/125000)⟩, ⟨areaIndex (2,3,4),true,(77833/250000)⟩,
   ⟨areaIndex (1,4,5),true,(75537/250000)⟩, ⟨areaIndex (0,1,3),true,(319523/1000000)⟩, ⟨areaIndex (0,1,4),true,(87497/500000)⟩,
   ⟨areaIndex (1,5,8),true,(29037/250000)⟩, ⟨areaIndex (0,1,8),true,(8649/62500)⟩, ⟨areaIndex (3,4,7),true,(31333/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[99, 122, 120, 101, 59, 11, 83],⟨areaIndex (3,5,7),true,(51269/500000)⟩⟩, .regular ⟨.polynomial 24,[116, 58, 110, 99, 114, 12, 59],⟨areaIndex (1,4,7),true,(107403/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 91, 104, 121, 61, 96, 84],⟨areaIndex (2,4,8),true,(25809/250000)⟩⟩, .regular ⟨.polynomial 26,[29, 92, 8, 121, 127, 94, 25],⟨areaIndex (2,5,8),true,(31193/250000)⟩⟩,
   .regular ⟨.polynomial 32,[97, 122, 29, 95, 125, 93, 26],⟨areaIndex (5,8,9),true,(101007/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 127, 106],⟨areaIndex (0,2,3),true,(28389/100000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 123, 93],⟨areaIndex (0,4,9),true,(380893/1000000)⟩⟩, .regular ⟨.polynomial 29,[115, 5, 18],⟨areaIndex (1,3,4),true,(65147/200000)⟩⟩,
   .regular ⟨.polynomial 8,[113, 10, 97],⟨areaIndex (1,4,5),true,(3777/12500)⟩⟩, .regular ⟨.polynomial 33,[6, 5, 98],⟨areaIndex (2,4,5),true,(20063/62500)⟩⟩,
   .regular ⟨.polynomial 34,[99, 96, 5],⟨areaIndex (4,5,9),true,(287007/1000000)⟩⟩, .regular ⟨.polynomial 9,[18],⟨areaIndex (0,3,4),false,(680477/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(680477/1000000)⟩, ⟨areaIndex (4,5,9),true,(287007/1000000)⟩, ⟨areaIndex (2,4,5),true,(20063/62500)⟩,
   ⟨areaIndex (1,4,5),true,(3777/12500)⟩, ⟨areaIndex (1,3,4),true,(65147/200000)⟩, ⟨areaIndex (0,4,9),true,(380893/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(28389/100000)⟩, ⟨areaIndex (5,8,9),true,(101007/1000000)⟩, ⟨areaIndex (2,5,8),true,(31193/250000)⟩,
   ⟨areaIndex (2,4,8),true,(25809/250000)⟩, ⟨areaIndex (1,4,7),true,(107403/1000000)⟩, ⟨areaIndex (3,5,7),true,(51269/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 35,[4],⟨areaIndex (0,1,4),false,(134853/200000)⟩⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (2,5,9),false,(712993/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[19],⟨areaIndex (2,4,5),false,(172167/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[99, 116, 137, 15, 135, 5, 110],⟨areaIndex (4,5,7),true,(70859/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[97, 105, 134, 135, 23, 8, 125],⟨areaIndex (1,3,8),true,(83207/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[98, 106, 135, 136, 17, 115, 49],⟨areaIndex (2,7,8),true,(48299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[99, 107, 136, 137, 140, 29, 17],⟨areaIndex (3,7,8),true,(49009/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[96, 18, 34, 127, 6, 7, 139],⟨areaIndex (0,4,7),false,(589717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[64, 1, 34, 128, 131, 120, 24],⟨areaIndex (2,7,9),true,(117739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[96, 32, 119, 122, 80, 24, 141],⟨areaIndex (0,5,7),true,(279237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[97, 33, 120, 123, 135, 131, 13],⟨areaIndex (1,5,7),true,(167149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[98, 34, 121, 124, 135, 6, 128],⟨areaIndex (1,7,8),true,(62951/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(62951/500000)⟩, ⟨areaIndex (1,5,7),true,(167149/1000000)⟩, ⟨areaIndex (0,5,7),true,(279237/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(117739/1000000)⟩, ⟨areaIndex (0,4,7),false,(589717/1000000)⟩, ⟨areaIndex (3,7,8),true,(49009/500000)⟩,
   ⟨areaIndex (2,7,8),true,(48299/500000)⟩, ⟨areaIndex (1,3,8),true,(83207/250000)⟩, ⟨areaIndex (4,5,7),true,(70859/250000)⟩,
   ⟨areaIndex (2,4,5),false,(172167/250000)⟩, ⟨areaIndex (2,5,9),false,(712993/1000000)⟩, ⟨areaIndex (0,1,4),false,(134853/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[66, 5, 6, 125, 153, 31, 34],⟨areaIndex (0,1,7),true,(136589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[10, 114, 21, 22, 98, 11],⟨areaIndex (2,8,9),false,(608747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 111, 5, 8, 31, 120, 119],⟨areaIndex (3,4,7),true,(25271/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[99, 116, 118, 121, 34, 35, 153],⟨areaIndex (0,1,8),true,(142331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[100, 117, 119, 122, 137, 19],⟨areaIndex (1,5,8),true,(58081/500000)⟩⟩, .support 14 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [36, 107] ⟨areaIndex (0,1,4),true,(180213/1000000)⟩,
   .regular ⟨.polynomial 15,[5, 152, 138],⟨areaIndex (0,1,3),true,(322589/1000000)⟩⟩, .regular ⟨.polynomial 16,[136, 2, 120],⟨areaIndex (1,4,5),true,(151081/500000)⟩⟩,
   .regular ⟨.polynomial 17,[133, 130, 5],⟨areaIndex (2,3,4),true,(62471/200000)⟩⟩, .regular ⟨.polynomial 18,[15, 12, 118],⟨areaIndex (2,8,9),true,(307337/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[93, 129, 154, 136, 19],⟨areaIndex (0,3,5),true,(8829/31250)⟩⟩, .regular ⟨.polynomial 1,[144, 124, 3, 126, 107],⟨areaIndex (1,5,8),true,(116163/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(116163/1000000)⟩, ⟨areaIndex (0,3,5),true,(8829/31250)⟩, ⟨areaIndex (2,8,9),true,(307337/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(62471/200000)⟩, ⟨areaIndex (1,4,5),true,(151081/500000)⟩, ⟨areaIndex (0,1,3),true,(322589/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(180213/1000000)⟩, ⟨areaIndex (1,5,8),true,(58081/500000)⟩, ⟨areaIndex (0,1,8),true,(142331/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(25271/200000)⟩, ⟨areaIndex (2,8,9),false,(608747/1000000)⟩, ⟨areaIndex (0,1,7),true,(136589/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[158, 20, 14, 9, 16],⟨areaIndex (3,5,7),true,(104529/1000000)⟩⟩, .regular ⟨.polynomial 31,[4, 15, 132, 37, 27, 159, 95],⟨areaIndex (0,4,7),true,(100129/500000)⟩⟩,
   .regular ⟨.polynomial 21,[162, 146, 136, 7, 0, 153, 116],⟨areaIndex (0,2,7),true,(98863/1000000)⟩⟩, .regular ⟨.polynomial 3,[29, 147, 23, 154, 137, 148, 117],⟨areaIndex (2,5,7),true,(118643/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[155, 24, 149, 138, 153, 13, 98],⟨areaIndex (1,4,7),true,(10759/100000)⟩⟩, .regular ⟨.polynomial 25,[35, 130, 143, 160, 100, 135, 123],⟨areaIndex (2,4,8),true,(51843/500000)⟩⟩,
   .regular ⟨.polynomial 26,[36, 131, 9, 160, 166, 133, 30],⟨areaIndex (2,5,8),true,(12719/100000)⟩⟩, .regular ⟨.polynomial 32,[136, 161, 36, 134, 164, 132, 31],⟨areaIndex (5,8,9),true,(102897/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 166, 145],⟨areaIndex (0,2,3),true,(284863/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 162, 132],⟨areaIndex (0,4,9),true,(193129/500000)⟩⟩,
   .regular ⟨.polynomial 29,[154, 5, 19],⟨areaIndex (1,3,4),true,(65389/200000)⟩⟩, .regular ⟨.polynomial 8,[152, 11, 136],⟨areaIndex (1,4,5),true,(302163/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(302163/1000000)⟩, ⟨areaIndex (1,3,4),true,(65389/200000)⟩, ⟨areaIndex (0,4,9),true,(193129/500000)⟩,
   ⟨areaIndex (0,2,3),true,(284863/1000000)⟩, ⟨areaIndex (5,8,9),true,(102897/1000000)⟩, ⟨areaIndex (2,5,8),true,(12719/100000)⟩,
   ⟨areaIndex (2,4,8),true,(51843/500000)⟩, ⟨areaIndex (1,4,7),true,(10759/100000)⟩, ⟨areaIndex (2,5,7),true,(118643/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(98863/1000000)⟩, ⟨areaIndex (0,4,7),true,(100129/500000)⟩, ⟨areaIndex (3,5,7),true,(104529/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[6, 5, 137],⟨areaIndex (2,4,5),true,(80969/250000)⟩⟩, .regular ⟨.polynomial 34,[138, 135, 5],⟨areaIndex (4,5,9),true,(288897/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[19],⟨areaIndex (0,3,4),false,(677411/1000000)⟩⟩, .regular ⟨.polynomial 35,[4],⟨areaIndex (0,1,4),false,(134611/200000)⟩⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (2,5,9),false,(711103/1000000)⟩⟩, .regular ⟨.polynomial 30,[20],⟨areaIndex (2,4,5),false,(137529/200000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (2,3,4),false,(169031/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[139, 156, 177, 16, 175, 6, 150],⟨areaIndex (4,5,7),true,(283739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[137, 145, 174, 175, 25, 9, 165],⟨areaIndex (1,3,8),true,(41913/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[138, 146, 175, 176, 18, 155, 17],⟨areaIndex (2,7,8),true,(12097/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[139, 147, 176, 177, 180, 31, 21],⟨areaIndex (3,7,8),true,(98379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[136, 22, 36, 167, 7, 8, 179],⟨areaIndex (0,4,7),false,(293561/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(293561/500000)⟩, ⟨areaIndex (3,7,8),true,(98379/1000000)⟩, ⟨areaIndex (2,7,8),true,(12097/125000)⟩,
   ⟨areaIndex (1,3,8),true,(41913/125000)⟩, ⟨areaIndex (4,5,7),true,(283739/1000000)⟩, ⟨areaIndex (2,3,4),false,(169031/250000)⟩,
   ⟨areaIndex (2,4,5),false,(137529/200000)⟩, ⟨areaIndex (2,5,9),false,(711103/1000000)⟩, ⟨areaIndex (0,1,4),false,(134611/200000)⟩,
   ⟨areaIndex (0,3,4),false,(677411/1000000)⟩, ⟨areaIndex (4,5,9),true,(288897/1000000)⟩, ⟨areaIndex (2,4,5),true,(80969/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[104, 1, 36, 168, 171, 160, 26],⟨areaIndex (2,7,9),true,(1473/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 34, 159, 162, 120, 26, 181],⟨areaIndex (0,5,7),true,(55897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 35, 160, 163, 175, 171, 14],⟨areaIndex (1,5,7),true,(167343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 36, 161, 164, 175, 6, 168],⟨areaIndex (1,7,8),true,(15791/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[106, 5, 6, 165, 193, 33, 36],⟨areaIndex (0,1,7),true,(27553/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 154, 22, 23, 138, 12],⟨areaIndex (2,8,9),false,(37947/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 151, 5, 8, 33, 160, 159],⟨areaIndex (3,4,7),true,(126599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[139, 156, 158, 161, 36, 37, 193],⟨areaIndex (0,1,8),true,(28731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[140, 157, 159, 162, 13, 126],⟨areaIndex (2,3,8),false,(598539/1000000)⟩⟩, .support 14 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [38, 147] ⟨areaIndex (0,1,4),true,(90971/500000)⟩,
   .regular ⟨.polynomial 15,[5, 192, 178],⟨areaIndex (0,1,3),true,(64753/200000)⟩⟩, .regular ⟨.polynomial 17,[172, 169, 4],⟨areaIndex (2,3,4),true,(312599/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(312599/1000000)⟩, ⟨areaIndex (0,1,3),true,(64753/200000)⟩, ⟨areaIndex (0,1,4),true,(90971/500000)⟩,
   ⟨areaIndex (2,3,8),false,(598539/1000000)⟩, ⟨areaIndex (0,1,8),true,(28731/200000)⟩, ⟨areaIndex (3,4,7),true,(126599/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(37947/62500)⟩, ⟨areaIndex (0,1,7),true,(27553/200000)⟩, ⟨areaIndex (1,7,8),true,(15791/125000)⟩,
   ⟨areaIndex (1,5,7),true,(167343/1000000)⟩, ⟨areaIndex (0,5,7),true,(55897/200000)⟩, ⟨areaIndex (2,7,9),true,(1473/12500)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[14, 11, 157],⟨areaIndex (2,8,9),true,(9613/31250)⟩⟩, .regular ⟨.polynomial 20,[132, 168, 193, 175, 19],⟨areaIndex (0,3,5),true,(70737/250000)⟩⟩,
   .regular ⟨.polynomial 36,[196, 18, 12, 7, 14],⟨areaIndex (3,5,7),true,(13151/125000)⟩⟩, .regular ⟨.polynomial 31,[3, 13, 170, 36, 26, 197, 133],⟨areaIndex (0,4,7),true,(100603/500000)⟩⟩,
   .regular ⟨.polynomial 21,[200, 184, 174, 5, 0, 191, 154],⟨areaIndex (0,2,7),true,(24777/250000)⟩⟩, .regular ⟨.polynomial 3,[28, 185, 21, 192, 175, 186, 155],⟨areaIndex (2,5,7),true,(3719/31250)⟩⟩,
   .regular ⟨.polynomial 24,[193, 22, 187, 176, 191, 11, 136],⟨areaIndex (1,4,7),true,(5383/50000)⟩⟩, .regular ⟨.polynomial 25,[34, 168, 181, 198, 138, 173, 161],⟨areaIndex (2,4,8),true,(25947/250000)⟩⟩,
   .regular ⟨.polynomial 26,[35, 169, 8, 198, 204, 171, 29],⟨areaIndex (2,5,8),true,(127933/1000000)⟩⟩, .regular ⟨.polynomial 32,[174, 199, 35, 172, 202, 170, 30],⟨areaIndex (5,8,9),true,(104099/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 204, 183],⟨areaIndex (0,2,3),true,(71277/250000)⟩⟩, .regular ⟨.polynomial 28,[7, 200, 170],⟨areaIndex (0,4,9),true,(193603/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(193603/500000)⟩, ⟨areaIndex (0,2,3),true,(71277/250000)⟩, ⟨areaIndex (5,8,9),true,(104099/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(127933/1000000)⟩, ⟨areaIndex (2,4,8),true,(25947/250000)⟩, ⟨areaIndex (1,4,7),true,(5383/50000)⟩,
   ⟨areaIndex (2,5,7),true,(3719/31250)⟩, ⟨areaIndex (0,2,7),true,(24777/250000)⟩, ⟨areaIndex (0,4,7),true,(100603/500000)⟩,
   ⟨areaIndex (3,5,7),true,(13151/125000)⟩, ⟨areaIndex (0,3,5),true,(70737/250000)⟩, ⟨areaIndex (2,8,9),true,(9613/31250)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[192, 5, 17],⟨areaIndex (1,3,4),true,(327259/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 4, 174],⟨areaIndex (2,4,5),true,(324721/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[175, 172, 4],⟨areaIndex (4,5,9),true,(290099/1000000)⟩⟩, .regular ⟨.polynomial 9,[16],⟨areaIndex (0,3,4),false,(135247/200000)⟩⟩,
   .regular ⟨.polynomial 35,[3],⟨areaIndex (0,1,4),false,(672741/1000000)⟩⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (2,5,9),false,(709901/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18],⟨areaIndex (2,4,5),false,(687401/1000000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (2,3,4),false,(675279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[176, 193, 214, 15, 212, 6, 187],⟨areaIndex (4,5,7),true,(70957/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[174, 182, 211, 212, 22, 8, 202],⟨areaIndex (1,3,8),true,(84059/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[175, 183, 212, 213, 17, 192, 16],⟨areaIndex (2,7,8),true,(96849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[176, 184, 213, 214, 217, 28, 20],⟨areaIndex (3,7,8),true,(9849/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(9849/100000)⟩, ⟨areaIndex (2,7,8),true,(96849/1000000)⟩, ⟨areaIndex (1,3,8),true,(84059/250000)⟩,
   ⟨areaIndex (4,5,7),true,(70957/250000)⟩, ⟨areaIndex (2,3,4),false,(675279/1000000)⟩, ⟨areaIndex (2,4,5),false,(687401/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(709901/1000000)⟩, ⟨areaIndex (0,1,4),false,(672741/1000000)⟩, ⟨areaIndex (0,3,4),false,(135247/200000)⟩,
   ⟨areaIndex (4,5,9),true,(290099/1000000)⟩, ⟨areaIndex (2,4,5),true,(324721/1000000)⟩, ⟨areaIndex (1,3,4),true,(327259/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[173, 21, 33, 204, 7, 8, 216],⟨areaIndex (0,4,7),false,(117229/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[141, 1, 33, 205, 208, 197, 24],⟨areaIndex (2,7,9),true,(7367/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 31, 196, 199, 157, 24, 218],⟨areaIndex (0,5,7),true,(279543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 32, 197, 200, 212, 208, 51],⟨areaIndex (1,5,7),true,(41859/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 33, 198, 201, 212, 6, 205],⟨areaIndex (1,7,8),true,(63249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[32, 5, 6, 202, 230, 30, 33],⟨areaIndex (0,1,7),true,(13821/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 191, 21, 22, 175, 12],⟨areaIndex (2,8,9),false,(303127/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 188, 5, 8, 31, 197, 196],⟨areaIndex (3,4,7),true,(63343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[176, 193, 195, 198, 33, 34, 230],⟨areaIndex (0,1,8),true,(3603/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[177, 194, 196, 199, 13, 163],⟨areaIndex (2,3,8),false,(149601/250000)⟩⟩,
   .support 14 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [35, 184] ⟨areaIndex (0,1,4),true,(36521/200000)⟩, .regular ⟨.polynomial 15,[5, 229, 215],⟨areaIndex (0,1,3),true,(32421/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(32421/100000)⟩, ⟨areaIndex (0,1,4),true,(36521/200000)⟩, ⟨areaIndex (2,3,8),false,(149601/250000)⟩,
   ⟨areaIndex (0,1,8),true,(3603/25000)⟩, ⟨areaIndex (3,4,7),true,(63343/500000)⟩, ⟨areaIndex (2,8,9),false,(303127/500000)⟩,
   ⟨areaIndex (0,1,7),true,(13821/100000)⟩, ⟨areaIndex (1,7,8),true,(63249/500000)⟩, ⟨areaIndex (1,5,7),true,(41859/250000)⟩,
   ⟨areaIndex (0,5,7),true,(279543/1000000)⟩, ⟨areaIndex (2,7,9),true,(7367/62500)⟩, ⟨areaIndex (0,4,7),false,(117229/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[209, 206, 4],⟨areaIndex (2,3,4),true,(156343/500000)⟩⟩, .regular ⟨.polynomial 18,[14, 11, 194],⟨areaIndex (2,8,9),true,(307721/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[169, 205, 230, 212, 19],⟨areaIndex (0,3,5),true,(283049/1000000)⟩⟩, .regular ⟨.polynomial 36,[233, 18, 12, 7, 14],⟨areaIndex (3,5,7),true,(26363/250000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 13, 207, 35, 26, 234, 170],⟨areaIndex (0,4,7),true,(201469/1000000)⟩⟩, .regular ⟨.polynomial 21,[237, 221, 211, 5, 0, 228, 191],⟨areaIndex (0,2,7),true,(99189/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[28, 222, 21, 229, 212, 223, 192],⟨areaIndex (2,5,7),true,(29779/250000)⟩⟩, .regular ⟨.polynomial 24,[230, 22, 224, 213, 228, 11, 173],⟨areaIndex (1,4,7),true,(107683/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[33, 205, 218, 235, 175, 210, 198],⟨areaIndex (2,4,8),true,(51907/500000)⟩⟩, .regular ⟨.polynomial 26,[34, 206, 8, 235, 241, 208, 29],⟨areaIndex (2,5,8),true,(128201/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[211, 236, 34, 209, 239, 207, 30],⟨areaIndex (5,8,9),true,(10441/100000)⟩⟩, .regular ⟨.polynomial 27,[5, 241, 220],⟨areaIndex (0,2,3),true,(285189/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(285189/1000000)⟩, ⟨areaIndex (5,8,9),true,(10441/100000)⟩, ⟨areaIndex (2,5,8),true,(128201/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(51907/500000)⟩, ⟨areaIndex (1,4,7),true,(107683/1000000)⟩, ⟨areaIndex (2,5,7),true,(29779/250000)⟩,
   ⟨areaIndex (0,2,7),true,(99189/1000000)⟩, ⟨areaIndex (0,4,7),true,(201469/1000000)⟩, ⟨areaIndex (3,5,7),true,(26363/250000)⟩,
   ⟨areaIndex (0,3,5),true,(283049/1000000)⟩, ⟨areaIndex (2,8,9),true,(307721/1000000)⟩, ⟨areaIndex (2,3,4),true,(156343/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[7, 237, 207],⟨areaIndex (0,4,9),true,(387469/1000000)⟩⟩, .regular ⟨.polynomial 29,[229, 5, 17],⟨areaIndex (1,3,4),true,(327369/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 4, 211],⟨areaIndex (2,4,5),true,(65003/200000)⟩⟩, .regular ⟨.polynomial 34,[212, 209, 4],⟨areaIndex (4,5,9),true,(29041/100000)⟩⟩,
   .regular ⟨.polynomial 9,[16],⟨areaIndex (0,3,4),false,(67579/100000)⟩⟩, .regular ⟨.polynomial 35,[3],⟨areaIndex (0,1,4),false,(672631/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (2,5,9),false,(70959/100000)⟩⟩, .regular ⟨.polynomial 30,[18],⟨areaIndex (2,4,5),false,(343657/500000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (2,3,4),false,(134997/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[213, 230, 251, 15, 249, 6, 224],⟨areaIndex (4,5,7),true,(283859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[211, 219, 248, 249, 22, 8, 239],⟨areaIndex (1,3,8),true,(84147/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[212, 220, 249, 250, 17, 229, 16],⟨areaIndex (2,7,8),true,(12109/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(12109/125000)⟩, ⟨areaIndex (1,3,8),true,(84147/250000)⟩, ⟨areaIndex (4,5,7),true,(283859/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(134997/200000)⟩, ⟨areaIndex (2,4,5),false,(343657/500000)⟩, ⟨areaIndex (2,5,9),false,(70959/100000)⟩,
   ⟨areaIndex (0,1,4),false,(672631/1000000)⟩, ⟨areaIndex (0,3,4),false,(67579/100000)⟩, ⟨areaIndex (4,5,9),true,(29041/100000)⟩,
   ⟨areaIndex (2,4,5),true,(65003/200000)⟩, ⟨areaIndex (1,3,4),true,(327369/1000000)⟩, ⟨areaIndex (0,4,9),true,(387469/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[213, 221, 250, 251, 254, 28, 20],⟨areaIndex (3,7,8),true,(9853/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[210, 21, 33, 241, 7, 8, 253],⟨areaIndex (0,4,7),false,(585777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[178, 1, 33, 242, 245, 234, 24],⟨areaIndex (2,7,9),true,(29471/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 31, 233, 236, 194, 24, 255],⟨areaIndex (0,5,7),true,(279557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 32, 234, 237, 249, 245, 88],⟨areaIndex (1,5,7),true,(41867/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 33, 235, 238, 249, 6, 242],⟨areaIndex (1,7,8),true,(126561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[32, 5, 6, 239, 267, 30, 33],⟨areaIndex (0,1,7),true,(138373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 228, 21, 22, 212, 12],⟨areaIndex (2,8,9),false,(303007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 225, 5, 8, 31, 234, 233],⟨areaIndex (3,4,7),true,(126713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[213, 230, 232, 235, 33, 34, 267],⟨areaIndex (0,1,8),true,(144297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[214, 231, 233, 236, 13, 200],⟨areaIndex (2,3,8),false,(598357/1000000)⟩⟩, .support 14 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [35, 221] ⟨areaIndex (0,1,4),true,(22857/125000)⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(22857/125000)⟩, ⟨areaIndex (2,3,8),false,(598357/1000000)⟩, ⟨areaIndex (0,1,8),true,(144297/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(126713/1000000)⟩, ⟨areaIndex (2,8,9),false,(303007/500000)⟩, ⟨areaIndex (0,1,7),true,(138373/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(126561/1000000)⟩, ⟨areaIndex (1,5,7),true,(41867/250000)⟩, ⟨areaIndex (0,5,7),true,(279557/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(29471/250000)⟩, ⟨areaIndex (0,4,7),false,(585777/1000000)⟩, ⟨areaIndex (3,7,8),true,(9853/100000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[5, 266, 252],⟨areaIndex (0,1,3),true,(324373/1000000)⟩⟩, .regular ⟨.polynomial 17,[246, 243, 4],⟨areaIndex (2,3,4),true,(312713/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 11, 231],⟨areaIndex (2,8,9),true,(76939/250000)⟩⟩, .regular ⟨.polynomial 20,[206, 242, 267, 249, 19],⟨areaIndex (0,3,5),true,(56617/200000)⟩⟩,
   .regular ⟨.polynomial 36,[270, 18, 12, 7, 14],⟨areaIndex (3,5,7),true,(105539/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 13, 244, 35, 26, 271, 207],⟨areaIndex (0,4,7),true,(40311/200000)⟩⟩,
   .regular ⟨.polynomial 21,[274, 258, 248, 5, 0, 265, 228],⟨areaIndex (0,2,7),true,(49609/500000)⟩⟩, .regular ⟨.polynomial 3,[28, 259, 21, 266, 249, 260, 229],⟨areaIndex (2,5,7),true,(59577/500000)⟩⟩,
   .regular ⟨.polynomial 24,[267, 22, 261, 250, 265, 11, 210],⟨areaIndex (1,4,7),true,(10769/100000)⟩⟩, .regular ⟨.polynomial 25,[33, 242, 255, 272, 212, 247, 235],⟨areaIndex (2,4,8),true,(103823/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[34, 243, 8, 272, 278, 245, 29],⟨areaIndex (2,5,8),true,(1283/10000)⟩⟩, .regular ⟨.polynomial 32,[248, 273, 34, 246, 276, 244, 30],⟨areaIndex (5,8,9),true,(20903/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(20903/200000)⟩, ⟨areaIndex (2,5,8),true,(1283/10000)⟩, ⟨areaIndex (2,4,8),true,(103823/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(10769/100000)⟩, ⟨areaIndex (2,5,7),true,(59577/500000)⟩, ⟨areaIndex (0,2,7),true,(49609/500000)⟩,
   ⟨areaIndex (0,4,7),true,(40311/200000)⟩, ⟨areaIndex (3,5,7),true,(105539/1000000)⟩, ⟨areaIndex (0,3,5),true,(56617/200000)⟩,
   ⟨areaIndex (2,8,9),true,(76939/250000)⟩, ⟨areaIndex (2,3,4),true,(312713/1000000)⟩, ⟨areaIndex (0,1,3),true,(324373/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 27,[5, 278, 257],⟨areaIndex (0,2,3),true,(142609/500000)⟩⟩, .regular ⟨.polynomial 28,[7, 274, 244],⟨areaIndex (0,4,9),true,(77511/200000)⟩⟩,
   .regular ⟨.polynomial 29,[266, 5, 17],⟨areaIndex (1,3,4),true,(327403/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 4, 248],⟨areaIndex (2,4,5),true,(325123/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[249, 246, 4],⟨areaIndex (4,5,9),true,(58103/200000)⟩⟩, .regular ⟨.polynomial 9,[16],⟨areaIndex (0,3,4),false,(675627/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3],⟨areaIndex (0,1,4),false,(672597/1000000)⟩⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (2,5,9),false,(141897/200000)⟩⟩,
   .regular ⟨.polynomial 30,[18],⟨areaIndex (2,4,5),false,(687287/1000000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (2,3,4),false,(674877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[250, 267, 288, 15, 286, 6, 261],⟨areaIndex (4,5,7),true,(283871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[248, 256, 285, 286, 22, 8, 276],⟨areaIndex (1,3,8),true,(84179/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(84179/250000)⟩, ⟨areaIndex (4,5,7),true,(283871/1000000)⟩, ⟨areaIndex (2,3,4),false,(674877/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(687287/1000000)⟩, ⟨areaIndex (2,5,9),false,(141897/200000)⟩, ⟨areaIndex (0,1,4),false,(672597/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(675627/1000000)⟩, ⟨areaIndex (4,5,9),true,(58103/200000)⟩, ⟨areaIndex (2,4,5),true,(325123/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(327403/1000000)⟩, ⟨areaIndex (0,4,9),true,(77511/200000)⟩, ⟨areaIndex (0,2,3),true,(142609/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[249, 257, 286, 287, 17, 266, 16],⟨areaIndex (2,7,8),true,(1211/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[250, 258, 287, 288, 291, 28, 20],⟨areaIndex (3,7,8),true,(98543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[247, 21, 33, 278, 7, 8, 290],⟨areaIndex (0,4,7),false,(585643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[215, 1, 33, 279, 282, 271, 24],⟨areaIndex (2,7,9),true,(1842/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 31, 270, 273, 231, 24, 292],⟨areaIndex (0,5,7),true,(139781/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 32, 271, 274, 285, 5, 278],⟨areaIndex (1,7,8),true,(15823/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[31, 4, 5, 275, 303, 29, 32],⟨areaIndex (0,1,7),true,(69217/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[10, 264, 20, 21, 248, 11],⟨areaIndex (2,8,9),false,(605933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 261, 4, 7, 30, 270, 269],⟨areaIndex (3,4,7),true,(63361/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[249, 266, 268, 271, 32, 33, 303],⟨areaIndex (0,1,8),true,(144363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[250, 267, 269, 272, 12, 236],⟨areaIndex (2,3,8),false,(598339/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 301, 287],⟨areaIndex (0,1,3),true,(162217/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(162217/500000)⟩, ⟨areaIndex (2,3,8),false,(598339/1000000)⟩, ⟨areaIndex (0,1,8),true,(144363/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(63361/500000)⟩, ⟨areaIndex (2,8,9),false,(605933/1000000)⟩, ⟨areaIndex (0,1,7),true,(69217/500000)⟩,
   ⟨areaIndex (1,7,8),true,(15823/125000)⟩, ⟨areaIndex (0,5,7),true,(139781/500000)⟩, ⟨areaIndex (2,7,9),true,(1842/15625)⟩,
   ⟨areaIndex (0,4,7),false,(585643/1000000)⟩, ⟨areaIndex (3,7,8),true,(98543/1000000)⟩, ⟨areaIndex (2,7,8),true,(1211/12500)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[281, 278, 3],⟨areaIndex (2,3,4),true,(156361/500000)⟩⟩, .regular ⟨.polynomial 18,[12, 9, 266],⟨areaIndex (2,8,9),true,(38471/125000)⟩⟩,
   .regular ⟨.polynomial 20,[241, 277, 302, 284, 17],⟨areaIndex (0,3,5),true,(35387/125000)⟩⟩, .regular ⟨.polynomial 36,[305, 16, 10, 6, 12],⟨areaIndex (3,5,7),true,(10557/100000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 11, 279, 33, 24, 306, 242],⟨areaIndex (0,4,7),true,(40317/200000)⟩⟩, .regular ⟨.polynomial 21,[309, 293, 283, 5, 0, 300, 263],⟨areaIndex (0,2,7),true,(24807/250000)⟩⟩,
   .regular ⟨.polynomial 3,[26, 294, 19, 301, 284, 295, 264],⟨areaIndex (2,5,7),true,(119167/1000000)⟩⟩, .regular ⟨.polynomial 25,[30, 276, 289, 306, 246, 281, 269],⟨areaIndex (2,4,8),true,(51913/500000)⟩⟩,
   .regular ⟨.polynomial 26,[31, 277, 7, 306, 312, 279, 26],⟨areaIndex (2,5,8),true,(128337/1000000)⟩⟩, .regular ⟨.polynomial 32,[282, 307, 31, 280, 310, 278, 27],⟨areaIndex (5,8,9),true,(13069/125000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 312, 291],⟨areaIndex (0,2,3),true,(71307/250000)⟩⟩, .regular ⟨.polynomial 28,[6, 308, 278],⟨areaIndex (0,4,9),true,(77517/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(77517/200000)⟩, ⟨areaIndex (0,2,3),true,(71307/250000)⟩, ⟨areaIndex (5,8,9),true,(13069/125000)⟩,
   ⟨areaIndex (2,5,8),true,(128337/1000000)⟩, ⟨areaIndex (2,4,8),true,(51913/500000)⟩, ⟨areaIndex (2,5,7),true,(119167/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(24807/250000)⟩, ⟨areaIndex (0,4,7),true,(40317/200000)⟩, ⟨areaIndex (3,5,7),true,(10557/100000)⟩,
   ⟨areaIndex (0,3,5),true,(35387/125000)⟩, ⟨areaIndex (2,8,9),true,(38471/125000)⟩, ⟨areaIndex (2,3,4),true,(156361/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 33,[4, 3, 281],⟨areaIndex (2,4,5),true,(325163/1000000)⟩⟩, .regular ⟨.polynomial 34,[282, 279, 3],⟨areaIndex (4,5,9),true,(36319/125000)⟩⟩,
   .regular ⟨.polynomial 9,[14],⟨areaIndex (0,3,4),false,(337783/500000)⟩⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (2,5,9),false,(88681/125000)⟩⟩,
   .regular ⟨.polynomial 30,[15],⟨areaIndex (2,4,5),false,(343639/500000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(674837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[282, 299, 320, 12, 318, 5, 293],⟨areaIndex (4,5,7),true,(2271/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[280, 288, 317, 318, 13, 297, 12],⟨areaIndex (2,7,8),true,(48441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[281, 289, 318, 319, 322, 23, 16],⟨areaIndex (3,7,8),true,(24637/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[245, 0, 27, 309, 312, 301, 19],⟨areaIndex (2,7,9),true,(11789/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 25, 300, 303, 261, 19, 322],⟨areaIndex (0,5,7),true,(69891/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[24, 2, 3, 304, 332, 23, 25],⟨areaIndex (0,1,7),true,(17307/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(17307/125000)⟩, ⟨areaIndex (0,5,7),true,(69891/250000)⟩, ⟨areaIndex (2,7,9),true,(11789/100000)⟩,
   ⟨areaIndex (3,7,8),true,(24637/250000)⟩, ⟨areaIndex (2,7,8),true,(48441/500000)⟩, ⟨areaIndex (4,5,7),true,(2271/8000)⟩,
   ⟨areaIndex (2,3,4),false,(674837/1000000)⟩, ⟨areaIndex (2,4,5),false,(343639/500000)⟩, ⟨areaIndex (2,5,9),false,(88681/125000)⟩,
   ⟨areaIndex (0,3,4),false,(337783/500000)⟩, ⟨areaIndex (4,5,9),true,(36319/125000)⟩, ⟨areaIndex (2,4,5),true,(325163/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[7, 293, 15, 16, 277, 8],⟨areaIndex (2,8,9),false,(121181/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 290, 3, 5, 24, 299, 298],⟨areaIndex (3,4,7),true,(31681/250000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 328, 314],⟨areaIndex (0,1,3),true,(40557/125000)⟩⟩, .regular ⟨.polynomial 17,[308, 305, 1],⟨areaIndex (2,3,4),true,(78181/250000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 5, 303, 22, 15, 330, 266],⟨areaIndex (0,4,7),true,(50399/250000)⟩⟩, .regular ⟨.polynomial 21,[333, 317, 307, 2, 0, 324, 287],⟨areaIndex (0,2,7),true,(3101/31250)⟩⟩,
   .regular ⟨.polynomial 3,[17, 318, 11, 325, 308, 319, 288],⟨areaIndex (2,5,7),true,(119173/1000000)⟩⟩, .regular ⟨.polynomial 25,[20, 300, 313, 330, 270, 305, 293],⟨areaIndex (2,4,8),true,(103827/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 301, 4, 330, 336, 303, 17],⟨areaIndex (2,5,8),true,(2567/20000)⟩⟩, .regular ⟨.polynomial 32,[306, 331, 21, 304, 334, 302, 18],⟨areaIndex (5,8,9),true,(52283/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 336, 315],⟨areaIndex (0,2,3),true,(17827/62500)⟩⟩, .regular ⟨.polynomial 34,[304, 301, 1],⟨areaIndex (4,5,9),true,(145283/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(145283/500000)⟩, ⟨areaIndex (0,2,3),true,(17827/62500)⟩, ⟨areaIndex (5,8,9),true,(52283/500000)⟩,
   ⟨areaIndex (2,5,8),true,(2567/20000)⟩, ⟨areaIndex (2,4,8),true,(103827/1000000)⟩, ⟨areaIndex (2,5,7),true,(119173/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(3101/31250)⟩, ⟨areaIndex (0,4,7),true,(50399/250000)⟩, ⟨areaIndex (2,3,4),true,(78181/250000)⟩,
   ⟨areaIndex (0,1,3),true,(40557/125000)⟩, ⟨areaIndex (3,4,7),true,(31681/250000)⟩, ⟨areaIndex (2,8,9),false,(121181/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 11,[0],⟨areaIndex (2,5,9),false,(354717/500000)⟩⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (2,4,5),false,(171819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[299, 307, 336, 337, 8, 316, 7],⟨areaIndex (2,7,8),true,(24221/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[1, 308, 6, 7, 292, 2],⟨areaIndex (2,8,9),false,(302947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 305, 18, 1, 12, 314, 313],⟨areaIndex (3,4,7),true,(5069/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[293, 310, 312, 315, 6, 345, 280],⟨areaIndex (0,2,8),true,(57771/200000)⟩⟩,
   .regular ⟨.polynomial 17,[323, 320, 1],⟨areaIndex (2,3,4),true,(12509/40000)⟩⟩, .regular ⟨.polynomial 37,[0, 341, 318, 1, 325, 342, 5],⟨areaIndex (0,3,8),true,(216191/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(216191/1000000)⟩, ⟨areaIndex (2,3,4),true,(12509/40000)⟩, ⟨areaIndex (0,2,8),true,(57771/200000)⟩,
   ⟨areaIndex (3,4,7),true,(5069/40000)⟩, ⟨areaIndex (2,8,9),false,(302947/500000)⟩, ⟨areaIndex (2,7,8),true,(24221/250000)⟩,
   ⟨areaIndex (2,4,5),false,(171819/250000)⟩, ⟨areaIndex (2,5,9),false,(354717/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(216191/1000000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmmmStage0
