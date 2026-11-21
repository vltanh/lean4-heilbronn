module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((21133/200000),(282323/500000)), ((10339/31250),(223627/250000)), ((365581/500000),(1)), ((119863/1000000),(689673/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(32898787259/40000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(17117/40000)⟩,
   ⟨areaIndex (1,2,9),false,(267552433293/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(688944580127/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (0,1,4),false,(72993498391/100000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(7101212741/40000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(19417486459/50000000000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(22883/40000)⟩,
   ⟨areaIndex (0,2,3),true,(7960094417/20000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(8079835297/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (32898787259/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (17117/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (267552433293/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (688944580127/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (72993498391/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (7101212741/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (19417486459/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (22883/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7960094417/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (8079835297/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 2 1 3 4 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 2 1 4 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 0 2 4 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 1 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (2,3,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,5,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (4,5,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 4 2 3 5 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 5 1 3 4 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 5 1 3 7 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 7 2 3 5 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 4 8 2 3 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 9 0 1 2 4

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 9 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,2,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,2,3,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 26, 24],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 24, 16],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 45, 52, 49, 12],⟨areaIndex (0,2,5),true,(54217/500000)⟩⟩, .regular ⟨.polynomial 3,[56, 34, 0, 43, 12],⟨areaIndex (1,2,5),true,(13457/125000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 26, 30, 27, 2],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 5,[53, 23, 49, 33, 7],⟨areaIndex (0,3,9),true,(5623/50000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 24, 43, 34, 8],⟨areaIndex (1,3,9),true,(19211/200000)⟩⟩, .regular ⟨.polynomial 7,[38, 25, 35, 27, 9],⟨areaIndex (3,5,9),true,(42759/250000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 19, 3, 23, 7],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩, .regular ⟨.polynomial 9,[46, 54, 27, 62, 2, 56, 18],⟨areaIndex (1,4,9),true,(12387/100000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 63, 43, 57, 0, 56, 17],⟨areaIndex (1,4,7),true,(53249/500000)⟩⟩, .regular ⟨.polynomial 11,[38, 60, 54, 50, 8, 0, 19],⟨areaIndex (1,5,7),true,(115743/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(115743/1000000)⟩, ⟨areaIndex (1,4,7),true,(53249/500000)⟩, ⟨areaIndex (1,4,9),true,(12387/100000)⟩,
   ⟨areaIndex (2,5,8),true,(106857/1000000)⟩, ⟨areaIndex (3,5,9),true,(42759/250000)⟩, ⟨areaIndex (1,3,9),true,(19211/200000)⟩,
   ⟨areaIndex (0,3,9),true,(5623/50000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,5),true,(13457/125000)⟩,
   ⟨areaIndex (0,2,5),true,(54217/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 45, 4, 51, 40, 0, 12],⟨areaIndex (1,3,7),true,(1109/10000)⟩⟩, .regular ⟨.polynomial 13,[44, 46, 49, 34, 9, 29, 18],⟨areaIndex (5,7,9),true,(94321/500000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 1, 44],⟨areaIndex (1,2,3),true,(2969/10000)⟩⟩, .regular ⟨.polynomial 15,[10, 36, 1],⟨areaIndex (2,5,9),true,(77373/200000)⟩⟩,
   .regular ⟨.polynomial 16,[43],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(122627/200000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (1,2,5),true,(2969/10000)⟩⟩, .regular ⟨.polynomial 19,[62],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 20,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 21,[48],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[28, 37, 63, 64, 74, 59, 58],⟨areaIndex (1,3,8),true,(108541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[29, 38, 64, 65, 17, 41, 15],⟨areaIndex (3,8,9),true,(20937/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(20937/200000)⟩, ⟨areaIndex (1,3,8),true,(108541/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(2969/10000)⟩,
   ⟨areaIndex (4,5,9),false,(122627/200000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,9),true,(77373/200000)⟩,
   ⟨areaIndex (1,2,3),true,(2969/10000)⟩, ⟨areaIndex (5,7,9),true,(94321/500000)⟩, ⟨areaIndex (1,3,7),true,(1109/10000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[27, 45, 57, 63, 61, 56, 42],⟨areaIndex (3,4,7),true,(109581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[28, 46, 58, 64, 2, 54, 1],⟨areaIndex (3,7,8),true,(77257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[29, 47, 59, 65, 61, 53, 40],⟨areaIndex (4,5,7),true,(303931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[30, 48, 60, 66, 61, 52, 39],⟨areaIndex (4,7,8),true,(62663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[7, 45, 19, 57, 7],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[8, 46, 20, 58, 61, 30],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 4, 52, 60, 61, 21],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[32, 4, 0, 57, 59, 49, 23],⟨areaIndex (3,7,9),true,(6327/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[33, 5, 1, 58, 33],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[34, 48, 24, 58, 80, 13],⟨areaIndex (0,2,8),true,(157639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[4, 6, 56, 60, 81, 0],⟨areaIndex (0,2,7),true,(100781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 7, 57, 61, 62, 26],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(110607/1000000)⟩, ⟨areaIndex (0,2,7),true,(100781/1000000)⟩, ⟨areaIndex (0,2,8),true,(157639/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(683253/1000000)⟩, ⟨areaIndex (3,7,9),true,(6327/62500)⟩, ⟨areaIndex (2,5,7),true,(26331/250000)⟩,
   ⟨areaIndex (2,4,8),false,(673371/1000000)⟩, ⟨areaIndex (2,3,8),false,(707143/1000000)⟩, ⟨areaIndex (4,7,8),true,(62663/500000)⟩,
   ⟨areaIndex (4,5,7),true,(303931/1000000)⟩, ⟨areaIndex (3,7,8),true,(77257/500000)⟩, ⟨areaIndex (3,4,7),true,(109581/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 47, 8, 51, 83, 16, 1],⟨areaIndex (0,2,8),true,(9881/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 48, 9, 52, 64, 1],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 60, 12],⟨areaIndex (2,3,8),true,(170257/500000)⟩⟩, .regular ⟨.polynomial 0,[40, 65, 3],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩,
   .regular ⟨.polynomial 23,[66, 62, 12],⟨areaIndex (2,4,8),true,(155663/500000)⟩⟩, .regular ⟨.polynomial 24,[5, 62, 27],⟨areaIndex (2,5,9),true,(392249/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[57, 14, 53],⟨areaIndex (4,5,7),true,(155663/500000)⟩⟩, .regular ⟨.polynomial 26,[75, 1, 71, 70, 22],⟨areaIndex (2,4,9),true,(61187/500000)⟩⟩,
   .regular ⟨.polynomial 4,[71, 66, 70, 6, 14],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩, .regular ⟨.polynomial 5,[93, 63, 89, 73, 23],⟨areaIndex (0,3,9),true,(15727/100000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 64, 83, 74, 24],⟨areaIndex (1,3,9),true,(17471/125000)⟩⟩, .regular ⟨.polynomial 7,[78, 65, 75, 67, 25],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (1,3,9),true,(17471/125000)⟩, ⟨areaIndex (0,3,9),true,(15727/100000)⟩,
   ⟨areaIndex (2,5,7),true,(55487/500000)⟩, ⟨areaIndex (2,4,9),true,(61187/500000)⟩, ⟨areaIndex (4,5,7),true,(155663/500000)⟩,
   ⟨areaIndex (2,5,9),true,(392249/1000000)⟩, ⟨areaIndex (2,4,8),true,(155663/500000)⟩, ⟨areaIndex (4,5,7),false,(67797/100000)⟩,
   ⟨areaIndex (2,3,8),true,(170257/500000)⟩, ⟨areaIndex (2,5,8),true,(109517/1000000)⟩, ⟨areaIndex (0,2,8),true,(9881/50000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[9, 66, 76, 67, 26],⟨areaIndex (3,8,9),true,(65877/500000)⟩⟩, .regular ⟨.polynomial 28,[76, 67, 5, 69, 31],⟨areaIndex (2,3,4),true,(123827/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[77, 68, 6, 70, 28],⟨areaIndex (4,5,9),true,(248113/1000000)⟩⟩, .regular ⟨.polynomial 8,[78, 62, 6, 66, 11],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 99, 10, 96, 80, 95, 31],⟨areaIndex (0,4,9),true,(115567/500000)⟩⟩, .regular ⟨.polynomial 30,[90, 11, 71, 34, 6, 80, 32],⟨areaIndex (1,4,9),true,(207873/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 35, 87, 85, 7, 9, 54],⟨areaIndex (1,3,7),true,(1071/8000)⟩⟩, .regular ⟨.polynomial 32,[7, 81, 13, 30, 83, 12, 34],⟨areaIndex (4,7,9),true,(103837/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 15, 14, 75, 84, 71, 35],⟨areaIndex (4,8,9),true,(26371/200000)⟩⟩, .regular ⟨.polynomial 34,[110, 1, 104, 90, 108, 78, 61],⟨areaIndex (0,7,9),true,(50193/500000)⟩⟩,
   .regular ⟨.polynomial 13,[89, 91, 94, 79, 39, 26, 63],⟨areaIndex (5,7,9),true,(217523/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 0, 79, 80, 86, 27, 38],⟨areaIndex (4,7,9),true,(116691/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(116691/1000000)⟩, ⟨areaIndex (5,7,9),true,(217523/1000000)⟩, ⟨areaIndex (0,7,9),true,(50193/500000)⟩,
   ⟨areaIndex (4,8,9),true,(26371/200000)⟩, ⟨areaIndex (4,7,9),true,(103837/1000000)⟩, ⟨areaIndex (1,3,7),true,(1071/8000)⟩,
   ⟨areaIndex (1,4,9),true,(207873/1000000)⟩, ⟨areaIndex (0,4,9),true,(115567/500000)⟩, ⟨areaIndex (2,5,8),true,(110421/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(248113/1000000)⟩, ⟨areaIndex (2,3,4),true,(123827/1000000)⟩, ⟨areaIndex (3,8,9),true,(65877/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[99, 5, 90],⟨areaIndex (1,2,3),true,(2559/8000)⟩⟩, .regular ⟨.polynomial 15,[16, 82, 2],⟨areaIndex (2,5,9),true,(421497/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11],⟨areaIndex (2,5,9),false,(751887/1000000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(578503/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (1,2,5),true,(2559/8000)⟩⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (2,4,5),false,(876173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[69, 87, 99, 105, 118, 114, 20],⟨areaIndex (0,3,7),true,(201539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[70, 88, 100, 106, 44, 28, 18],⟨areaIndex (3,7,8),true,(36573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[71, 89, 101, 107, 103, 95, 17],⟨areaIndex (4,5,7),true,(349979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[72, 90, 102, 108, 103, 28, 12],⟨areaIndex (4,7,8),true,(137697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[49, 87, 18, 31, 20, 4],⟨areaIndex (2,4,8),false,(664591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 2, 26, 97, 99, 89, 23],⟨areaIndex (3,7,9),true,(27129/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(27129/250000)⟩, ⟨areaIndex (2,4,8),false,(664591/1000000)⟩, ⟨areaIndex (4,7,8),true,(137697/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(349979/1000000)⟩, ⟨areaIndex (3,7,8),true,(36573/200000)⟩, ⟨areaIndex (0,3,7),true,(201539/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(876173/1000000)⟩, ⟨areaIndex (1,2,5),true,(2559/8000)⟩, ⟨areaIndex (4,5,9),false,(578503/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(751887/1000000)⟩, ⟨areaIndex (2,5,9),true,(421497/1000000)⟩, ⟨areaIndex (1,2,3),true,(2559/8000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[6, 3, 27, 98, 6],⟨areaIndex (4,5,7),false,(672199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[7, 88, 21, 32, 101, 91, 25],⟨areaIndex (3,8,9),true,(144943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 4, 96, 100, 121, 37],⟨areaIndex (0,2,7),true,(107707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 5, 97, 101, 102, 23],⟨areaIndex (2,5,7),true,(112567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 87, 6, 91, 123, 56, 1],⟨areaIndex (0,2,8),true,(207041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 88, 7, 92, 104, 1],⟨areaIndex (2,5,8),true,(11159/100000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 20, 99],⟨areaIndex (0,2,9),true,(301093/1000000)⟩⟩, .regular ⟨.polynomial 22,[109, 101, 11],⟨areaIndex (2,3,8),true,(73773/200000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 106, 4],⟨areaIndex (4,5,7),false,(335303/500000)⟩⟩, .regular ⟨.polynomial 23,[107, 103, 11],⟨areaIndex (2,4,8),true,(323697/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 103, 23],⟨areaIndex (2,5,9),true,(42309/100000)⟩⟩, .regular ⟨.polynomial 37,[130, 105, 6, 109, 12],⟨areaIndex (0,2,7),true,(54513/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(54513/500000)⟩, ⟨areaIndex (2,5,9),true,(42309/100000)⟩, ⟨areaIndex (2,4,8),true,(323697/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(335303/500000)⟩, ⟨areaIndex (2,3,8),true,(73773/200000)⟩, ⟨areaIndex (0,2,9),true,(301093/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(11159/100000)⟩, ⟨areaIndex (0,2,8),true,(207041/1000000)⟩, ⟨areaIndex (2,5,7),true,(112567/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(107707/1000000)⟩, ⟨areaIndex (3,8,9),true,(144943/1000000)⟩, ⟨areaIndex (4,5,7),false,(672199/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[34, 1, 112, 111, 63],⟨areaIndex (2,4,9),true,(128921/1000000)⟩⟩, .regular ⟨.polynomial 4,[112, 107, 111, 7, 14],⟨areaIndex (2,5,7),true,(11273/100000)⟩⟩,
   .regular ⟨.polynomial 28,[113, 104, 1, 106, 22],⟨areaIndex (2,3,4),true,(33073/250000)⟩⟩, .regular ⟨.polynomial 28,[114, 105, 2, 107, 65],⟨areaIndex (4,5,9),true,(250103/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[115, 99, 2, 103, 7],⟨areaIndex (2,5,8),true,(111877/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 107, 36, 117, 72],⟨areaIndex (0,3,9),true,(32351/200000)⟩⟩,
   .regular ⟨.polynomial 39,[128, 108, 36, 118, 73],⟨areaIndex (1,3,9),true,(147971/1000000)⟩⟩, .regular ⟨.polynomial 29,[43, 138, 8, 135, 119, 134, 70],⟨areaIndex (0,4,9),true,(235197/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 27, 125, 123, 1, 6, 29],⟨areaIndex (1,3,7),true,(154191/1000000)⟩⟩, .regular ⟨.polynomial 34,[146, 33, 140, 126, 144, 114, 97],⟨areaIndex (0,7,9),true,(101927/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[125, 127, 130, 115, 29, 22, 99],⟨areaIndex (5,7,9),true,(28029/125000)⟩⟩, .regular ⟨.polynomial 35,[8, 0, 115, 116, 122, 23, 74],⟨areaIndex (4,7,9),true,(125273/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(125273/1000000)⟩, ⟨areaIndex (5,7,9),true,(28029/125000)⟩, ⟨areaIndex (0,7,9),true,(101927/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(154191/1000000)⟩, ⟨areaIndex (0,4,9),true,(235197/1000000)⟩, ⟨areaIndex (1,3,9),true,(147971/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(32351/200000)⟩, ⟨areaIndex (2,5,8),true,(111877/1000000)⟩, ⟨areaIndex (4,5,9),true,(250103/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(33073/250000)⟩, ⟨areaIndex (2,5,7),true,(11273/100000)⟩, ⟨areaIndex (2,4,9),true,(128921/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 40,[12, 29, 126],⟨areaIndex (0,2,3),true,(80713/200000)⟩⟩, .regular ⟨.polynomial 14,[136, 4, 127],⟨areaIndex (1,2,3),true,(340191/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 119, 3],⟨areaIndex (2,5,9),true,(214981/500000)⟩⟩, .regular ⟨.polynomial 17,[11],⟨areaIndex (2,5,9),false,(749897/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(285019/500000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (1,2,5),true,(340191/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15],⟨areaIndex (2,4,5),false,(216927/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[112, 133, 36, 19, 145, 21, 122],⟨areaIndex (4,7,8),true,(72901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[107, 125, 137, 143, 156, 7, 14],⟨areaIndex (0,3,7),true,(205431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[108, 126, 138, 144, 82, 25, 31],⟨areaIndex (3,7,8),true,(196397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[109, 127, 139, 145, 141, 133, 18],⟨areaIndex (4,5,7),true,(175639/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[86, 124, 18, 27, 20, 4],⟨areaIndex (2,4,8),false,(655389/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(655389/1000000)⟩, ⟨areaIndex (4,5,7),true,(175639/500000)⟩, ⟨areaIndex (3,7,8),true,(196397/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(205431/1000000)⟩, ⟨areaIndex (4,7,8),true,(72901/500000)⟩, ⟨areaIndex (2,4,5),false,(216927/250000)⟩,
   ⟨areaIndex (1,2,5),true,(340191/1000000)⟩, ⟨areaIndex (4,5,9),false,(285019/500000)⟩, ⟨areaIndex (2,5,9),false,(749897/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(214981/500000)⟩, ⟨areaIndex (1,2,3),true,(340191/1000000)⟩, ⟨areaIndex (0,2,3),true,(80713/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 1, 22, 134, 136, 126, 60],⟨areaIndex (3,7,9),true,(27167/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[6, 2, 23, 135, 6],⟨areaIndex (4,5,7),false,(330989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[7, 125, 21, 28, 138, 128, 62],⟨areaIndex (3,8,9),true,(73767/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 7, 133, 137, 158, 34],⟨areaIndex (0,2,7),true,(27639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 8, 134, 138, 139, 23],⟨areaIndex (2,5,7),true,(57177/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 124, 9, 128, 160, 93, 1],⟨areaIndex (0,2,8),true,(106247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 125, 10, 129, 141, 1],⟨areaIndex (2,5,8),true,(28391/250000)⟩⟩, .regular ⟨.polynomial 36,[3, 21, 136],⟨areaIndex (0,2,9),true,(305483/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[146, 138, 10],⟨areaIndex (2,3,8),true,(382397/1000000)⟩⟩, .regular ⟨.polynomial 0,[14, 143, 4],⟨areaIndex (4,5,7),false,(330177/500000)⟩⟩,
   .regular ⟨.polynomial 23,[144, 140, 14],⟨areaIndex (2,4,8),true,(165901/500000)⟩⟩, .regular ⟨.polynomial 24,[6, 140, 24],⟨areaIndex (2,5,9),true,(215793/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(215793/500000)⟩, ⟨areaIndex (2,4,8),true,(165901/500000)⟩, ⟨areaIndex (4,5,7),false,(330177/500000)⟩,
   ⟨areaIndex (2,3,8),true,(382397/1000000)⟩, ⟨areaIndex (0,2,9),true,(305483/1000000)⟩, ⟨areaIndex (2,5,8),true,(28391/250000)⟩,
   ⟨areaIndex (0,2,8),true,(106247/500000)⟩, ⟨areaIndex (2,5,7),true,(57177/500000)⟩, ⟨areaIndex (0,2,7),true,(27639/250000)⟩,
   ⟨areaIndex (3,8,9),true,(73767/500000)⟩, ⟨areaIndex (4,5,7),false,(330989/500000)⟩, ⟨areaIndex (3,7,9),true,(27167/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[167, 142, 6, 146, 12],⟨areaIndex (0,2,7),true,(11133/100000)⟩⟩, .regular ⟨.polynomial 26,[34, 1, 149, 148, 100],⟨areaIndex (2,4,9),true,(134109/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[149, 144, 148, 7, 14],⟨areaIndex (2,5,7),true,(114593/1000000)⟩⟩, .regular ⟨.polynomial 6,[25, 141, 160, 151, 101],⟨areaIndex (1,3,9),true,(6117/40000)⟩⟩,
   .regular ⟨.polynomial 28,[151, 142, 2, 144, 23],⟨areaIndex (2,3,4),true,(135103/1000000)⟩⟩, .regular ⟨.polynomial 28,[152, 143, 3, 145, 103],⟨areaIndex (4,5,9),true,(1573/6250)⟩⟩,
   .regular ⟨.polynomial 8,[153, 137, 3, 141, 8],⟨areaIndex (2,5,8),true,(113877/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 145, 35, 155, 110],⟨areaIndex (0,3,9),true,(41081/250000)⟩⟩,
   .regular ⟨.polynomial 29,[80, 175, 8, 172, 156, 171, 107],⟨areaIndex (0,4,9),true,(59079/250000)⟩⟩, .regular ⟨.polynomial 30,[166, 9, 147, 27, 5, 156, 108],⟨areaIndex (1,4,9),true,(28681/125000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 28, 163, 161, 6, 7, 30],⟨areaIndex (1,3,7),true,(158733/1000000)⟩⟩, .regular ⟨.polynomial 34,[184, 35, 178, 164, 182, 152, 135],⟨areaIndex (0,7,9),true,(25739/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(25739/250000)⟩, ⟨areaIndex (1,3,7),true,(158733/1000000)⟩, ⟨areaIndex (1,4,9),true,(28681/125000)⟩,
   ⟨areaIndex (0,4,9),true,(59079/250000)⟩, ⟨areaIndex (0,3,9),true,(41081/250000)⟩, ⟨areaIndex (2,5,8),true,(113877/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(1573/6250)⟩, ⟨areaIndex (2,3,4),true,(135103/1000000)⟩, ⟨areaIndex (1,3,9),true,(6117/40000)⟩,
   ⟨areaIndex (2,5,7),true,(114593/1000000)⟩, ⟨areaIndex (2,4,9),true,(134109/1000000)⟩, ⟨areaIndex (0,2,7),true,(11133/100000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 13,[163, 165, 168, 153, 30, 23, 137],⟨areaIndex (5,7,9),true,(227483/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 0, 153, 154, 160, 24, 112],⟨areaIndex (4,7,9),true,(126569/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 29, 164],⟨areaIndex (0,2,3),true,(409761/1000000)⟩⟩, .regular ⟨.polynomial 14,[174, 4, 165],⟨areaIndex (1,2,3),true,(344733/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 157, 3],⟨areaIndex (2,5,9),true,(108769/250000)⟩⟩, .regular ⟨.polynomial 17,[11],⟨areaIndex (2,5,9),false,(4677/6250)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(141231/250000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (1,2,5),true,(344733/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15],⟨areaIndex (2,4,5),false,(864897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[150, 171, 36, 20, 183, 22, 160],⟨areaIndex (4,7,8),true,(148713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[145, 163, 175, 181, 194, 7, 14],⟨areaIndex (0,3,7),true,(26023/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[146, 164, 176, 182, 120, 26, 32],⟨areaIndex (3,7,8),true,(200439/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(200439/1000000)⟩, ⟨areaIndex (0,3,7),true,(26023/125000)⟩, ⟨areaIndex (4,7,8),true,(148713/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(864897/1000000)⟩, ⟨areaIndex (1,2,5),true,(344733/1000000)⟩, ⟨areaIndex (4,5,9),false,(141231/250000)⟩,
   ⟨areaIndex (2,5,9),false,(4677/6250)⟩, ⟨areaIndex (2,5,9),true,(108769/250000)⟩, ⟨areaIndex (1,2,3),true,(344733/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(409761/1000000)⟩, ⟨areaIndex (4,7,9),true,(126569/1000000)⟩, ⟨areaIndex (5,7,9),true,(227483/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[147, 165, 177, 183, 179, 171, 18],⟨areaIndex (4,5,7),true,(352307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[124, 162, 18, 28, 20, 4],⟨areaIndex (2,4,8),false,(650661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 1, 23, 172, 174, 164, 98],⟨areaIndex (3,7,9),true,(54359/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[6, 2, 24, 173, 6],⟨areaIndex (4,5,7),false,(82163/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[7, 163, 21, 29, 176, 166, 100],⟨areaIndex (3,8,9),true,(149081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 7, 171, 175, 196, 35],⟨areaIndex (0,2,7),true,(112139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 8, 172, 176, 177, 23],⟨areaIndex (2,5,7),true,(115471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 162, 9, 166, 198, 131, 1],⟨areaIndex (0,2,8),true,(42993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 163, 10, 167, 179, 1],⟨areaIndex (2,5,8),true,(114529/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 21, 174],⟨areaIndex (0,2,9),true,(61619/200000)⟩⟩,
   .regular ⟨.polynomial 22,[184, 176, 10],⟨areaIndex (2,3,8),true,(386439/1000000)⟩⟩, .regular ⟨.polynomial 0,[14, 181, 4],⟨areaIndex (4,5,7),false,(328213/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(328213/500000)⟩, ⟨areaIndex (2,3,8),true,(386439/1000000)⟩, ⟨areaIndex (0,2,9),true,(61619/200000)⟩,
   ⟨areaIndex (2,5,8),true,(114529/1000000)⟩, ⟨areaIndex (0,2,8),true,(42993/200000)⟩, ⟨areaIndex (2,5,7),true,(115471/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(112139/1000000)⟩, ⟨areaIndex (3,8,9),true,(149081/1000000)⟩, ⟨areaIndex (4,5,7),false,(82163/125000)⟩,
   ⟨areaIndex (3,7,9),true,(54359/500000)⟩, ⟨areaIndex (2,4,8),false,(650661/1000000)⟩, ⟨areaIndex (4,5,7),true,(352307/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 23,[182, 178, 14],⟨areaIndex (2,4,8),true,(334713/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 178, 24],⟨areaIndex (2,5,9),true,(217977/500000)⟩⟩,
   .regular ⟨.polynomial 37,[205, 180, 6, 184, 12],⟨areaIndex (0,2,7),true,(28123/250000)⟩⟩, .regular ⟨.polynomial 26,[34, 1, 187, 186, 138],⟨areaIndex (2,4,9),true,(136097/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[187, 182, 186, 7, 14],⟨areaIndex (2,5,7),true,(28891/250000)⟩⟩, .regular ⟨.polynomial 28,[188, 179, 1, 181, 22],⟨areaIndex (2,3,4),true,(136653/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[189, 180, 2, 182, 140],⟨areaIndex (4,5,9),true,(63071/250000)⟩⟩, .regular ⟨.polynomial 8,[190, 174, 2, 178, 7],⟨areaIndex (2,5,8),true,(14337/125000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 182, 35, 192, 147],⟨areaIndex (0,3,9),true,(82729/500000)⟩⟩, .regular ⟨.polynomial 39,[203, 183, 35, 193, 148],⟨areaIndex (1,3,9),true,(4829/31250)⟩⟩,
   .regular ⟨.polynomial 29,[118, 213, 8, 210, 194, 209, 145],⟨areaIndex (0,4,9),true,(236891/1000000)⟩⟩, .regular ⟨.polynomial 30,[204, 9, 185, 27, 1, 194, 146],⟨areaIndex (1,4,9),true,(9277/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(9277/40000)⟩, ⟨areaIndex (0,4,9),true,(236891/1000000)⟩, ⟨areaIndex (1,3,9),true,(4829/31250)⟩,
   ⟨areaIndex (0,3,9),true,(82729/500000)⟩, ⟨areaIndex (2,5,8),true,(14337/125000)⟩, ⟨areaIndex (4,5,9),true,(63071/250000)⟩,
   ⟨areaIndex (2,3,4),true,(136653/1000000)⟩, ⟨areaIndex (2,5,7),true,(28891/250000)⟩, ⟨areaIndex (2,4,9),true,(136097/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(28123/250000)⟩, ⟨areaIndex (2,5,9),true,(217977/500000)⟩, ⟨areaIndex (2,4,8),true,(334713/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 31,[21, 28, 201, 199, 2, 7, 30],⟨areaIndex (1,3,7),true,(40049/250000)⟩⟩, .regular ⟨.polynomial 34,[222, 35, 216, 202, 220, 190, 173],⟨areaIndex (0,7,9),true,(103111/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[201, 203, 206, 191, 30, 23, 175],⟨areaIndex (5,7,9),true,(228219/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 0, 191, 192, 198, 24, 150],⟨areaIndex (4,7,9),true,(127107/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 29, 202],⟨areaIndex (0,2,3),true,(103419/250000)⟩⟩, .regular ⟨.polynomial 14,[212, 4, 203],⟨areaIndex (1,2,3),true,(86549/250000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 195, 3],⟨areaIndex (2,5,9),true,(436783/1000000)⟩⟩, .regular ⟨.polynomial 17,[12],⟨areaIndex (2,5,9),false,(186929/250000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(563217/1000000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (1,2,5),true,(86549/250000)⟩⟩,
   .regular ⟨.polynomial 21,[16],⟨areaIndex (2,4,5),false,(863347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[188, 209, 36, 20, 221, 22, 198],⟨areaIndex (4,7,8),true,(150147/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(150147/1000000)⟩, ⟨areaIndex (2,4,5),false,(863347/1000000)⟩, ⟨areaIndex (1,2,5),true,(86549/250000)⟩,
   ⟨areaIndex (4,5,9),false,(563217/1000000)⟩, ⟨areaIndex (2,5,9),false,(186929/250000)⟩, ⟨areaIndex (2,5,9),true,(436783/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(86549/250000)⟩, ⟨areaIndex (0,2,3),true,(103419/250000)⟩, ⟨areaIndex (4,7,9),true,(127107/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(228219/1000000)⟩, ⟨areaIndex (0,7,9),true,(103111/1000000)⟩, ⟨areaIndex (1,3,7),true,(40049/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[183, 201, 213, 219, 232, 7, 15],⟨areaIndex (0,3,7),true,(52401/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[184, 202, 214, 220, 158, 26, 32],⟨areaIndex (3,7,8),true,(202151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[185, 203, 215, 221, 217, 209, 19],⟨areaIndex (4,5,7),true,(352701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[162, 200, 19, 28, 21, 4],⟨areaIndex (2,4,8),false,(648367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 1, 23, 210, 212, 202, 136],⟨areaIndex (3,7,9),true,(108747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[6, 2, 24, 211, 6],⟨areaIndex (4,5,7),false,(654783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[7, 201, 22, 29, 214, 204, 138],⟨areaIndex (3,8,9),true,(5987/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 7, 209, 213, 234, 35],⟨areaIndex (0,2,7),true,(11289/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 8, 210, 214, 215, 24],⟨areaIndex (2,5,7),true,(115997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 200, 9, 204, 236, 169, 1],⟨areaIndex (0,2,8),true,(216199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 201, 10, 205, 217, 1],⟨areaIndex (2,5,8),true,(23009/200000)⟩⟩, .regular ⟨.polynomial 36,[3, 21, 212],⟨areaIndex (0,2,9),true,(309001/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(309001/1000000)⟩, ⟨areaIndex (2,5,8),true,(23009/200000)⟩, ⟨areaIndex (0,2,8),true,(216199/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(115997/1000000)⟩, ⟨areaIndex (0,2,7),true,(11289/100000)⟩, ⟨areaIndex (3,8,9),true,(5987/40000)⟩,
   ⟨areaIndex (4,5,7),false,(654783/1000000)⟩, ⟨areaIndex (3,7,9),true,(108747/1000000)⟩, ⟨areaIndex (2,4,8),false,(648367/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(352701/1000000)⟩, ⟨areaIndex (3,7,8),true,(202151/1000000)⟩, ⟨areaIndex (0,3,7),true,(52401/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 0,[13, 218, 3],⟨areaIndex (4,5,7),false,(13087/20000)⟩⟩, .regular ⟨.polynomial 23,[219, 215, 13],⟨areaIndex (2,4,8),true,(336147/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 215, 23],⟨areaIndex (2,5,9),true,(13663/31250)⟩⟩, .regular ⟨.polynomial 37,[242, 217, 5, 221, 11],⟨areaIndex (0,2,7),true,(113067/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[34, 7, 227, 222, 17],⟨areaIndex (2,3,7),true,(46559/500000)⟩⟩, .regular ⟨.polynomial 26,[35, 2, 225, 224, 176],⟨areaIndex (2,4,9),true,(17129/125000)⟩⟩,
   .regular ⟨.polynomial 4,[225, 220, 224, 7, 14],⟨areaIndex (2,5,7),true,(116047/1000000)⟩⟩, .regular ⟨.polynomial 28,[226, 217, 1, 219, 22],⟨areaIndex (2,3,4),true,(68611/500000)⟩⟩,
   .regular ⟨.polynomial 28,[227, 218, 2, 220, 178],⟨areaIndex (4,5,9),true,(31571/125000)⟩⟩, .regular ⟨.polynomial 8,[228, 212, 2, 216, 8],⟨areaIndex (2,5,8),true,(14391/125000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 220, 35, 230, 185],⟨areaIndex (0,3,9),true,(41477/250000)⟩⟩, .regular ⟨.polynomial 39,[241, 221, 35, 231, 186],⟨areaIndex (1,3,9),true,(155281/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(155281/1000000)⟩, ⟨areaIndex (0,3,9),true,(41477/250000)⟩, ⟨areaIndex (2,5,8),true,(14391/125000)⟩,
   ⟨areaIndex (4,5,9),true,(31571/125000)⟩, ⟨areaIndex (2,3,4),true,(68611/500000)⟩, ⟨areaIndex (2,5,7),true,(116047/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(17129/125000)⟩, ⟨areaIndex (2,3,7),true,(46559/500000)⟩, ⟨areaIndex (0,2,7),true,(113067/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(13663/31250)⟩, ⟨areaIndex (2,4,8),true,(336147/1000000)⟩, ⟨areaIndex (4,5,7),false,(13087/20000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[156, 251, 9, 248, 232, 247, 183],⟨areaIndex (0,4,9),true,(237057/1000000)⟩⟩, .regular ⟨.polynomial 30,[242, 10, 223, 27, 1, 232, 184],⟨areaIndex (1,4,9),true,(116439/500000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 28, 239, 237, 2, 7, 30],⟨areaIndex (1,3,7),true,(160769/1000000)⟩⟩, .regular ⟨.polynomial 34,[260, 35, 254, 240, 258, 228, 211],⟨areaIndex (0,7,9),true,(12897/125000)⟩⟩,
   .regular ⟨.polynomial 13,[239, 241, 244, 229, 30, 23, 213],⟨areaIndex (5,7,9),true,(228463/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 0, 229, 230, 236, 24, 188],⟨areaIndex (4,7,9),true,(127309/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 29, 13],⟨areaIndex (0,2,3),true,(415789/1000000)⟩⟩, .regular ⟨.polynomial 14,[250, 4, 14],⟨areaIndex (1,2,3),true,(346887/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 234, 30],⟨areaIndex (2,3,8),true,(388269/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 234, 4],⟨areaIndex (2,5,9),true,(43751/100000)⟩⟩,
   .regular ⟨.polynomial 17,[13],⟨areaIndex (2,5,9),false,(93429/125000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(56249/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(56249/100000)⟩, ⟨areaIndex (2,5,9),false,(93429/125000)⟩, ⟨areaIndex (2,5,9),true,(43751/100000)⟩,
   ⟨areaIndex (2,3,8),true,(388269/1000000)⟩, ⟨areaIndex (1,2,3),true,(346887/1000000)⟩, ⟨areaIndex (0,2,3),true,(415789/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(127309/1000000)⟩, ⟨areaIndex (5,7,9),true,(228463/1000000)⟩, ⟨areaIndex (0,7,9),true,(12897/125000)⟩,
   ⟨areaIndex (1,3,7),true,(160769/1000000)⟩, ⟨areaIndex (1,4,9),true,(116439/500000)⟩, ⟨areaIndex (0,4,9),true,(237057/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 18,[4],⟨areaIndex (1,2,5),true,(346887/1000000)⟩⟩, .regular ⟨.polynomial 21,[17],⟨areaIndex (2,4,5),false,(431389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[227, 21, 37, 22, 260, 24, 237],⟨areaIndex (4,7,8),true,(150879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[222, 240, 252, 258, 271, 8, 16],⟨areaIndex (0,3,7),true,(42053/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[223, 241, 253, 259, 197, 7, 33],⟨areaIndex (3,7,8),true,(202857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[224, 242, 254, 260, 256, 248, 20],⟨areaIndex (4,5,7),true,(176443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[201, 239, 20, 9, 22, 4],⟨areaIndex (2,4,8),false,(32369/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 1, 24, 249, 251, 241, 175],⟨areaIndex (3,7,9),true,(108757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[6, 2, 25, 250, 6],⟨areaIndex (4,5,7),false,(653731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[7, 240, 23, 31, 253, 243, 177],⟨areaIndex (3,8,9),true,(29991/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 7, 248, 252, 273, 36],⟨areaIndex (0,2,7),true,(2831/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 8, 249, 253, 254, 25],⟨areaIndex (2,5,7),true,(29059/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(29059/250000)⟩, ⟨areaIndex (0,2,7),true,(2831/25000)⟩, ⟨areaIndex (3,8,9),true,(29991/200000)⟩,
   ⟨areaIndex (4,5,7),false,(653731/1000000)⟩, ⟨areaIndex (3,7,9),true,(108757/1000000)⟩, ⟨areaIndex (2,4,8),false,(32369/50000)⟩,
   ⟨areaIndex (4,5,7),true,(176443/500000)⟩, ⟨areaIndex (3,7,8),true,(202857/1000000)⟩, ⟨areaIndex (0,3,7),true,(42053/200000)⟩,
   ⟨areaIndex (4,7,8),true,(150879/1000000)⟩, ⟨areaIndex (2,4,5),false,(431389/500000)⟩, ⟨areaIndex (1,2,5),true,(346887/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 239, 9, 243, 275, 208, 1],⟨areaIndex (0,2,8),true,(21677/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 240, 10, 244, 256, 1],⟨areaIndex (2,5,8),true,(1801/15625)⟩⟩,
   .regular ⟨.polynomial 36,[3, 22, 251],⟨areaIndex (0,2,9),true,(38677/125000)⟩⟩, .regular ⟨.polynomial 0,[13, 257, 3],⟨areaIndex (4,5,7),false,(326771/500000)⟩⟩,
   .regular ⟨.polynomial 23,[258, 254, 13],⟨areaIndex (2,4,8),true,(336879/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 254, 24],⟨areaIndex (2,5,9),true,(437699/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[281, 256, 5, 260, 11],⟨areaIndex (0,2,7),true,(56661/500000)⟩⟩, .regular ⟨.polynomial 41,[35, 7, 266, 261, 17],⟨areaIndex (2,3,7),true,(46647/500000)⟩⟩,
   .regular ⟨.polynomial 26,[36, 2, 264, 263, 215],⟨areaIndex (2,4,9),true,(6869/50000)⟩⟩, .regular ⟨.polynomial 4,[264, 259, 263, 7, 14],⟨areaIndex (2,5,7),true,(23251/200000)⟩⟩,
   .regular ⟨.polynomial 28,[265, 256, 1, 258, 22],⟨areaIndex (2,3,4),true,(137457/1000000)⟩⟩, .regular ⟨.polynomial 28,[266, 257, 2, 259, 217],⟨areaIndex (4,5,9),true,(126337/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(126337/500000)⟩, ⟨areaIndex (2,3,4),true,(137457/1000000)⟩, ⟨areaIndex (2,5,7),true,(23251/200000)⟩,
   ⟨areaIndex (2,4,9),true,(6869/50000)⟩, ⟨areaIndex (2,3,7),true,(46647/500000)⟩, ⟨areaIndex (0,2,7),true,(56661/500000)⟩,
   ⟨areaIndex (2,5,9),true,(437699/1000000)⟩, ⟨areaIndex (2,4,8),true,(336879/1000000)⟩, ⟨areaIndex (4,5,7),false,(326771/500000)⟩,
   ⟨areaIndex (0,2,9),true,(38677/125000)⟩, ⟨areaIndex (2,5,8),true,(1801/15625)⟩, ⟨areaIndex (0,2,8),true,(21677/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 8,[267, 251, 2, 255, 8],⟨areaIndex (2,5,8),true,(1153/10000)⟩⟩, .regular ⟨.polynomial 38,[10, 259, 36, 269, 224],⟨areaIndex (0,3,9),true,(41521/250000)⟩⟩,
   .regular ⟨.polynomial 39,[280, 260, 36, 270, 225],⟨areaIndex (1,3,9),true,(15557/100000)⟩⟩, .regular ⟨.polynomial 29,[195, 290, 9, 287, 271, 286, 222],⟨areaIndex (0,4,9),true,(237121/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[281, 10, 262, 27, 1, 271, 223],⟨areaIndex (1,4,9),true,(233257/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 28, 278, 276, 2, 7, 30],⟨areaIndex (1,3,7),true,(161023/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[299, 36, 293, 279, 297, 267, 250],⟨areaIndex (0,7,9),true,(129/1250)⟩⟩, .regular ⟨.polynomial 13,[278, 280, 283, 268, 30, 23, 252],⟨areaIndex (5,7,9),true,(7143/31250)⟩⟩,
   .regular ⟨.polynomial 40,[13, 28, 12],⟨areaIndex (0,2,3),true,(416881/1000000)⟩⟩, .regular ⟨.polynomial 14,[288, 3, 13],⟨areaIndex (1,2,3),true,(347317/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 272, 29],⟨areaIndex (2,3,8),true,(389151/1000000)⟩⟩, .regular ⟨.polynomial 15,[13, 272, 3],⟨areaIndex (2,5,9),true,(437831/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(437831/1000000)⟩, ⟨areaIndex (2,3,8),true,(389151/1000000)⟩, ⟨areaIndex (1,2,3),true,(347317/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(416881/1000000)⟩, ⟨areaIndex (5,7,9),true,(7143/31250)⟩, ⟨areaIndex (0,7,9),true,(129/1250)⟩,
   ⟨areaIndex (1,3,7),true,(161023/1000000)⟩, ⟨areaIndex (1,4,9),true,(233257/1000000)⟩, ⟨areaIndex (0,4,9),true,(237121/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(15557/100000)⟩, ⟨areaIndex (0,3,9),true,(41521/250000)⟩, ⟨areaIndex (2,5,8),true,(1153/10000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[12],⟨areaIndex (2,5,9),false,(373663/500000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(562169/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (1,2,5),true,(347317/1000000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (2,4,5),false,(862543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[265, 20, 36, 21, 298, 23, 275],⟨areaIndex (4,7,8),true,(37809/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[260, 278, 290, 296, 309, 8, 15],⟨areaIndex (0,3,7),true,(21057/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[261, 279, 291, 297, 235, 7, 32],⟨areaIndex (3,7,8),true,(203193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[262, 280, 292, 298, 294, 286, 19],⟨areaIndex (4,5,7),true,(70591/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[239, 277, 19, 9, 21, 4],⟨areaIndex (2,4,8),false,(32349/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 1, 23, 287, 289, 279, 213],⟨areaIndex (3,7,9),true,(108761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[6, 2, 24, 288, 6],⟨areaIndex (4,5,7),false,(81661/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[7, 278, 22, 30, 291, 281, 215],⟨areaIndex (3,8,9),true,(30019/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(30019/200000)⟩, ⟨areaIndex (4,5,7),false,(81661/125000)⟩, ⟨areaIndex (3,7,9),true,(108761/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(32349/50000)⟩, ⟨areaIndex (4,5,7),true,(70591/200000)⟩, ⟨areaIndex (3,7,8),true,(203193/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(21057/100000)⟩, ⟨areaIndex (4,7,8),true,(37809/250000)⟩, ⟨areaIndex (2,4,5),false,(862543/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(347317/1000000)⟩, ⟨areaIndex (4,5,9),false,(562169/1000000)⟩, ⟨areaIndex (2,5,9),false,(373663/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 7, 286, 290, 311, 35],⟨areaIndex (0,2,7),true,(7087/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 8, 287, 291, 292, 24],⟨areaIndex (2,5,7),true,(29083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 277, 9, 281, 313, 246, 1],⟨areaIndex (0,2,8),true,(108513/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 278, 10, 282, 294, 1],⟨areaIndex (2,5,8),true,(28839/250000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 21, 289],⟨areaIndex (0,2,9),true,(38699/125000)⟩⟩, .regular ⟨.polynomial 0,[13, 295, 3],⟨areaIndex (4,5,7),false,(653211/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[296, 292, 13],⟨areaIndex (2,4,8),true,(84309/250000)⟩⟩, .regular ⟨.polynomial 24,[5, 292, 23],⟨areaIndex (2,5,9),true,(109477/250000)⟩⟩,
   .regular ⟨.polynomial 37,[319, 294, 5, 298, 11],⟨areaIndex (0,2,7),true,(113429/1000000)⟩⟩, .regular ⟨.polynomial 41,[34, 7, 304, 299, 17],⟨areaIndex (2,3,7),true,(46683/500000)⟩⟩,
   .regular ⟨.polynomial 26,[35, 2, 302, 301, 253],⟨areaIndex (2,4,9),true,(5501/40000)⟩⟩, .regular ⟨.polynomial 4,[302, 297, 301, 7, 14],⟨areaIndex (2,5,7),true,(5817/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(5817/50000)⟩, ⟨areaIndex (2,4,9),true,(5501/40000)⟩, ⟨areaIndex (2,3,7),true,(46683/500000)⟩,
   ⟨areaIndex (0,2,7),true,(113429/1000000)⟩, ⟨areaIndex (2,5,9),true,(109477/250000)⟩, ⟨areaIndex (2,4,8),true,(84309/250000)⟩,
   ⟨areaIndex (4,5,7),false,(653211/1000000)⟩, ⟨areaIndex (0,2,9),true,(38699/125000)⟩, ⟨areaIndex (2,5,8),true,(28839/250000)⟩,
   ⟨areaIndex (0,2,8),true,(108513/500000)⟩, ⟨areaIndex (2,5,7),true,(29083/250000)⟩, ⟨areaIndex (0,2,7),true,(7087/62500)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[303, 294, 1, 296, 22],⟨areaIndex (2,3,4),true,(137559/1000000)⟩⟩, .regular ⟨.polynomial 28,[304, 295, 2, 297, 255],⟨areaIndex (4,5,9),true,(126359/500000)⟩⟩,
   .regular ⟨.polynomial 8,[305, 289, 2, 293, 8],⟨areaIndex (2,5,8),true,(115371/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 297, 35, 307, 262],⟨areaIndex (0,3,9),true,(166157/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[318, 298, 35, 308, 263],⟨areaIndex (1,3,9),true,(31137/200000)⟩⟩, .regular ⟨.polynomial 30,[318, 9, 299, 26, 0, 308, 260],⟨areaIndex (1,4,9),true,(116713/500000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 27, 315, 313, 1, 6, 29],⟨areaIndex (1,3,7),true,(80573/500000)⟩⟩, .regular ⟨.polynomial 13,[314, 316, 319, 304, 28, 21, 288],⟨areaIndex (5,7,9),true,(45729/200000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 26, 10],⟨areaIndex (0,2,3),true,(83473/200000)⟩⟩, .regular ⟨.polynomial 14,[324, 2, 11],⟨areaIndex (1,2,3),true,(43439/125000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 308, 27],⟨areaIndex (2,3,8),true,(389559/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 308, 3],⟨areaIndex (2,5,9),true,(87597/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(87597/200000)⟩, ⟨areaIndex (2,3,8),true,(389559/1000000)⟩, ⟨areaIndex (1,2,3),true,(43439/125000)⟩,
   ⟨areaIndex (0,2,3),true,(83473/200000)⟩, ⟨areaIndex (5,7,9),true,(45729/200000)⟩, ⟨areaIndex (1,3,7),true,(80573/500000)⟩,
   ⟨areaIndex (1,4,9),true,(116713/500000)⟩, ⟨areaIndex (1,3,9),true,(31137/200000)⟩, ⟨areaIndex (0,3,9),true,(166157/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(115371/1000000)⟩, ⟨areaIndex (4,5,9),true,(126359/500000)⟩, ⟨areaIndex (2,3,4),true,(137559/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 17,[10],⟨areaIndex (2,5,9),false,(373641/500000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(112403/200000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (1,2,5),true,(43439/125000)⟩⟩, .regular ⟨.polynomial 21,[14],⟨areaIndex (2,4,5),false,(862441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[301, 18, 34, 19, 334, 21, 311],⟨areaIndex (4,7,8),true,(75703/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[296, 314, 326, 332, 345, 8, 13],⟨areaIndex (0,3,7),true,(210701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[297, 315, 327, 333, 271, 7, 30],⟨areaIndex (3,7,8),true,(40671/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[298, 316, 328, 334, 330, 322, 17],⟨areaIndex (4,5,7),true,(44123/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[275, 313, 17, 9, 19, 4],⟨areaIndex (2,4,8),false,(64681/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 1, 21, 323, 325, 315, 249],⟨areaIndex (3,7,9),true,(108763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[6, 2, 22, 324, 6],⟨areaIndex (4,5,7),false,(653101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[2, 6, 321, 325, 346, 32],⟨areaIndex (0,2,7),true,(56729/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(56729/500000)⟩, ⟨areaIndex (4,5,7),false,(653101/1000000)⟩, ⟨areaIndex (3,7,9),true,(108763/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(64681/100000)⟩, ⟨areaIndex (4,5,7),true,(44123/125000)⟩, ⟨areaIndex (3,7,8),true,(40671/200000)⟩,
   ⟨areaIndex (0,3,7),true,(210701/1000000)⟩, ⟨areaIndex (4,7,8),true,(75703/500000)⟩, ⟨areaIndex (2,4,5),false,(862441/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(43439/125000)⟩, ⟨areaIndex (4,5,9),false,(112403/200000)⟩, ⟨areaIndex (2,5,9),false,(373641/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 7, 322, 326, 327, 21],⟨areaIndex (2,5,7),true,(116373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 312, 8, 316, 348, 281, 1],⟨areaIndex (0,2,8),true,(10857/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[3, 313, 9, 317, 329, 1],⟨areaIndex (2,5,8),true,(23079/200000)⟩⟩, .regular ⟨.polynomial 0,[11, 329, 2],⟨areaIndex (4,5,7),false,(163267/250000)⟩⟩,
   .regular ⟨.polynomial 23,[330, 326, 11],⟨areaIndex (2,4,8),true,(168703/500000)⟩⟩, .regular ⟨.polynomial 24,[4, 326, 21],⟨areaIndex (2,5,9),true,(219009/500000)⟩⟩,
   .regular ⟨.polynomial 37,[353, 328, 4, 332, 9],⟨areaIndex (0,2,7),true,(4539/40000)⟩⟩, .regular ⟨.polynomial 41,[30, 6, 338, 333, 15],⟨areaIndex (2,3,7),true,(93397/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[31, 2, 336, 335, 287],⟨areaIndex (2,4,9),true,(137591/1000000)⟩⟩, .regular ⟨.polynomial 4,[336, 331, 335, 6, 12],⟨areaIndex (2,5,7),true,(14547/125000)⟩⟩,
   .regular ⟨.polynomial 28,[337, 328, 1, 330, 20],⟨areaIndex (2,3,4),true,(17201/125000)⟩⟩, .regular ⟨.polynomial 28,[338, 329, 2, 331, 289],⟨areaIndex (4,5,9),true,(126369/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(126369/500000)⟩, ⟨areaIndex (2,3,4),true,(17201/125000)⟩, ⟨areaIndex (2,5,7),true,(14547/125000)⟩,
   ⟨areaIndex (2,4,9),true,(137591/1000000)⟩, ⟨areaIndex (2,3,7),true,(93397/1000000)⟩, ⟨areaIndex (0,2,7),true,(4539/40000)⟩,
   ⟨areaIndex (2,5,9),true,(219009/500000)⟩, ⟨areaIndex (2,4,8),true,(168703/500000)⟩, ⟨areaIndex (4,5,7),false,(163267/250000)⟩,
   ⟨areaIndex (2,5,8),true,(23079/200000)⟩, ⟨areaIndex (0,2,8),true,(10857/50000)⟩, ⟨areaIndex (2,5,7),true,(116373/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 8,[339, 323, 2, 327, 8],⟨areaIndex (2,5,8),true,(115401/1000000)⟩⟩, .regular ⟨.polynomial 39,[351, 331, 31, 341, 296],⟨areaIndex (1,3,9),true,(155737/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[351, 8, 332, 23, 0, 341, 293],⟨areaIndex (1,4,9),true,(116753/500000)⟩⟩, .regular ⟨.polynomial 31,[17, 24, 348, 346, 1, 5, 26],⟨areaIndex (1,3,7),true,(403/2500)⟩⟩,
   .regular ⟨.polynomial 14,[355, 0, 8],⟨areaIndex (1,2,3),true,(347597/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 339, 22],⟨areaIndex (2,3,8),true,(48719/125000)⟩⟩,
   .regular ⟨.polynomial 17,[6],⟨areaIndex (2,5,9),false,(373631/500000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (1,2,5),true,(347597/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9],⟨areaIndex (2,4,5),false,(107799/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[330, 13, 27, 14, 363, 16, 340],⟨areaIndex (4,7,8),true,(151483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[325, 343, 355, 361, 357, 349, 10],⟨areaIndex (4,5,7),true,(352997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[302, 340, 10, 5, 12, 2],⟨areaIndex (2,4,8),false,(646733/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(646733/1000000)⟩, ⟨areaIndex (4,5,7),true,(352997/1000000)⟩, ⟨areaIndex (4,7,8),true,(151483/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(107799/125000)⟩, ⟨areaIndex (1,2,5),true,(347597/1000000)⟩, ⟨areaIndex (2,5,9),false,(373631/500000)⟩,
   ⟨areaIndex (2,3,8),true,(48719/125000)⟩, ⟨areaIndex (1,2,3),true,(347597/1000000)⟩, ⟨areaIndex (1,3,7),true,(403/2500)⟩,
   ⟨areaIndex (1,4,9),true,(116753/500000)⟩, ⟨areaIndex (1,3,9),true,(155737/1000000)⟩, ⟨areaIndex (2,5,8),true,(115401/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 1, 14, 350, 352, 342, 276],⟨areaIndex (3,7,9),true,(27191/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[4, 2, 15, 351, 4],⟨areaIndex (4,5,7),false,(81627/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 4, 348, 352, 353, 13],⟨areaIndex (2,5,7),true,(116391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[1, 338, 5, 342, 354, 0],⟨areaIndex (2,5,8),true,(28853/250000)⟩⟩,
   .regular ⟨.polynomial 23,[354, 350, 6],⟨areaIndex (2,4,8),true,(337483/1000000)⟩⟩, .regular ⟨.polynomial 4,[356, 351, 355, 1, 5],⟨areaIndex (2,5,7),true,(116393/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[368, 348, 15, 358, 313],⟨areaIndex (1,3,9),true,(155761/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 11, 364, 362, 0, 1, 12],⟨areaIndex (1,3,7),true,(6449/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(6449/40000)⟩, ⟨areaIndex (1,3,9),true,(155761/1000000)⟩, ⟨areaIndex (2,5,7),true,(116393/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(337483/1000000)⟩, ⟨areaIndex (2,5,8),true,(28853/250000)⟩, ⟨areaIndex (2,5,7),true,(116391/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(81627/125000)⟩, ⟨areaIndex (3,7,9),true,(27191/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(6449/40000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(337483/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppppStage0
