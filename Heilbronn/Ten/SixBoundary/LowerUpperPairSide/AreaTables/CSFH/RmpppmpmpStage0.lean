module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(639163/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((163943/500000),(881577/1000000)), ((497311/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((218141/500000),(907/1000)), ((120233/1000000),(325489/500000)), ((116557/1000000),(671903/1000000)), ((444897/1000000),(896161/1000000)), ((71/100),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(53851/62500)⟩, ⟨areaIndex (2,4,9),false,(81962949/125000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(334005699/500000000)⟩, ⟨areaIndex (1,8,9),false,(800139311199/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(160376264137/200000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(158752591/250000000)⟩,
   ⟨areaIndex (0,2,3),false,(875281938949/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(163943/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(171901981709/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(132327479833/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (53851/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (81962949/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (334005699/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (800139311199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (160376264137/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (158752591/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (875281938949/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (163943/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (171901981709/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (132327479833/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 3 2 4 5 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 4 0 1 3 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 4 0 5 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 7 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 1 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 1 2 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,1,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,5,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,7,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,5,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (0,8,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (4,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 3 0 2 5 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 5 0 3 4 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 7 1 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 8 0 2 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,2,3,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,3,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,3,4,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,4,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (1,3,4) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,4,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 32, 26],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[34, 30, 33, 31, 4],⟨areaIndex (2,5,7),true,(71133/500000)⟩⟩,
   .regular ⟨.polynomial 2,[43, 22, 39, 0, 4],⟨areaIndex (1,5,7),true,(129147/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 18, 0, 22, 2],⟨areaIndex (1,5,8),true,(98219/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 19, 2, 23, 3],⟨areaIndex (2,5,8),true,(12473/125000)⟩⟩, .regular ⟨.polynomial 5,[35, 41, 23, 48, 34, 42, 12],⟨areaIndex (2,5,7),true,(150873/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 35, 42, 59, 56, 48, 9],⟨areaIndex (0,1,7),true,(99653/1000000)⟩⟩, .regular ⟨.polynomial 7,[21, 60, 52, 37, 53, 36, 8],⟨areaIndex (0,5,7),true,(67419/500000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 61, 52, 37, 53, 36, 9],⟨areaIndex (0,7,8),true,(25381/250000)⟩⟩, .regular ⟨.polynomial 9,[46, 38, 29, 51, 45, 39, 12],⟨areaIndex (1,5,7),true,(45277/250000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 29, 58, 43, 61, 34, 20],⟨areaIndex (2,4,8),true,(59743/500000)⟩⟩, .regular ⟨.polynomial 11,[53, 31, 40, 48, 51, 35, 13],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(10269/100000)⟩, ⟨areaIndex (2,4,8),true,(59743/500000)⟩, ⟨areaIndex (1,5,7),true,(45277/250000)⟩,
   ⟨areaIndex (0,7,8),true,(25381/250000)⟩, ⟨areaIndex (0,5,7),true,(67419/500000)⟩, ⟨areaIndex (0,1,7),true,(99653/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(150873/1000000)⟩, ⟨areaIndex (2,5,8),true,(12473/125000)⟩, ⟨areaIndex (1,5,8),true,(98219/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(129147/1000000)⟩, ⟨areaIndex (2,5,7),true,(71133/500000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[69, 29, 49, 60, 67, 34, 22],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 63, 49],⟨areaIndex (0,1,3),true,(285653/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 59, 28],⟨areaIndex (0,5,9),true,(160419/500000)⟩⟩, .regular ⟨.polynomial 15,[6, 60, 28],⟨areaIndex (0,8,9),true,(71881/250000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 4, 39],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩, .regular ⟨.polynomial 17,[4, 13, 34],⟨areaIndex (1,4,5),true,(151929/500000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 43, 32],⟨areaIndex (2,5,9),true,(336873/1000000)⟩⟩, .regular ⟨.polynomial 19,[46],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[69],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 21,[55],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[35, 55, 73, 75, 71, 12, 45],⟨areaIndex (4,7,8),true,(47907/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(47907/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(336873/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(151929/500000)⟩, ⟨areaIndex (1,3,4),true,(28869/100000)⟩, ⟨areaIndex (0,8,9),true,(71881/250000)⟩,
   ⟨areaIndex (0,5,9),true,(160419/500000)⟩, ⟨areaIndex (0,1,3),true,(285653/1000000)⟩, ⟨areaIndex (1,4,8),true,(112639/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[33, 41, 71, 72, 10, 7, 61],⟨areaIndex (1,3,8),true,(334961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[34, 42, 72, 73, 18, 13, 15],⟨areaIndex (1,7,8),true,(5489/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[35, 43, 73, 74, 80, 60, 59],⟨areaIndex (2,3,8),true,(328741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[36, 44, 74, 75, 77, 50, 47],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[34, 48, 18, 64, 66, 59, 9],⟨areaIndex (2,7,9),true,(23181/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[34, 46, 25, 16, 69, 58, 23],⟨areaIndex (2,7,8),true,(50197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[34, 43, 65, 4, 13, 52, 51],⟨areaIndex (3,4,7),true,(23149/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[34, 0, 60, 63, 89, 17, 87],⟨areaIndex (0,1,7),true,(7831/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[35, 1, 61, 64, 73, 69, 14],⟨areaIndex (1,5,7),true,(103013/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[36, 2, 62, 65, 72, 8, 20],⟨areaIndex (1,7,8),true,(129419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[37, 3, 63, 66, 12, 58],⟨areaIndex (3,5,7),false,(64151/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[38, 4, 64, 67, 15, 12],⟨areaIndex (4,5,7),false,(17589/31250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(17589/31250)⟩, ⟨areaIndex (3,5,7),false,(64151/100000)⟩, ⟨areaIndex (1,7,8),true,(129419/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(103013/500000)⟩, ⟨areaIndex (0,1,7),true,(7831/62500)⟩, ⟨areaIndex (3,4,7),true,(23149/200000)⟩,
   ⟨areaIndex (2,7,8),true,(50197/500000)⟩, ⟨areaIndex (2,7,9),true,(23181/200000)⟩, ⟨areaIndex (3,7,8),true,(115293/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(328741/1000000)⟩, ⟨areaIndex (1,7,8),true,(5489/50000)⟩, ⟨areaIndex (1,3,8),true,(334961/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[14, 55, 31, 9, 90, 15],⟨areaIndex (0,2,8),true,(131817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[17, 54, 32, 26, 38, 37],⟨areaIndex (2,8,9),false,(721981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[39, 54, 9, 67, 17, 87, 23],⟨areaIndex (0,5,7),true,(284933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[40, 55, 10, 68, 2, 87, 23],⟨areaIndex (0,7,8),true,(25219/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 53, 11, 10, 74, 62, 61],⟨areaIndex (3,4,7),true,(116959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 56, 13, 60, 74, 35],⟨areaIndex (2,5,8),true,(122481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 57, 18, 59, 95, 21, 94],⟨areaIndex (0,2,8),true,(166103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 58, 19, 60, 92, 4],⟨areaIndex (0,5,8),true,(93179/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 59],⟨areaIndex (1,3,5),true,(729269/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 60],⟨areaIndex (2,3,5),true,(175061/250000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 96, 82],⟨areaIndex (0,1,3),true,(4864/15625)⟩⟩, .regular ⟨.polynomial 25,[95, 3, 64],⟨areaIndex (0,4,5),true,(279179/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(279179/1000000)⟩, ⟨areaIndex (0,1,3),true,(4864/15625)⟩, ⟨areaIndex (2,3,5),true,(175061/250000)⟩,
   ⟨areaIndex (1,3,5),true,(729269/1000000)⟩, ⟨areaIndex (0,5,8),true,(93179/1000000)⟩, ⟨areaIndex (0,2,8),true,(166103/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(122481/1000000)⟩, ⟨areaIndex (3,4,7),true,(116959/1000000)⟩, ⟨areaIndex (0,7,8),true,(25219/200000)⟩,
   ⟨areaIndex (0,5,7),true,(284933/1000000)⟩, ⟨areaIndex (2,8,9),false,(721981/1000000)⟩, ⟨areaIndex (0,2,8),true,(131817/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[9, 93, 62],⟨areaIndex (0,5,9),true,(470933/1000000)⟩⟩, .regular ⟨.polynomial 26,[57, 10, 94],⟨areaIndex (5,7,9),false,(125551/250000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 95, 63],⟨areaIndex (0,8,9),true,(62419/200000)⟩⟩, .regular ⟨.polynomial 28,[83, 80, 10],⟨areaIndex (2,3,4),true,(302959/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[41, 10, 69],⟨areaIndex (2,4,5),true,(334967/1000000)⟩⟩, .regular ⟨.polynomial 30,[82, 24, 69],⟨areaIndex (2,4,9),true,(60381/200000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 25, 67],⟨areaIndex (2,8,9),true,(309299/1000000)⟩⟩, .regular ⟨.polynomial 32,[74, 27, 70],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[73, 32, 71],⟨areaIndex (4,5,7),true,(140907/500000)⟩⟩, .regular ⟨.polynomial 34,[115, 11, 36, 100, 69],⟨areaIndex (1,2,5),true,(52023/500000)⟩⟩,
   .regular ⟨.polynomial 35,[116, 4, 111, 96, 69],⟨areaIndex (1,2,4),true,(47283/500000)⟩⟩, .regular ⟨.polynomial 36,[102, 3, 95, 13, 65],⟨areaIndex (2,3,7),true,(94067/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(94067/1000000)⟩, ⟨areaIndex (1,2,4),true,(47283/500000)⟩, ⟨areaIndex (1,2,5),true,(52023/500000)⟩,
   ⟨areaIndex (4,5,7),true,(140907/500000)⟩, ⟨areaIndex (3,5,7),true,(301293/1000000)⟩, ⟨areaIndex (2,8,9),true,(309299/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(60381/200000)⟩, ⟨areaIndex (2,4,5),true,(334967/1000000)⟩, ⟨areaIndex (2,3,4),true,(302959/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(62419/200000)⟩, ⟨areaIndex (5,7,9),false,(125551/250000)⟩, ⟨areaIndex (0,5,9),true,(470933/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[113, 84, 12, 8, 40],⟨areaIndex (0,3,4),true,(32331/200000)⟩⟩, .regular ⟨.polynomial 38,[13, 76, 22, 78, 25],⟨areaIndex (0,5,8),true,(11651/125000)⟩⟩,
   .regular ⟨.polynomial 3,[17, 77, 29, 81, 27],⟨areaIndex (1,5,8),true,(13559/100000)⟩⟩, .regular ⟨.polynomial 4,[17, 78, 57, 82, 28],⟨areaIndex (2,5,8),true,(61693/500000)⟩⟩,
   .regular ⟨.polynomial 39,[43, 100, 58, 17, 25, 107, 70],⟨areaIndex (0,2,7),true,(50199/500000)⟩⟩, .regular ⟨.polynomial 5,[12, 101, 8, 108, 94, 20, 72],⟨areaIndex (2,5,7),true,(156111/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 2, 88, 45, 114, 20, 46],⟨areaIndex (0,3,8),true,(76987/500000)⟩⟩, .regular ⟨.polynomial 41,[110, 10, 22, 96, 9, 26, 45],⟨areaIndex (1,4,7),true,(117089/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[21, 85, 23, 116, 123, 90, 78],⟨areaIndex (1,4,8),true,(59889/500000)⟩⟩, .regular ⟨.polynomial 42,[123, 86, 23, 117, 48, 91, 79],⟨areaIndex (2,4,8),true,(16619/125000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 120, 10],⟨areaIndex (0,2,3),true,(57493/200000)⟩⟩, .regular ⟨.polynomial 44,[119, 9, 88],⟨areaIndex (0,4,5),true,(34901/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(34901/125000)⟩, ⟨areaIndex (0,2,3),true,(57493/200000)⟩, ⟨areaIndex (2,4,8),true,(16619/125000)⟩,
   ⟨areaIndex (1,4,8),true,(59889/500000)⟩, ⟨areaIndex (1,4,7),true,(117089/1000000)⟩, ⟨areaIndex (0,3,8),true,(76987/500000)⟩,
   ⟨areaIndex (2,5,7),true,(156111/1000000)⟩, ⟨areaIndex (0,2,7),true,(50199/500000)⟩, ⟨areaIndex (2,5,8),true,(61693/500000)⟩,
   ⟨areaIndex (1,5,8),true,(13559/100000)⟩, ⟨areaIndex (0,5,8),true,(11651/125000)⟩, ⟨areaIndex (0,3,4),true,(32331/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[108, 4, 31],⟨areaIndex (1,3,4),true,(40881/125000)⟩⟩, .regular ⟨.polynomial 45,[79, 10, 92],⟨areaIndex (1,3,8),false,(761581/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 11, 91],⟨areaIndex (1,4,5),true,(21773/62500)⟩⟩, .regular ⟨.polynomial 46,[15, 104, 34],⟨areaIndex (2,3,4),true,(152013/500000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 12, 93],⟨areaIndex (2,4,5),true,(174669/500000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(325331/500000)⟩⟩,
   .support 48 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [21, 28] ⟨areaIndex (4,5,9),true,(143467/1000000)⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (0,2,5),true,(34901/125000)⟩⟩,
   .regular ⟨.polynomial 21,[34],⟨areaIndex (3,4,5),false,(74939/250000)⟩⟩, .regular ⟨.polynomial 49,[5],⟨areaIndex (2,4,5),false,(347987/500000)⟩⟩,
   .regular ⟨.polynomial 49,[5],⟨areaIndex (2,3,4),false,(325331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[95, 23, 133, 18, 131, 13, 105],⟨areaIndex (4,7,8),true,(24311/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(24311/250000)⟩, ⟨areaIndex (2,3,4),false,(325331/500000)⟩, ⟨areaIndex (2,4,5),false,(347987/500000)⟩,
   ⟨areaIndex (3,4,5),false,(74939/250000)⟩, ⟨areaIndex (0,2,5),true,(34901/125000)⟩, ⟨areaIndex (4,5,9),true,(143467/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(325331/500000)⟩, ⟨areaIndex (2,4,5),true,(174669/500000)⟩, ⟨areaIndex (2,3,4),true,(152013/500000)⟩,
   ⟨areaIndex (1,4,5),true,(21773/62500)⟩, ⟨areaIndex (1,3,8),false,(761581/1000000)⟩, ⟨areaIndex (1,3,4),true,(40881/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[94, 103, 22, 17, 142, 127, 26],⟨areaIndex (1,2,8),true,(23733/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[94, 102, 23, 133, 38, 12, 40],⟨areaIndex (1,3,8),true,(181643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[95, 103, 24, 134, 15, 10, 40],⟨areaIndex (2,3,8),true,(338929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[96, 104, 25, 135, 137, 46, 31],⟨areaIndex (3,7,8),true,(30211/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[96, 102, 133, 49, 146, 30, 126],⟨areaIndex (1,2,7),true,(94167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[15, 1, 55, 125, 127, 120, 34],⟨areaIndex (2,7,9),true,(119413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[95, 107, 27, 21, 1, 119, 24],⟨areaIndex (2,7,8),true,(101697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[95, 104, 126, 57, 18, 113, 112],⟨areaIndex (3,4,7),true,(120203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 0, 121, 32, 34, 47, 17],⟨areaIndex (1,5,7),true,(228731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 1, 122, 33, 8, 7, 24],⟨areaIndex (1,7,8),true,(1711/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 2, 123, 34, 72, 118],⟨areaIndex (3,5,7),false,(632791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 3, 124, 35, 13, 14],⟨areaIndex (4,5,7),false,(21549/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(21549/40000)⟩, ⟨areaIndex (3,5,7),false,(632791/1000000)⟩, ⟨areaIndex (1,7,8),true,(1711/12500)⟩,
   ⟨areaIndex (1,5,7),true,(228731/1000000)⟩, ⟨areaIndex (3,4,7),true,(120203/1000000)⟩, ⟨areaIndex (2,7,8),true,(101697/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(119413/1000000)⟩, ⟨areaIndex (1,2,7),true,(94167/1000000)⟩, ⟨areaIndex (3,7,8),true,(30211/250000)⟩,
   ⟨areaIndex (2,3,8),true,(338929/1000000)⟩, ⟨areaIndex (1,3,8),true,(181643/500000)⟩, ⟨areaIndex (1,2,8),true,(23733/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[74, 40, 30, 36, 154, 49, 151],⟨areaIndex (0,1,7),true,(32643/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[75, 116, 33, 10, 140, 103],⟨areaIndex (1,3,8),false,(744407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 115, 34, 28, 20, 98],⟨areaIndex (2,8,9),false,(709083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[21, 115, 9, 128, 19, 27, 50],⟨areaIndex (0,5,7),true,(306611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[22, 116, 10, 129, 57, 148, 49],⟨areaIndex (0,7,8),true,(33691/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 114, 11, 10, 25, 123, 122],⟨areaIndex (3,4,7),true,(120677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 117, 14, 121, 57, 9],⟨areaIndex (1,5,8),true,(28159/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 118, 15, 122, 57, 37],⟨areaIndex (2,5,8),true,(3933/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[8, 119, 20, 121, 157, 24, 39],⟨areaIndex (0,2,8),true,(174693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[9, 120, 21, 122, 33, 5],⟨areaIndex (0,5,8),true,(101129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[10, 121, 22, 123, 47, 48, 17],⟨areaIndex (1,2,8),true,(96019/1000000)⟩⟩, .regular ⟨.polynomial 22,[13, 122],⟨areaIndex (1,3,5),true,(73673/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(73673/100000)⟩, ⟨areaIndex (1,2,8),true,(96019/1000000)⟩, ⟨areaIndex (0,5,8),true,(101129/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(174693/1000000)⟩, ⟨areaIndex (2,5,8),true,(3933/31250)⟩, ⟨areaIndex (1,5,8),true,(28159/200000)⟩,
   ⟨areaIndex (3,4,7),true,(120677/1000000)⟩, ⟨areaIndex (0,7,8),true,(33691/250000)⟩, ⟨areaIndex (0,5,7),true,(306611/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(709083/1000000)⟩, ⟨areaIndex (1,3,8),false,(744407/1000000)⟩, ⟨areaIndex (0,1,7),true,(32643/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[17, 123],⟨areaIndex (2,3,5),true,(701547/1000000)⟩⟩, .regular ⟨.polynomial 24,[12, 159, 145],⟨areaIndex (0,1,3),true,(79143/250000)⟩⟩,
   .regular ⟨.polynomial 25,[158, 4, 127],⟨areaIndex (0,4,5),true,(287129/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 156, 125],⟨areaIndex (0,5,9),true,(492611/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[120, 12, 157],⟨areaIndex (5,7,9),false,(240263/500000)⟩⟩, .regular ⟨.polynomial 27,[12, 158, 126],⟨areaIndex (0,8,9),true,(80191/250000)⟩⟩,
   .regular ⟨.polynomial 50,[150, 46, 12],⟨areaIndex (1,3,4),true,(165383/500000)⟩⟩, .regular ⟨.polynomial 51,[46, 12, 132],⟨areaIndex (1,4,5),true,(353573/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[46, 12, 133],⟨areaIndex (2,4,5),true,(5497/15625)⟩⟩, .regular ⟨.polynomial 30,[146, 27, 133],⟨areaIndex (2,4,9),true,(305413/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 28, 131],⟨areaIndex (2,8,9),true,(31411/100000)⟩⟩, .regular ⟨.polynomial 32,[138, 31, 134],⟨areaIndex (3,5,7),true,(76711/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(76711/250000)⟩, ⟨areaIndex (2,8,9),true,(31411/100000)⟩, ⟨areaIndex (2,4,9),true,(305413/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(5497/15625)⟩, ⟨areaIndex (1,4,5),true,(353573/1000000)⟩, ⟨areaIndex (1,3,4),true,(165383/500000)⟩,
   ⟨areaIndex (0,8,9),true,(80191/250000)⟩, ⟨areaIndex (5,7,9),false,(240263/500000)⟩, ⟨areaIndex (0,5,9),true,(492611/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(287129/1000000)⟩, ⟨areaIndex (0,1,3),true,(79143/250000)⟩, ⟨areaIndex (2,3,5),true,(701547/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[137, 36, 135],⟨areaIndex (4,5,7),true,(70811/250000)⟩⟩, .regular ⟨.polynomial 52,[11, 5, 176, 6, 127],⟨areaIndex (0,1,4),true,(144109/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[180, 13, 42, 165, 134],⟨areaIndex (1,2,5),true,(52103/500000)⟩⟩, .regular ⟨.polynomial 35,[181, 5, 176, 161, 134],⟨areaIndex (1,2,4),true,(2377/25000)⟩⟩,
   .regular ⟨.polynomial 36,[167, 4, 160, 15, 130],⟨areaIndex (2,3,7),true,(94711/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 140, 25, 142, 29],⟨areaIndex (0,5,8),true,(102497/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[18, 141, 33, 145, 31],⟨areaIndex (1,5,8),true,(141891/1000000)⟩⟩, .regular ⟨.polynomial 4,[18, 142, 61, 146, 32],⟨areaIndex (2,5,8),true,(3939/31250)⟩⟩,
   .regular ⟨.polynomial 39,[48, 164, 62, 18, 28, 171, 134],⟨areaIndex (0,2,7),true,(26233/250000)⟩⟩, .regular ⟨.polynomial 5,[12, 165, 8, 172, 158, 21, 136],⟨areaIndex (2,5,7),true,(31819/200000)⟩⟩,
   .regular ⟨.polynomial 41,[173, 9, 22, 159, 7, 28, 108],⟨areaIndex (1,4,7),true,(7403/62500)⟩⟩, .regular ⟨.polynomial 12,[21, 148, 23, 179, 186, 153, 141],⟨areaIndex (1,4,8),true,(30281/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(30281/250000)⟩, ⟨areaIndex (1,4,7),true,(7403/62500)⟩, ⟨areaIndex (2,5,7),true,(31819/200000)⟩,
   ⟨areaIndex (0,2,7),true,(26233/250000)⟩, ⟨areaIndex (2,5,8),true,(3939/31250)⟩, ⟨areaIndex (1,5,8),true,(141891/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(102497/1000000)⟩, ⟨areaIndex (2,3,7),true,(94711/1000000)⟩, ⟨areaIndex (1,2,4),true,(2377/25000)⟩,
   ⟨areaIndex (1,2,5),true,(52103/500000)⟩, ⟨areaIndex (0,1,4),true,(144109/1000000)⟩, ⟨areaIndex (4,5,7),true,(70811/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[61, 149, 23, 180, 52, 154, 142],⟨areaIndex (2,4,8),true,(67003/500000)⟩⟩, .regular ⟨.polynomial 43,[4, 183, 8],⟨areaIndex (0,2,3),true,(292643/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[182, 8, 151],⟨areaIndex (0,4,5),true,(288497/1000000)⟩⟩, .regular ⟨.polynomial 16,[171, 4, 33],⟨areaIndex (1,3,4),true,(2657/8000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 9, 153],⟨areaIndex (1,4,5),true,(71203/200000)⟩⟩, .regular ⟨.polynomial 46,[12, 166, 35],⟨areaIndex (2,3,4),true,(77097/250000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 10, 155],⟨areaIndex (2,4,5),true,(176527/500000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(323473/500000)⟩⟩,
   .regular ⟨.polynomial 53,[61],⟨areaIndex (2,5,9),false,(856533/1000000)⟩⟩, .support 48 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [20, 28] ⟨areaIndex (4,5,9),true,(150197/1000000)⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (0,2,5),true,(288497/1000000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (3,4,5),false,(298453/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(298453/1000000)⟩, ⟨areaIndex (0,2,5),true,(288497/1000000)⟩, ⟨areaIndex (4,5,9),true,(150197/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(856533/1000000)⟩, ⟨areaIndex (2,4,9),false,(323473/500000)⟩, ⟨areaIndex (2,4,5),true,(176527/500000)⟩,
   ⟨areaIndex (2,3,4),true,(77097/250000)⟩, ⟨areaIndex (1,4,5),true,(71203/200000)⟩, ⟨areaIndex (1,3,4),true,(2657/8000)⟩,
   ⟨areaIndex (0,4,5),true,(288497/1000000)⟩, ⟨areaIndex (0,2,3),true,(292643/1000000)⟩, ⟨areaIndex (2,4,8),true,(67003/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[6],⟨areaIndex (2,4,5),false,(172903/250000)⟩⟩, .regular ⟨.polynomial 49,[6],⟨areaIndex (2,3,4),false,(323473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[158, 21, 196, 17, 194, 13, 168],⟨areaIndex (4,7,8),true,(24339/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[156, 164, 21, 195, 37, 11, 39],⟨areaIndex (1,3,8),true,(184493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[157, 165, 22, 196, 14, 10, 39],⟨areaIndex (2,3,8),true,(343733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[158, 166, 23, 197, 20, 178, 19],⟨areaIndex (2,7,8),true,(6397/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[159, 167, 24, 198, 200, 48, 30],⟨areaIndex (3,7,8),true,(122287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[159, 165, 196, 51, 209, 28, 189],⟨areaIndex (1,2,7),true,(11773/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 1, 58, 188, 190, 183, 33],⟨areaIndex (2,7,9),true,(120623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[157, 166, 188, 59, 17, 175, 174],⟨areaIndex (3,4,7),true,(120793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 0, 183, 29, 212, 44, 32],⟨areaIndex (0,1,7),true,(132621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 1, 184, 30, 32, 47, 18],⟨areaIndex (1,5,7),true,(57999/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(57999/250000)⟩, ⟨areaIndex (0,1,7),true,(132621/1000000)⟩, ⟨areaIndex (3,4,7),true,(120793/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(120623/1000000)⟩, ⟨areaIndex (1,2,7),true,(11773/125000)⟩, ⟨areaIndex (3,7,8),true,(122287/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(6397/62500)⟩, ⟨areaIndex (2,3,8),true,(343733/1000000)⟩, ⟨areaIndex (1,3,8),true,(184493/500000)⟩,
   ⟨areaIndex (4,7,8),true,(24339/250000)⟩, ⟨areaIndex (2,3,4),false,(323473/500000)⟩, ⟨areaIndex (2,4,5),false,(172903/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 2, 185, 31, 49, 8, 24],⟨areaIndex (1,7,8),true,(138933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 3, 186, 32, 135, 181],⟨areaIndex (3,5,7),false,(31511/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 4, 187, 33, 13, 14],⟨areaIndex (4,5,7),false,(106769/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[137, 178, 31, 10, 202, 165],⟨areaIndex (1,3,8),false,(741501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[15, 177, 32, 27, 20, 19],⟨areaIndex (2,8,9),false,(703159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[21, 177, 8, 190, 18, 26, 49],⟨areaIndex (0,5,7),true,(158919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[22, 178, 9, 191, 57, 210, 48],⟨areaIndex (0,7,8),true,(27497/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 176, 10, 13, 25, 185, 184],⟨areaIndex (3,4,7),true,(121487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 179, 13, 183, 56, 8],⟨areaIndex (1,5,8),true,(17869/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 180, 14, 184, 56, 35],⟨areaIndex (2,5,8),true,(63501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 181, 19, 183, 219, 23, 37],⟨areaIndex (0,2,8),true,(180021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 182, 20, 184, 32, 5],⟨areaIndex (0,5,8),true,(26407/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(26407/250000)⟩, ⟨areaIndex (0,2,8),true,(180021/1000000)⟩, ⟨areaIndex (2,5,8),true,(63501/500000)⟩,
   ⟨areaIndex (1,5,8),true,(17869/125000)⟩, ⟨areaIndex (3,4,7),true,(121487/1000000)⟩, ⟨areaIndex (0,7,8),true,(27497/200000)⟩,
   ⟨areaIndex (0,5,7),true,(158919/500000)⟩, ⟨areaIndex (2,8,9),false,(703159/1000000)⟩, ⟨areaIndex (1,3,8),false,(741501/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(106769/200000)⟩, ⟨areaIndex (3,5,7),false,(31511/50000)⟩, ⟨areaIndex (1,7,8),true,(138933/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 183, 21, 185, 44, 45, 16],⟨areaIndex (1,2,8),true,(96167/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 184],⟨areaIndex (1,3,5),true,(738783/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 185],⟨areaIndex (2,3,5),true,(351101/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 221, 207],⟨areaIndex (0,1,3),true,(318621/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[220, 4, 189],⟨areaIndex (0,4,5),true,(72907/250000)⟩⟩, .regular ⟨.polynomial 26,[11, 218, 187],⟨areaIndex (0,5,9),true,(251919/500000)⟩⟩,
   .regular ⟨.polynomial 26,[182, 12, 219],⟨areaIndex (5,7,9),false,(469299/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 220, 188],⟨areaIndex (0,8,9),true,(64697/200000)⟩⟩,
   .regular ⟨.polynomial 50,[212, 45, 12],⟨areaIndex (1,3,4),true,(66587/200000)⟩⟩, .regular ⟨.polynomial 51,[45, 12, 194],⟨areaIndex (1,4,5),true,(89269/250000)⟩⟩,
   .regular ⟨.polynomial 29,[45, 12, 195],⟨areaIndex (2,4,5),true,(44251/125000)⟩⟩, .regular ⟨.polynomial 30,[208, 26, 195],⟨areaIndex (2,4,9),true,(306623/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(306623/1000000)⟩, ⟨areaIndex (2,4,5),true,(44251/125000)⟩, ⟨areaIndex (1,4,5),true,(89269/250000)⟩,
   ⟨areaIndex (1,3,4),true,(66587/200000)⟩, ⟨areaIndex (0,8,9),true,(64697/200000)⟩, ⟨areaIndex (5,7,9),false,(469299/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(251919/500000)⟩, ⟨areaIndex (0,4,5),true,(72907/250000)⟩, ⟨areaIndex (0,1,3),true,(318621/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(351101/500000)⟩, ⟨areaIndex (1,3,5),true,(738783/1000000)⟩, ⟨areaIndex (1,2,8),true,(96167/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[30, 27, 193],⟨areaIndex (2,8,9),true,(12639/40000)⟩⟩, .regular ⟨.polynomial 32,[200, 30, 196],⟨areaIndex (3,5,7),true,(308287/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[199, 35, 197],⟨areaIndex (4,5,7),true,(70839/250000)⟩⟩, .regular ⟨.polynomial 52,[11, 5, 238, 6, 189],⟨areaIndex (0,1,4),true,(146171/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[242, 13, 41, 227, 196],⟨areaIndex (1,2,5),true,(105263/1000000)⟩⟩, .regular ⟨.polynomial 35,[243, 5, 238, 223, 196],⟨areaIndex (1,2,4),true,(95257/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[229, 4, 222, 15, 192],⟨areaIndex (2,3,7),true,(23727/250000)⟩⟩, .regular ⟨.polynomial 38,[14, 202, 25, 204, 28],⟨areaIndex (0,5,8),true,(106173/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[18, 203, 32, 207, 30],⟨areaIndex (1,5,8),true,(28651/200000)⟩⟩, .regular ⟨.polynomial 4,[18, 204, 59, 208, 31],⟨areaIndex (2,5,8),true,(127099/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[47, 226, 60, 18, 28, 233, 196],⟨areaIndex (0,2,7),true,(108143/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 227, 8, 234, 220, 21, 198],⟨areaIndex (2,5,7),true,(159601/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(159601/1000000)⟩, ⟨areaIndex (0,2,7),true,(108143/1000000)⟩, ⟨areaIndex (2,5,8),true,(127099/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(28651/200000)⟩, ⟨areaIndex (0,5,8),true,(106173/1000000)⟩, ⟨areaIndex (2,3,7),true,(23727/250000)⟩,
   ⟨areaIndex (1,2,4),true,(95257/1000000)⟩, ⟨areaIndex (1,2,5),true,(105263/1000000)⟩, ⟨areaIndex (0,1,4),true,(146171/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(70839/250000)⟩, ⟨areaIndex (3,5,7),true,(308287/1000000)⟩, ⟨areaIndex (2,8,9),true,(12639/40000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 41,[235, 9, 22, 221, 7, 28, 170],⟨areaIndex (1,4,7),true,(23781/200000)⟩⟩, .regular ⟨.polynomial 12,[21, 210, 23, 241, 248, 215, 203],⟨areaIndex (1,4,8),true,(121557/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[60, 211, 23, 242, 51, 216, 204],⟨areaIndex (2,4,8),true,(33901/250000)⟩⟩, .regular ⟨.polynomial 43,[4, 245, 8],⟨areaIndex (0,2,3),true,(296051/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[244, 8, 213],⟨areaIndex (0,4,5),true,(292173/1000000)⟩⟩, .regular ⟨.polynomial 16,[233, 4, 33],⟨areaIndex (1,3,4),true,(20837/62500)⟩⟩,
   .regular ⟨.polynomial 17,[4, 9, 215],⟨areaIndex (1,4,5),true,(89453/250000)⟩⟩, .regular ⟨.polynomial 46,[12, 228, 35],⟨areaIndex (2,3,4),true,(61879/200000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 10, 217],⟨areaIndex (2,4,5),true,(355703/1000000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(644297/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[60],⟨areaIndex (2,5,9),false,(849803/1000000)⟩⟩, .support 48 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [20, 28] ⟨areaIndex (4,5,9),true,(153367/1000000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(153367/1000000)⟩, ⟨areaIndex (2,5,9),false,(849803/1000000)⟩, ⟨areaIndex (2,4,9),false,(644297/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(355703/1000000)⟩, ⟨areaIndex (2,3,4),true,(61879/200000)⟩, ⟨areaIndex (1,4,5),true,(89453/250000)⟩,
   ⟨areaIndex (1,3,4),true,(20837/62500)⟩, ⟨areaIndex (0,4,5),true,(292173/1000000)⟩, ⟨areaIndex (0,2,3),true,(296051/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(33901/250000)⟩, ⟨areaIndex (1,4,8),true,(121557/1000000)⟩, ⟨areaIndex (1,4,7),true,(23781/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[7],⟨areaIndex (0,2,5),true,(292173/1000000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (3,4,5),false,(148899/500000)⟩⟩,
   .regular ⟨.polynomial 49,[6],⟨areaIndex (2,4,5),false,(138121/200000)⟩⟩, .regular ⟨.polynomial 49,[6],⟨areaIndex (2,3,4),false,(644297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[220, 21, 258, 17, 256, 13, 230],⟨areaIndex (4,7,8),true,(48763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[218, 226, 21, 257, 37, 11, 39],⟨areaIndex (1,3,8),true,(185501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[219, 227, 22, 258, 14, 10, 39],⟨areaIndex (2,3,8),true,(173279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[220, 228, 23, 259, 20, 240, 19],⟨areaIndex (2,7,8),true,(102797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[221, 229, 24, 260, 262, 48, 30],⟨areaIndex (3,7,8),true,(61351/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[221, 227, 258, 51, 271, 28, 251],⟨areaIndex (1,2,7),true,(18859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 1, 57, 250, 252, 245, 33],⟨areaIndex (2,7,9),true,(24193/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 51, 244, 28, 273, 43, 31],⟨areaIndex (0,1,7),true,(133399/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(133399/1000000)⟩, ⟨areaIndex (2,7,9),true,(24193/200000)⟩, ⟨areaIndex (1,2,7),true,(18859/200000)⟩,
   ⟨areaIndex (3,7,8),true,(61351/500000)⟩, ⟨areaIndex (2,7,8),true,(102797/1000000)⟩, ⟨areaIndex (2,3,8),true,(173279/500000)⟩,
   ⟨areaIndex (1,3,8),true,(185501/500000)⟩, ⟨areaIndex (4,7,8),true,(48763/500000)⟩, ⟨areaIndex (2,3,4),false,(644297/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(138121/200000)⟩, ⟨areaIndex (3,4,5),false,(148899/500000)⟩, ⟨areaIndex (0,2,5),true,(292173/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 52, 245, 29, 31, 46, 17],⟨areaIndex (1,5,7),true,(233909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 53, 246, 30, 48, 7, 23],⟨areaIndex (1,7,8),true,(139577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 54, 247, 31, 196, 242],⟨areaIndex (3,5,7),false,(78597/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 55, 248, 32, 12, 13],⟨areaIndex (4,5,7),false,(532177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[198, 239, 30, 9, 263, 226],⟨areaIndex (1,3,8),false,(740353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[14, 238, 31, 26, 19, 18],⟨areaIndex (2,8,9),false,(87193/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[20, 238, 7, 251, 17, 25, 48],⟨areaIndex (0,5,7),true,(12909/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[21, 239, 8, 252, 56, 271, 47],⟨areaIndex (0,7,8),true,(138829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 237, 9, 12, 24, 246, 245],⟨areaIndex (3,4,7),true,(2437/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 240, 12, 244, 55, 8],⟨areaIndex (1,5,8),true,(143867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 241, 13, 245, 55, 34],⟨areaIndex (2,5,8),true,(63733/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 242, 18, 244, 280, 22, 36],⟨areaIndex (0,2,8),true,(3661/20000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(3661/20000)⟩, ⟨areaIndex (2,5,8),true,(63733/500000)⟩, ⟨areaIndex (1,5,8),true,(143867/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(2437/20000)⟩, ⟨areaIndex (0,7,8),true,(138829/1000000)⟩, ⟨areaIndex (0,5,7),true,(12909/40000)⟩,
   ⟨areaIndex (2,8,9),false,(87193/125000)⟩, ⟨areaIndex (1,3,8),false,(740353/1000000)⟩, ⟨areaIndex (4,5,7),false,(532177/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(78597/125000)⟩, ⟨areaIndex (1,7,8),true,(139577/1000000)⟩, ⟨areaIndex (1,5,7),true,(233909/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 243, 19, 245, 31, 5],⟨areaIndex (0,5,8),true,(21491/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 244, 20, 246, 43, 44, 15],⟨areaIndex (1,2,8),true,(96473/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 245],⟨areaIndex (1,3,5),true,(739427/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 246],⟨areaIndex (2,3,5),true,(702647/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 282, 268],⟨areaIndex (0,1,3),true,(319399/1000000)⟩⟩, .regular ⟨.polynomial 25,[281, 4, 250],⟨areaIndex (0,4,5),true,(58691/200000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 279, 248],⟨areaIndex (0,5,9),true,(20349/40000)⟩⟩, .regular ⟨.polynomial 26,[243, 12, 280],⟨areaIndex (5,7,9),false,(116103/250000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 281, 249],⟨areaIndex (0,8,9),true,(324829/1000000)⟩⟩, .regular ⟨.polynomial 50,[273, 44, 12],⟨areaIndex (1,3,4),true,(66751/200000)⟩⟩,
   .regular ⟨.polynomial 51,[44, 12, 255],⟨areaIndex (1,4,5),true,(44803/125000)⟩⟩, .regular ⟨.polynomial 29,[44, 12, 256],⟨areaIndex (2,4,5),true,(35607/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(35607/100000)⟩, ⟨areaIndex (1,4,5),true,(44803/125000)⟩, ⟨areaIndex (1,3,4),true,(66751/200000)⟩,
   ⟨areaIndex (0,8,9),true,(324829/1000000)⟩, ⟨areaIndex (5,7,9),false,(116103/250000)⟩, ⟨areaIndex (0,5,9),true,(20349/40000)⟩,
   ⟨areaIndex (0,4,5),true,(58691/200000)⟩, ⟨areaIndex (0,1,3),true,(319399/1000000)⟩, ⟨areaIndex (2,3,5),true,(702647/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(739427/1000000)⟩, ⟨areaIndex (1,2,8),true,(96473/1000000)⟩, ⟨areaIndex (0,5,8),true,(21491/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 30,[269, 25, 256],⟨areaIndex (2,4,9),true,(61393/200000)⟩⟩, .regular ⟨.polynomial 31,[29, 26, 254],⟨areaIndex (2,8,9),true,(158381/500000)⟩⟩,
   .regular ⟨.polynomial 32,[261, 29, 257],⟨areaIndex (3,5,7),true,(154351/500000)⟩⟩, .regular ⟨.polynomial 33,[260, 34, 258],⟨areaIndex (4,5,7),true,(141763/500000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 5, 299, 6, 250],⟨areaIndex (0,1,4),true,(36741/250000)⟩⟩, .regular ⟨.polynomial 34,[303, 13, 40, 288, 257],⟨areaIndex (1,2,5),true,(105701/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[304, 5, 299, 284, 257],⟨areaIndex (1,2,4),true,(95307/1000000)⟩⟩, .regular ⟨.polynomial 36,[290, 4, 283, 15, 253],⟨areaIndex (2,3,7),true,(94989/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 263, 25, 265, 28],⟨areaIndex (0,5,8),true,(107679/1000000)⟩⟩, .regular ⟨.polynomial 3,[18, 264, 32, 268, 30],⟨areaIndex (1,5,8),true,(71981/500000)⟩⟩,
   .regular ⟨.polynomial 4,[18, 265, 58, 269, 31],⟨areaIndex (2,5,8),true,(31883/250000)⟩⟩, .regular ⟨.polynomial 39,[46, 287, 59, 18, 28, 294, 257],⟨areaIndex (0,2,7),true,(21847/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(21847/200000)⟩, ⟨areaIndex (2,5,8),true,(31883/250000)⟩, ⟨areaIndex (1,5,8),true,(71981/500000)⟩,
   ⟨areaIndex (0,5,8),true,(107679/1000000)⟩, ⟨areaIndex (2,3,7),true,(94989/1000000)⟩, ⟨areaIndex (1,2,4),true,(95307/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(105701/1000000)⟩, ⟨areaIndex (0,1,4),true,(36741/250000)⟩, ⟨areaIndex (4,5,7),true,(141763/500000)⟩,
   ⟨areaIndex (3,5,7),true,(154351/500000)⟩, ⟨areaIndex (2,8,9),true,(158381/500000)⟩, ⟨areaIndex (2,4,9),true,(61393/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 5,[12, 288, 8, 295, 281, 21, 259],⟨areaIndex (2,5,7),true,(31987/200000)⟩⟩, .regular ⟨.polynomial 41,[296, 9, 22, 282, 7, 28, 231],⟨areaIndex (1,4,7),true,(119089/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[21, 271, 23, 302, 309, 276, 264],⟨areaIndex (1,4,8),true,(30427/250000)⟩⟩, .regular ⟨.polynomial 42,[59, 272, 23, 303, 50, 277, 265],⟨areaIndex (2,4,8),true,(341/2500)⟩⟩,
   .regular ⟨.polynomial 43,[4, 306, 8],⟨areaIndex (0,2,3),true,(37153/125000)⟩⟩, .regular ⟨.polynomial 44,[305, 8, 274],⟨areaIndex (0,4,5),true,(293679/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[294, 4, 33],⟨areaIndex (1,3,4),true,(333939/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 9, 276],⟨areaIndex (1,4,5),true,(35867/100000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 289, 35],⟨areaIndex (2,3,4),true,(309839/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 10, 278],⟨areaIndex (2,4,5),true,(89233/250000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(160767/250000)⟩⟩, .regular ⟨.polynomial 53,[59],⟨areaIndex (2,5,9),false,(846633/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(846633/1000000)⟩, ⟨areaIndex (2,4,9),false,(160767/250000)⟩, ⟨areaIndex (2,4,5),true,(89233/250000)⟩,
   ⟨areaIndex (2,3,4),true,(309839/1000000)⟩, ⟨areaIndex (1,4,5),true,(35867/100000)⟩, ⟨areaIndex (1,3,4),true,(333939/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(293679/1000000)⟩, ⟨areaIndex (0,2,3),true,(37153/125000)⟩, ⟨areaIndex (2,4,8),true,(341/2500)⟩,
   ⟨areaIndex (1,4,8),true,(30427/250000)⟩, ⟨areaIndex (1,4,7),true,(119089/1000000)⟩, ⟨areaIndex (2,5,7),true,(31987/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.support 48 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [20, 28] ⟨areaIndex (4,5,9),true,(154813/1000000)⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (0,2,5),true,(293679/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[34],⟨areaIndex (3,4,5),false,(297353/1000000)⟩⟩, .regular ⟨.polynomial 49,[6],⟨areaIndex (2,4,5),false,(690161/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6],⟨areaIndex (2,3,4),false,(160767/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[281, 21, 319, 17, 317, 13, 291],⟨areaIndex (4,7,8),true,(97611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[279, 287, 21, 318, 37, 11, 39],⟨areaIndex (1,3,8),true,(371761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[280, 288, 22, 319, 14, 10, 39],⟨areaIndex (2,3,8),true,(21723/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[281, 289, 23, 320, 20, 301, 19],⟨areaIndex (2,7,8),true,(12871/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[282, 290, 24, 321, 323, 48, 30],⟨areaIndex (3,7,8),true,(122857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[282, 288, 319, 51, 332, 28, 312],⟨areaIndex (1,2,7),true,(47171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 1, 57, 311, 313, 306, 33],⟨areaIndex (2,7,9),true,(30277/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(30277/250000)⟩, ⟨areaIndex (1,2,7),true,(47171/500000)⟩, ⟨areaIndex (3,7,8),true,(122857/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(12871/125000)⟩, ⟨areaIndex (2,3,8),true,(21723/62500)⟩, ⟨areaIndex (1,3,8),true,(371761/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(97611/1000000)⟩, ⟨areaIndex (2,3,4),false,(160767/250000)⟩, ⟨areaIndex (2,4,5),false,(690161/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(297353/1000000)⟩, ⟨areaIndex (0,2,5),true,(293679/1000000)⟩, ⟨areaIndex (4,5,9),true,(154813/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 51, 305, 28, 334, 43, 31],⟨areaIndex (0,1,7),true,(8357/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 52, 306, 29, 31, 46, 17],⟨areaIndex (1,5,7),true,(58679/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 53, 307, 30, 48, 7, 23],⟨areaIndex (1,7,8),true,(35003/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 54, 308, 31, 257, 303],⟨areaIndex (3,5,7),false,(628119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 55, 309, 32, 12, 13],⟨areaIndex (4,5,7),false,(531409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[259, 300, 30, 9, 324, 287],⟨areaIndex (1,3,8),false,(739881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[14, 299, 31, 26, 19, 18],⟨areaIndex (2,8,9),false,(694933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[20, 299, 7, 312, 17, 25, 48],⟨areaIndex (0,5,7),true,(162389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[21, 300, 8, 313, 56, 332, 47],⟨areaIndex (0,7,8),true,(139549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 298, 9, 12, 24, 307, 306],⟨areaIndex (3,4,7),true,(61009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 301, 12, 305, 55, 8],⟨areaIndex (1,5,8),true,(18029/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 302, 13, 306, 55, 34],⟨areaIndex (2,5,8),true,(63857/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(63857/500000)⟩, ⟨areaIndex (1,5,8),true,(18029/125000)⟩, ⟨areaIndex (3,4,7),true,(61009/500000)⟩,
   ⟨areaIndex (0,7,8),true,(139549/1000000)⟩, ⟨areaIndex (0,5,7),true,(162389/500000)⟩, ⟨areaIndex (2,8,9),false,(694933/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(739881/1000000)⟩, ⟨areaIndex (4,5,7),false,(531409/1000000)⟩, ⟨areaIndex (3,5,7),false,(628119/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(35003/250000)⟩, ⟨areaIndex (1,5,7),true,(58679/250000)⟩, ⟨areaIndex (0,1,7),true,(8357/62500)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 303, 18, 305, 341, 22, 36],⟨areaIndex (0,2,8),true,(36833/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 304, 19, 306, 31, 5],⟨areaIndex (0,5,8),true,(108233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 305, 20, 307, 43, 44, 15],⟨areaIndex (1,2,8),true,(96597/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 306],⟨areaIndex (1,3,5),true,(369931/500000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 307],⟨areaIndex (2,3,5),true,(351409/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 343, 329],⟨areaIndex (0,1,3),true,(9991/31250)⟩⟩,
   .regular ⟨.polynomial 25,[342, 4, 311],⟨areaIndex (0,4,5),true,(294233/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 340, 309],⟨areaIndex (0,5,9),true,(255389/500000)⟩⟩,
   .regular ⟨.polynomial 26,[304, 12, 341],⟨areaIndex (5,7,9),false,(462359/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 342, 310],⟨areaIndex (0,8,9),true,(325549/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[334, 44, 12],⟨areaIndex (1,3,4),true,(334107/1000000)⟩⟩, .regular ⟨.polynomial 51,[44, 12, 316],⟨areaIndex (1,4,5),true,(17947/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(17947/50000)⟩, ⟨areaIndex (1,3,4),true,(334107/1000000)⟩, ⟨areaIndex (0,8,9),true,(325549/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(462359/1000000)⟩, ⟨areaIndex (0,5,9),true,(255389/500000)⟩, ⟨areaIndex (0,4,5),true,(294233/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(9991/31250)⟩, ⟨areaIndex (2,3,5),true,(351409/500000)⟩, ⟨areaIndex (1,3,5),true,(369931/500000)⟩,
   ⟨areaIndex (1,2,8),true,(96597/1000000)⟩, ⟨areaIndex (0,5,8),true,(108233/1000000)⟩, ⟨areaIndex (0,2,8),true,(36833/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 29,[44, 12, 317],⟨areaIndex (2,4,5),true,(178557/500000)⟩⟩, .regular ⟨.polynomial 30,[330, 25, 317],⟨areaIndex (2,4,9),true,(76777/250000)⟩⟩,
   .regular ⟨.polynomial 31,[29, 26, 315],⟨areaIndex (2,8,9),true,(79269/250000)⟩⟩, .regular ⟨.polynomial 32,[322, 29, 318],⟨areaIndex (3,5,7),true,(308857/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[321, 34, 319],⟨areaIndex (4,5,7),true,(283611/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 5, 360, 6, 311],⟨areaIndex (0,1,4),true,(147277/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[364, 13, 40, 349, 318],⟨areaIndex (1,2,5),true,(105879/1000000)⟩⟩, .regular ⟨.polynomial 35,[365, 5, 360, 345, 318],⟨areaIndex (1,2,4),true,(2979/31250)⟩⟩,
   .regular ⟨.polynomial 36,[351, 4, 344, 15, 314],⟨areaIndex (2,3,7),true,(95019/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 324, 25, 326, 28],⟨areaIndex (0,5,8),true,(10833/100000)⟩⟩,
   .regular ⟨.polynomial 3,[18, 325, 32, 329, 30],⟨areaIndex (1,5,8),true,(144297/1000000)⟩⟩, .regular ⟨.polynomial 4,[18, 326, 58, 330, 31],⟨areaIndex (2,5,8),true,(6387/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(6387/50000)⟩, ⟨areaIndex (1,5,8),true,(144297/1000000)⟩, ⟨areaIndex (0,5,8),true,(10833/100000)⟩,
   ⟨areaIndex (2,3,7),true,(95019/1000000)⟩, ⟨areaIndex (1,2,4),true,(2979/31250)⟩, ⟨areaIndex (1,2,5),true,(105879/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(147277/1000000)⟩, ⟨areaIndex (4,5,7),true,(283611/1000000)⟩, ⟨areaIndex (3,5,7),true,(308857/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(79269/250000)⟩, ⟨areaIndex (2,4,9),true,(76777/250000)⟩, ⟨areaIndex (2,4,5),true,(178557/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 39,[46, 348, 59, 18, 28, 355, 318],⟨areaIndex (0,2,7),true,(3429/31250)⟩⟩, .regular ⟨.polynomial 5,[12, 349, 8, 356, 342, 21, 320],⟨areaIndex (2,5,7),true,(40029/250000)⟩⟩,
   .regular ⟨.polynomial 41,[357, 9, 22, 343, 7, 28, 292],⟨areaIndex (1,4,7),true,(59593/500000)⟩⟩, .regular ⟨.polynomial 12,[21, 332, 23, 363, 370, 337, 325],⟨areaIndex (1,4,8),true,(121787/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[59, 333, 23, 364, 50, 338, 326],⟨areaIndex (2,4,8),true,(136701/1000000)⟩⟩, .regular ⟨.polynomial 43,[4, 367, 8],⟨areaIndex (0,2,3),true,(297747/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[366, 8, 335],⟨areaIndex (0,4,5),true,(29433/100000)⟩⟩, .regular ⟨.polynomial 16,[355, 4, 33],⟨areaIndex (1,3,4),true,(83551/250000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 9, 337],⟨areaIndex (1,4,5),true,(89771/250000)⟩⟩, .regular ⟨.polynomial 46,[12, 350, 35],⟨areaIndex (2,3,4),true,(310037/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 10, 339],⟨areaIndex (2,4,5),true,(357441/1000000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(642559/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(642559/1000000)⟩, ⟨areaIndex (2,4,5),true,(357441/1000000)⟩, ⟨areaIndex (2,3,4),true,(310037/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(89771/250000)⟩, ⟨areaIndex (1,3,4),true,(83551/250000)⟩, ⟨areaIndex (0,4,5),true,(29433/100000)⟩,
   ⟨areaIndex (0,2,3),true,(297747/1000000)⟩, ⟨areaIndex (2,4,8),true,(136701/1000000)⟩, ⟨areaIndex (1,4,8),true,(121787/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(59593/500000)⟩, ⟨areaIndex (2,5,7),true,(40029/250000)⟩, ⟨areaIndex (0,2,7),true,(3429/31250)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 53,[59],⟨areaIndex (2,5,9),false,(845187/1000000)⟩⟩, .support 48 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [20, 28] ⟨areaIndex (4,5,9),true,(155429/1000000)⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (0,2,5),true,(29433/100000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (3,4,5),false,(148591/500000)⟩⟩,
   .regular ⟨.polynomial 49,[6],⟨areaIndex (2,4,5),false,(689963/1000000)⟩⟩, .regular ⟨.polynomial 49,[6],⟨areaIndex (2,3,4),false,(642559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[342, 21, 380, 17, 378, 13, 352],⟨areaIndex (4,7,8),true,(97643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[340, 348, 21, 379, 37, 11, 39],⟨areaIndex (1,3,8),true,(186047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[341, 349, 22, 380, 14, 10, 39],⟨areaIndex (2,3,8),true,(174007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[342, 350, 23, 381, 20, 362, 19],⟨areaIndex (2,7,8),true,(103049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[343, 351, 24, 382, 384, 48, 30],⟨areaIndex (3,7,8),true,(122923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[343, 349, 380, 51, 393, 28, 373],⟨areaIndex (1,2,7),true,(2359/25000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(2359/25000)⟩, ⟨areaIndex (3,7,8),true,(122923/1000000)⟩, ⟨areaIndex (2,7,8),true,(103049/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(174007/500000)⟩, ⟨areaIndex (1,3,8),true,(186047/500000)⟩, ⟨areaIndex (4,7,8),true,(97643/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(642559/1000000)⟩, ⟨areaIndex (2,4,5),false,(689963/1000000)⟩, ⟨areaIndex (3,4,5),false,(148591/500000)⟩,
   ⟨areaIndex (0,2,5),true,(29433/100000)⟩, ⟨areaIndex (4,5,9),true,(155429/1000000)⟩, ⟨areaIndex (2,5,9),false,(845187/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 1, 57, 372, 374, 367, 33],⟨areaIndex (2,7,9),true,(24233/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 51, 366, 28, 395, 43, 31],⟨areaIndex (0,1,7),true,(133839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 52, 367, 29, 31, 46, 17],⟨areaIndex (1,5,7),true,(5877/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 53, 368, 30, 48, 7, 23],⟨areaIndex (1,7,8),true,(28039/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 54, 369, 31, 318, 364],⟨areaIndex (3,5,7),false,(627851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 55, 370, 32, 12, 13],⟨areaIndex (4,5,7),false,(265543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[320, 361, 30, 9, 385, 348],⟨areaIndex (1,3,8),false,(369827/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[14, 360, 31, 26, 19, 18],⟨areaIndex (2,8,9),false,(111/160)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[20, 360, 7, 373, 17, 25, 48],⟨areaIndex (0,5,7),true,(325657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[21, 361, 8, 374, 56, 393, 47],⟨areaIndex (0,7,8),true,(34963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 359, 9, 12, 24, 368, 367],⟨areaIndex (3,4,7),true,(61047/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 362, 12, 366, 55, 8],⟨areaIndex (1,5,8),true,(36103/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(36103/250000)⟩, ⟨areaIndex (3,4,7),true,(61047/500000)⟩, ⟨areaIndex (0,7,8),true,(34963/250000)⟩,
   ⟨areaIndex (0,5,7),true,(325657/1000000)⟩, ⟨areaIndex (2,8,9),false,(111/160)⟩, ⟨areaIndex (1,3,8),false,(369827/500000)⟩,
   ⟨areaIndex (4,5,7),false,(265543/500000)⟩, ⟨areaIndex (3,5,7),false,(627851/1000000)⟩, ⟨areaIndex (1,7,8),true,(28039/200000)⟩,
   ⟨areaIndex (1,5,7),true,(5877/25000)⟩, ⟨areaIndex (0,1,7),true,(133839/1000000)⟩, ⟨areaIndex (2,7,9),true,(24233/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 363, 13, 367, 55, 34],⟨areaIndex (2,5,8),true,(127821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 364, 18, 366, 402, 22, 36],⟨areaIndex (0,2,8),true,(184657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 365, 19, 367, 31, 5],⟨areaIndex (0,5,8),true,(108567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 366, 20, 368, 43, 44, 15],⟨areaIndex (1,2,8),true,(96647/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 367],⟨areaIndex (1,3,5),true,(148009/200000)⟩⟩, .regular ⟨.polynomial 23,[19, 368],⟨areaIndex (2,3,5),true,(702899/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 404, 390],⟨areaIndex (0,1,3),true,(319839/1000000)⟩⟩, .regular ⟨.polynomial 25,[403, 4, 372],⟨areaIndex (0,4,5),true,(294567/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 401, 370],⟨areaIndex (0,5,9),true,(511657/1000000)⟩⟩, .regular ⟨.polynomial 26,[365, 12, 402],⟨areaIndex (5,7,9),false,(11537/25000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 403, 371],⟨areaIndex (0,8,9),true,(81463/250000)⟩⟩, .regular ⟨.polynomial 50,[395, 44, 12],⟨areaIndex (1,3,4),true,(8357/25000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(8357/25000)⟩, ⟨areaIndex (0,8,9),true,(81463/250000)⟩, ⟨areaIndex (5,7,9),false,(11537/25000)⟩,
   ⟨areaIndex (0,5,9),true,(511657/1000000)⟩, ⟨areaIndex (0,4,5),true,(294567/1000000)⟩, ⟨areaIndex (0,1,3),true,(319839/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(702899/1000000)⟩, ⟨areaIndex (1,3,5),true,(148009/200000)⟩, ⟨areaIndex (1,2,8),true,(96647/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(108567/1000000)⟩, ⟨areaIndex (0,2,8),true,(184657/1000000)⟩, ⟨areaIndex (2,5,8),true,(127821/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 51,[44, 12, 377],⟨areaIndex (1,4,5),true,(359199/1000000)⟩⟩, .regular ⟨.polynomial 29,[44, 12, 378],⟨areaIndex (2,4,5),true,(178761/500000)⟩⟩,
   .regular ⟨.polynomial 30,[391, 25, 378],⟨areaIndex (2,4,9),true,(61433/200000)⟩⟩, .regular ⟨.polynomial 31,[29, 26, 376],⟨areaIndex (2,8,9),true,(158607/500000)⟩⟩,
   .regular ⟨.polynomial 32,[383, 29, 379],⟨areaIndex (3,5,7),true,(308923/1000000)⟩⟩, .regular ⟨.polynomial 33,[382, 34, 380],⟨areaIndex (4,5,7),true,(283643/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 5, 421, 6, 372],⟨areaIndex (0,1,4),true,(147423/1000000)⟩⟩, .regular ⟨.polynomial 34,[425, 13, 40, 410, 379],⟨areaIndex (1,2,5),true,(105957/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[426, 5, 421, 406, 379],⟨areaIndex (1,2,4),true,(95337/1000000)⟩⟩, .regular ⟨.polynomial 36,[412, 4, 405, 15, 375],⟨areaIndex (2,3,7),true,(95033/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 385, 25, 387, 28],⟨areaIndex (0,5,8),true,(108609/1000000)⟩⟩, .regular ⟨.polynomial 3,[18, 386, 32, 390, 30],⟨areaIndex (1,5,8),true,(144439/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(144439/1000000)⟩, ⟨areaIndex (0,5,8),true,(108609/1000000)⟩, ⟨areaIndex (2,3,7),true,(95033/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(95337/1000000)⟩, ⟨areaIndex (1,2,5),true,(105957/1000000)⟩, ⟨areaIndex (0,1,4),true,(147423/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(283643/1000000)⟩, ⟨areaIndex (3,5,7),true,(308923/1000000)⟩, ⟨areaIndex (2,8,9),true,(158607/500000)⟩,
   ⟨areaIndex (2,4,9),true,(61433/200000)⟩, ⟨areaIndex (2,4,5),true,(178761/500000)⟩, ⟨areaIndex (1,4,5),true,(359199/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 4,[18, 387, 58, 391, 31],⟨areaIndex (2,5,8),true,(127833/1000000)⟩⟩, .regular ⟨.polynomial 39,[46, 409, 59, 18, 28, 416, 379],⟨areaIndex (0,2,7),true,(2199/20000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 410, 8, 417, 403, 21, 381],⟨areaIndex (2,5,7),true,(40047/250000)⟩⟩, .regular ⟨.polynomial 41,[418, 9, 22, 404, 7, 28, 353],⟨areaIndex (1,4,7),true,(119227/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[21, 393, 23, 424, 431, 398, 386],⟨areaIndex (1,4,8),true,(121819/1000000)⟩⟩, .regular ⟨.polynomial 42,[59, 394, 23, 425, 50, 399, 387],⟨areaIndex (2,4,8),true,(68417/500000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 428, 8],⟨areaIndex (0,2,3),true,(297983/1000000)⟩⟩, .regular ⟨.polynomial 44,[427, 8, 396],⟨areaIndex (0,4,5),true,(294609/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[416, 4, 33],⟨areaIndex (1,3,4),true,(334321/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 9, 398],⟨areaIndex (1,4,5),true,(179629/500000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 411, 35],⟨areaIndex (2,3,4),true,(310127/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 10, 400],⟨areaIndex (2,4,5),true,(357667/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(357667/1000000)⟩, ⟨areaIndex (2,3,4),true,(310127/1000000)⟩, ⟨areaIndex (1,4,5),true,(179629/500000)⟩,
   ⟨areaIndex (1,3,4),true,(334321/1000000)⟩, ⟨areaIndex (0,4,5),true,(294609/1000000)⟩, ⟨areaIndex (0,2,3),true,(297983/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(68417/500000)⟩, ⟨areaIndex (1,4,8),true,(121819/1000000)⟩, ⟨areaIndex (1,4,7),true,(119227/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(40047/250000)⟩, ⟨areaIndex (0,2,7),true,(2199/20000)⟩, ⟨areaIndex (2,5,8),true,(127833/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(642333/1000000)⟩⟩, .regular ⟨.polynomial 53,[59],⟨areaIndex (2,5,9),false,(844571/1000000)⟩⟩,
   .support 48 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [20, 28] ⟨areaIndex (4,5,9),true,(15569/100000)⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (0,2,5),true,(294609/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[34],⟨areaIndex (3,4,5),false,(297101/1000000)⟩⟩, .regular ⟨.polynomial 49,[6],⟨areaIndex (2,4,5),false,(689873/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6],⟨areaIndex (2,3,4),false,(642333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[403, 21, 441, 17, 439, 13, 413],⟨areaIndex (4,7,8),true,(97657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[401, 409, 21, 440, 37, 11, 39],⟨areaIndex (1,3,8),true,(372231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[402, 410, 22, 441, 14, 10, 39],⟨areaIndex (2,3,8),true,(69643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[403, 411, 23, 442, 20, 423, 19],⟨areaIndex (2,7,8),true,(25771/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[404, 412, 24, 443, 445, 48, 30],⟨areaIndex (3,7,8),true,(15369/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(15369/125000)⟩, ⟨areaIndex (2,7,8),true,(25771/250000)⟩, ⟨areaIndex (2,3,8),true,(69643/200000)⟩,
   ⟨areaIndex (1,3,8),true,(372231/1000000)⟩, ⟨areaIndex (4,7,8),true,(97657/1000000)⟩, ⟨areaIndex (2,3,4),false,(642333/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(689873/1000000)⟩, ⟨areaIndex (3,4,5),false,(297101/1000000)⟩, ⟨areaIndex (0,2,5),true,(294609/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(15569/100000)⟩, ⟨areaIndex (2,5,9),false,(844571/1000000)⟩, ⟨areaIndex (2,4,9),false,(642333/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[404, 410, 441, 51, 454, 28, 434],⟨areaIndex (1,2,7),true,(94369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 1, 57, 433, 435, 428, 33],⟨areaIndex (2,7,9),true,(121191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 51, 427, 28, 456, 43, 31],⟨areaIndex (0,1,7),true,(66947/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 52, 428, 29, 31, 46, 17],⟨areaIndex (1,5,7),true,(235239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 53, 429, 30, 48, 7, 23],⟨areaIndex (1,7,8),true,(140271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 54, 430, 31, 379, 425],⟨areaIndex (3,5,7),false,(627731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 55, 431, 32, 12, 13],⟨areaIndex (4,5,7),false,(26547/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[381, 422, 30, 9, 446, 409],⟨areaIndex (1,3,8),false,(23111/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[14, 421, 31, 26, 19, 18],⟨areaIndex (2,8,9),false,(346621/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[20, 421, 7, 434, 17, 25, 48],⟨areaIndex (0,5,7),true,(163017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[21, 422, 8, 435, 56, 454, 47],⟨areaIndex (0,7,8),true,(139983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 420, 9, 12, 24, 429, 428],⟨areaIndex (3,4,7),true,(7633/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(7633/62500)⟩, ⟨areaIndex (0,7,8),true,(139983/1000000)⟩, ⟨areaIndex (0,5,7),true,(163017/500000)⟩,
   ⟨areaIndex (2,8,9),false,(346621/500000)⟩, ⟨areaIndex (1,3,8),false,(23111/31250)⟩, ⟨areaIndex (4,5,7),false,(26547/50000)⟩,
   ⟨areaIndex (3,5,7),false,(627731/1000000)⟩, ⟨areaIndex (1,7,8),true,(140271/1000000)⟩, ⟨areaIndex (1,5,7),true,(235239/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(66947/500000)⟩, ⟨areaIndex (2,7,9),true,(121191/1000000)⟩, ⟨areaIndex (1,2,7),true,(94369/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 423, 12, 427, 55, 8],⟨areaIndex (1,5,8),true,(14449/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 424, 13, 428, 55, 34],⟨areaIndex (2,5,8),true,(31967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 425, 18, 427, 463, 22, 36],⟨areaIndex (0,2,8),true,(46219/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 426, 19, 428, 31, 5],⟨areaIndex (0,5,8),true,(13589/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 427, 20, 429, 43, 44, 15],⟨areaIndex (1,2,8),true,(96669/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 428],⟨areaIndex (1,3,5),true,(740121/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 429],⟨areaIndex (2,3,5),true,(351467/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 465, 451],⟨areaIndex (0,1,3),true,(159947/500000)⟩⟩,
   .regular ⟨.polynomial 25,[464, 4, 433],⟨areaIndex (0,4,5),true,(36839/125000)⟩⟩, .regular ⟨.polynomial 26,[11, 462, 431],⟨areaIndex (0,5,9),true,(256017/500000)⟩⟩,
   .regular ⟨.polynomial 26,[426, 12, 463],⟨areaIndex (5,7,9),false,(461103/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 464, 432],⟨areaIndex (0,8,9),true,(325983/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(325983/1000000)⟩, ⟨areaIndex (5,7,9),false,(461103/1000000)⟩, ⟨areaIndex (0,5,9),true,(256017/500000)⟩,
   ⟨areaIndex (0,4,5),true,(36839/125000)⟩, ⟨areaIndex (0,1,3),true,(159947/500000)⟩, ⟨areaIndex (2,3,5),true,(351467/500000)⟩,
   ⟨areaIndex (1,3,5),true,(740121/1000000)⟩, ⟨areaIndex (1,2,8),true,(96669/1000000)⟩, ⟨areaIndex (0,5,8),true,(13589/125000)⟩,
   ⟨areaIndex (0,2,8),true,(46219/250000)⟩, ⟨areaIndex (2,5,8),true,(31967/250000)⟩, ⟨areaIndex (1,5,8),true,(14449/100000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 50,[456, 44, 12],⟨areaIndex (1,3,4),true,(66871/200000)⟩⟩, .regular ⟨.polynomial 51,[44, 12, 438],⟨areaIndex (1,4,5),true,(359309/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[44, 12, 439],⟨areaIndex (2,4,5),true,(178851/500000)⟩⟩, .regular ⟨.polynomial 30,[452, 25, 439],⟨areaIndex (2,4,9),true,(307191/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[29, 26, 437],⟨areaIndex (2,8,9),true,(12691/40000)⟩⟩, .regular ⟨.polynomial 32,[444, 29, 440],⟨areaIndex (3,5,7),true,(38619/125000)⟩⟩,
   .regular ⟨.polynomial 33,[443, 34, 441],⟨areaIndex (4,5,7),true,(283657/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 5, 482, 6, 433],⟨areaIndex (0,1,4),true,(29497/200000)⟩⟩,
   .regular ⟨.polynomial 34,[486, 13, 40, 471, 440],⟨areaIndex (1,2,5),true,(10599/100000)⟩⟩, .regular ⟨.polynomial 35,[487, 5, 482, 467, 440],⟨areaIndex (1,2,4),true,(95341/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[473, 4, 466, 15, 436],⟨areaIndex (2,3,7),true,(95039/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 446, 25, 448, 28],⟨areaIndex (0,5,8),true,(10873/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(10873/100000)⟩, ⟨areaIndex (2,3,7),true,(95039/1000000)⟩, ⟨areaIndex (1,2,4),true,(95341/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(10599/100000)⟩, ⟨areaIndex (0,1,4),true,(29497/200000)⟩, ⟨areaIndex (4,5,7),true,(283657/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(38619/125000)⟩, ⟨areaIndex (2,8,9),true,(12691/40000)⟩, ⟨areaIndex (2,4,9),true,(307191/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(178851/500000)⟩, ⟨areaIndex (1,4,5),true,(359309/1000000)⟩, ⟨areaIndex (1,3,4),true,(66871/200000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 3,[18, 447, 32, 451, 30],⟨areaIndex (1,5,8),true,(72251/500000)⟩⟩, .regular ⟨.polynomial 4,[18, 448, 58, 452, 31],⟨areaIndex (2,5,8),true,(127873/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[46, 470, 59, 18, 28, 477, 440],⟨areaIndex (0,2,7),true,(27511/250000)⟩⟩, .regular ⟨.polynomial 5,[12, 471, 8, 478, 464, 21, 442],⟨areaIndex (2,5,7),true,(8011/50000)⟩⟩,
   .regular ⟨.polynomial 41,[479, 9, 22, 465, 7, 28, 414],⟨areaIndex (1,4,7),true,(23849/200000)⟩⟩, .regular ⟨.polynomial 12,[21, 454, 23, 485, 492, 459, 447],⟨areaIndex (1,4,8),true,(121833/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[59, 455, 23, 486, 50, 460, 448],⟨areaIndex (2,4,8),true,(34223/250000)⟩⟩, .regular ⟨.polynomial 43,[4, 489, 8],⟨areaIndex (0,2,3),true,(298083/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[488, 8, 457],⟨areaIndex (0,4,5),true,(29473/100000)⟩⟩, .regular ⟨.polynomial 16,[477, 4, 33],⟨areaIndex (1,3,4),true,(334373/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 9, 459],⟨areaIndex (1,4,5),true,(71867/200000)⟩⟩, .regular ⟨.polynomial 46,[12, 472, 35],⟨areaIndex (2,3,4),true,(310167/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(310167/1000000)⟩, ⟨areaIndex (1,4,5),true,(71867/200000)⟩, ⟨areaIndex (1,3,4),true,(334373/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(29473/100000)⟩, ⟨areaIndex (0,2,3),true,(298083/1000000)⟩, ⟨areaIndex (2,4,8),true,(34223/250000)⟩,
   ⟨areaIndex (1,4,8),true,(121833/1000000)⟩, ⟨areaIndex (1,4,7),true,(23849/200000)⟩, ⟨areaIndex (2,5,7),true,(8011/50000)⟩,
   ⟨areaIndex (0,2,7),true,(27511/250000)⟩, ⟨areaIndex (2,5,8),true,(127873/1000000)⟩, ⟨areaIndex (1,5,8),true,(72251/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 47,[5, 10, 461],⟨areaIndex (2,4,5),true,(71553/200000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(128447/200000)⟩⟩,
   .regular ⟨.polynomial 53,[59],⟨areaIndex (2,5,9),false,(84431/100000)⟩⟩, .support 48 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [20, 28] ⟨areaIndex (4,5,9),true,(77901/500000)⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (0,2,5),true,(29473/100000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (3,4,5),false,(148533/500000)⟩⟩,
   .regular ⟨.polynomial 49,[6],⟨areaIndex (2,4,5),false,(689833/1000000)⟩⟩, .regular ⟨.polynomial 49,[6],⟨areaIndex (2,3,4),false,(128447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[464, 21, 502, 17, 500, 13, 474],⟨areaIndex (4,7,8),true,(97663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[462, 470, 21, 501, 37, 11, 39],⟨areaIndex (1,3,8),true,(372291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[463, 471, 22, 502, 14, 10, 39],⟨areaIndex (2,3,8),true,(348301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[464, 472, 23, 503, 20, 484, 19],⟨areaIndex (2,7,8),true,(103099/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(103099/1000000)⟩, ⟨areaIndex (2,3,8),true,(348301/1000000)⟩, ⟨areaIndex (1,3,8),true,(372291/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(97663/1000000)⟩, ⟨areaIndex (2,3,4),false,(128447/200000)⟩, ⟨areaIndex (2,4,5),false,(689833/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(148533/500000)⟩, ⟨areaIndex (0,2,5),true,(29473/100000)⟩, ⟨areaIndex (4,5,9),true,(77901/500000)⟩,
   ⟨areaIndex (2,5,9),false,(84431/100000)⟩, ⟨areaIndex (2,4,9),false,(128447/200000)⟩, ⟨areaIndex (2,4,5),true,(71553/200000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[465, 473, 24, 504, 506, 48, 30],⟨areaIndex (3,7,8),true,(24593/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[465, 471, 502, 51, 515, 28, 495],⟨areaIndex (1,2,7),true,(23593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 1, 57, 494, 496, 489, 33],⟨areaIndex (2,7,9),true,(60601/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 51, 488, 28, 517, 43, 31],⟨areaIndex (0,1,7),true,(66959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 52, 489, 29, 31, 46, 17],⟨areaIndex (1,5,7),true,(117653/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 53, 490, 30, 48, 7, 23],⟨areaIndex (1,7,8),true,(8769/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 54, 491, 31, 440, 486],⟨areaIndex (3,5,7),false,(627679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 55, 492, 32, 12, 13],⟨areaIndex (4,5,7),false,(132719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[442, 483, 30, 9, 507, 470],⟨areaIndex (1,3,8),false,(184877/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[14, 482, 31, 26, 19, 18],⟨areaIndex (2,8,9),false,(346513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[20, 482, 7, 495, 17, 25, 48],⟨areaIndex (0,5,7),true,(326197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[21, 483, 8, 496, 56, 515, 47],⟨areaIndex (0,7,8),true,(140041/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(140041/1000000)⟩, ⟨areaIndex (0,5,7),true,(326197/1000000)⟩, ⟨areaIndex (2,8,9),false,(346513/500000)⟩,
   ⟨areaIndex (1,3,8),false,(184877/250000)⟩, ⟨areaIndex (4,5,7),false,(132719/250000)⟩, ⟨areaIndex (3,5,7),false,(627679/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(8769/62500)⟩, ⟨areaIndex (1,5,7),true,(117653/500000)⟩, ⟨areaIndex (0,1,7),true,(66959/500000)⟩,
   ⟨areaIndex (2,7,9),true,(60601/500000)⟩, ⟨areaIndex (1,2,7),true,(23593/250000)⟩, ⟨areaIndex (3,7,8),true,(24593/200000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 481, 9, 12, 24, 490, 489],⟨areaIndex (3,4,7),true,(61071/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 484, 12, 488, 55, 8],⟨areaIndex (1,5,8),true,(36131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 485, 13, 489, 55, 34],⟨areaIndex (2,5,8),true,(127889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 486, 18, 488, 524, 22, 36],⟨areaIndex (0,2,8),true,(18497/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 487, 19, 489, 31, 5],⟨areaIndex (0,5,8),true,(4351/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 488, 20, 490, 43, 44, 15],⟨areaIndex (1,2,8),true,(96679/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 489],⟨areaIndex (1,3,5),true,(370077/500000)⟩⟩, .regular ⟨.polynomial 23,[19, 490],⟨areaIndex (2,3,5),true,(702949/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 526, 512],⟨areaIndex (0,1,3),true,(159959/500000)⟩⟩, .regular ⟨.polynomial 25,[525, 4, 494],⟨areaIndex (0,4,5),true,(11791/40000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 523, 492],⟨areaIndex (0,5,9),true,(512197/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 524, 492],⟨areaIndex (0,8,9),true,(326041/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(326041/1000000)⟩, ⟨areaIndex (0,5,9),true,(512197/1000000)⟩, ⟨areaIndex (0,4,5),true,(11791/40000)⟩,
   ⟨areaIndex (0,1,3),true,(159959/500000)⟩, ⟨areaIndex (2,3,5),true,(702949/1000000)⟩, ⟨areaIndex (1,3,5),true,(370077/500000)⟩,
   ⟨areaIndex (1,2,8),true,(96679/1000000)⟩, ⟨areaIndex (0,5,8),true,(4351/40000)⟩, ⟨areaIndex (0,2,8),true,(18497/100000)⟩,
   ⟨areaIndex (2,5,8),true,(127889/1000000)⟩, ⟨areaIndex (1,5,8),true,(36131/250000)⟩, ⟨areaIndex (3,4,7),true,(61071/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 50,[516, 43, 11],⟨areaIndex (1,3,4),true,(334387/1000000)⟩⟩, .regular ⟨.polynomial 51,[43, 11, 498],⟨areaIndex (1,4,5),true,(359357/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[43, 11, 499],⟨areaIndex (2,4,5),true,(357781/1000000)⟩⟩, .regular ⟨.polynomial 31,[27, 24, 496],⟨areaIndex (2,8,9),true,(317301/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[503, 27, 499],⟨areaIndex (3,5,7),true,(61793/200000)⟩⟩, .regular ⟨.polynomial 33,[502, 32, 500],⟨areaIndex (4,5,7),true,(283663/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 4, 541, 5, 492],⟨areaIndex (0,1,4),true,(18439/125000)⟩⟩, .regular ⟨.polynomial 34,[545, 11, 38, 530, 499],⟨areaIndex (1,2,5),true,(26501/250000)⟩⟩,
   .regular ⟨.polynomial 36,[531, 3, 524, 12, 494],⟨areaIndex (2,3,7),true,(47521/500000)⟩⟩, .regular ⟨.polynomial 38,[11, 504, 22, 506, 25],⟨areaIndex (0,5,8),true,(108783/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 505, 54, 509, 27],⟨areaIndex (2,5,8),true,(127891/1000000)⟩⟩, .regular ⟨.polynomial 39,[42, 527, 55, 14, 24, 534, 497],⟨areaIndex (0,2,7),true,(22017/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(22017/200000)⟩, ⟨areaIndex (2,5,8),true,(127891/1000000)⟩, ⟨areaIndex (0,5,8),true,(108783/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(47521/500000)⟩, ⟨areaIndex (1,2,5),true,(26501/250000)⟩, ⟨areaIndex (0,1,4),true,(18439/125000)⟩,
   ⟨areaIndex (4,5,7),true,(283663/1000000)⟩, ⟨areaIndex (3,5,7),true,(61793/200000)⟩, ⟨areaIndex (2,8,9),true,(317301/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(357781/1000000)⟩, ⟨areaIndex (1,4,5),true,(359357/1000000)⟩, ⟨areaIndex (1,3,4),true,(334387/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 5,[9, 528, 6, 535, 521, 17, 499],⟨areaIndex (2,5,7),true,(160233/1000000)⟩⟩, .regular ⟨.polynomial 41,[536, 7, 18, 522, 5, 24, 471],⟨areaIndex (1,4,7),true,(119253/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 511, 19, 542, 549, 516, 504],⟨areaIndex (1,4,8),true,(121839/1000000)⟩⟩, .regular ⟨.polynomial 42,[55, 512, 19, 543, 46, 517, 505],⟨areaIndex (2,4,8),true,(136917/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 546, 7],⟨areaIndex (0,2,3),true,(298127/1000000)⟩⟩, .regular ⟨.polynomial 44,[545, 7, 514],⟨areaIndex (0,4,5),true,(294783/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[534, 4, 29],⟨areaIndex (1,3,4),true,(66879/200000)⟩⟩, .regular ⟨.polynomial 46,[10, 528, 30],⟨areaIndex (2,3,4),true,(38773/125000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 9, 517],⟨areaIndex (2,4,5),true,(22363/62500)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(40137/62500)⟩⟩,
   .regular ⟨.polynomial 53,[54],⟨areaIndex (2,5,9),false,(422099/500000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,2,5),true,(294783/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(294783/1000000)⟩, ⟨areaIndex (2,5,9),false,(422099/500000)⟩, ⟨areaIndex (2,4,9),false,(40137/62500)⟩,
   ⟨areaIndex (2,4,5),true,(22363/62500)⟩, ⟨areaIndex (2,3,4),true,(38773/125000)⟩, ⟨areaIndex (1,3,4),true,(66879/200000)⟩,
   ⟨areaIndex (0,4,5),true,(294783/1000000)⟩, ⟨areaIndex (0,2,3),true,(298127/1000000)⟩, ⟨areaIndex (2,4,8),true,(136917/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(121839/1000000)⟩, ⟨areaIndex (1,4,7),true,(119253/1000000)⟩, ⟨areaIndex (2,5,7),true,(160233/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 21,[28],⟨areaIndex (3,4,5),false,(297051/1000000)⟩⟩, .regular ⟨.polynomial 49,[5],⟨areaIndex (2,4,5),false,(86227/125000)⟩⟩,
   .regular ⟨.polynomial 49,[5],⟨areaIndex (2,3,4),false,(40137/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[519, 18, 557, 15, 555, 11, 529],⟨areaIndex (4,7,8),true,(48833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[517, 525, 18, 556, 31, 9, 33],⟨areaIndex (1,3,8),true,(93079/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[518, 526, 19, 557, 12, 9, 33],⟨areaIndex (2,3,8),true,(348339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[519, 527, 20, 558, 18, 539, 17],⟨areaIndex (2,7,8),true,(51553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[520, 528, 21, 559, 561, 42, 26],⟨areaIndex (3,7,8),true,(122971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[520, 526, 557, 45, 570, 24, 550],⟨areaIndex (1,2,7),true,(47187/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[48, 1, 51, 549, 551, 544, 29],⟨areaIndex (2,7,9),true,(121207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 45, 543, 25, 572, 37, 27],⟨areaIndex (0,1,7),true,(133929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 46, 544, 26, 41, 6, 20],⟨areaIndex (1,7,8),true,(140319/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(140319/1000000)⟩, ⟨areaIndex (0,1,7),true,(133929/1000000)⟩, ⟨areaIndex (2,7,9),true,(121207/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(47187/500000)⟩, ⟨areaIndex (3,7,8),true,(122971/1000000)⟩, ⟨areaIndex (2,7,8),true,(51553/500000)⟩,
   ⟨areaIndex (2,3,8),true,(348339/1000000)⟩, ⟨areaIndex (1,3,8),true,(93079/250000)⟩, ⟨areaIndex (4,7,8),true,(48833/500000)⟩,
   ⟨areaIndex (2,3,4),false,(40137/62500)⟩, ⟨areaIndex (2,4,5),false,(86227/125000)⟩, ⟨areaIndex (3,4,5),false,(297051/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 47, 545, 27, 494, 540],⟨areaIndex (3,5,7),false,(78457/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 48, 546, 28, 11, 12],⟨areaIndex (4,5,7),false,(530847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[496, 537, 27, 8, 561, 524],⟨areaIndex (1,3,8),false,(739489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[13, 536, 28, 23, 17, 16],⟨areaIndex (2,8,9),false,(692933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[18, 536, 6, 549, 16, 22, 41],⟨areaIndex (0,5,7),true,(81567/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[19, 537, 7, 550, 49, 569, 41],⟨areaIndex (0,7,8),true,(70033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 535, 8, 11, 22, 544, 543],⟨areaIndex (3,4,7),true,(30537/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 538, 15, 540, 25, 2],⟨areaIndex (0,5,8),true,(54401/500000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 539],⟨areaIndex (2,3,5),true,(175739/250000)⟩⟩, .regular ⟨.polynomial 24,[10, 575, 561],⟨areaIndex (0,1,3),true,(319929/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[574, 2, 543],⟨areaIndex (0,4,5),true,(147401/500000)⟩⟩, .regular ⟨.polynomial 26,[6, 572, 541],⟨areaIndex (0,5,9),true,(128067/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(128067/250000)⟩, ⟨areaIndex (0,4,5),true,(147401/500000)⟩, ⟨areaIndex (0,1,3),true,(319929/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(175739/250000)⟩, ⟨areaIndex (0,5,8),true,(54401/500000)⟩, ⟨areaIndex (3,4,7),true,(30537/250000)⟩,
   ⟨areaIndex (0,7,8),true,(70033/500000)⟩, ⟨areaIndex (0,5,7),true,(81567/250000)⟩, ⟨areaIndex (2,8,9),false,(692933/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(739489/1000000)⟩, ⟨areaIndex (4,5,7),false,(530847/1000000)⟩, ⟨areaIndex (3,5,7),false,(78457/125000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 27,[6, 573, 541],⟨areaIndex (0,8,9),true,(163033/500000)⟩⟩, .regular ⟨.polynomial 31,[18, 15, 542],⟨areaIndex (2,8,9),true,(317313/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[549, 18, 545],⟨areaIndex (3,5,7),true,(308971/1000000)⟩⟩, .regular ⟨.polynomial 36,[574, 0, 567, 6, 537],⟨areaIndex (2,3,7),true,(95043/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 547, 11, 549, 14],⟨areaIndex (0,5,8),true,(54403/500000)⟩⟩, .regular ⟨.polynomial 4,[8, 548, 40, 552, 16],⟨areaIndex (2,5,8),true,(127899/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[30, 570, 41, 8, 13, 577, 540],⟨areaIndex (0,2,7),true,(110103/1000000)⟩⟩, .regular ⟨.polynomial 42,[38, 552, 10, 583, 31, 557, 545],⟨areaIndex (2,4,8),true,(4279/31250)⟩⟩,
   .regular ⟨.polynomial 44,[584, 3, 553],⟨areaIndex (0,4,5),true,(147403/500000)⟩⟩, .regular ⟨.polynomial 46,[5, 566, 14],⟨areaIndex (2,3,4),true,(310191/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 4, 555],⟨areaIndex (2,4,5),true,(357827/1000000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(642173/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(642173/1000000)⟩, ⟨areaIndex (2,4,5),true,(357827/1000000)⟩, ⟨areaIndex (2,3,4),true,(310191/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(147403/500000)⟩, ⟨areaIndex (2,4,8),true,(4279/31250)⟩, ⟨areaIndex (0,2,7),true,(110103/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(127899/1000000)⟩, ⟨areaIndex (0,5,8),true,(54403/500000)⟩, ⟨areaIndex (2,3,7),true,(95043/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(308971/1000000)⟩, ⟨areaIndex (2,8,9),true,(317313/1000000)⟩, ⟨areaIndex (0,8,9),true,(163033/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(147403/500000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (3,4,5),false,(74261/250000)⟩⟩,
   .regular ⟨.polynomial 49,[4],⟨areaIndex (2,4,5),false,(689809/1000000)⟩⟩, .regular ⟨.polynomial 49,[4],⟨areaIndex (2,3,4),false,(642173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[556, 12, 594, 9, 592, 8, 566],⟨areaIndex (4,7,8),true,(97667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[554, 562, 12, 593, 595, 22, 14],⟨areaIndex (3,7,8),true,(122973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[27, 0, 30, 582, 584, 577, 16],⟨areaIndex (2,7,9),true,(12121/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[3, 24, 576, 15, 4, 5],⟨areaIndex (4,5,7),false,(132709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[8, 564, 1, 577, 7, 11, 20],⟨areaIndex (0,5,7),true,(326299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[1, 564, 4, 566, 12, 0],⟨areaIndex (0,5,8),true,(54407/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(54407/500000)⟩, ⟨areaIndex (0,5,7),true,(326299/1000000)⟩, ⟨areaIndex (4,5,7),false,(132709/250000)⟩,
   ⟨areaIndex (2,7,9),true,(12121/100000)⟩, ⟨areaIndex (3,7,8),true,(122973/1000000)⟩, ⟨areaIndex (4,7,8),true,(97667/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(642173/1000000)⟩, ⟨areaIndex (2,4,5),false,(689809/1000000)⟩, ⟨areaIndex (3,4,5),false,(74261/250000)⟩,
   ⟨areaIndex (0,2,5),true,(147403/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(147403/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(54407/500000)⟩,
   ⟨areaIndex (0,5,9),true,(128067/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(163033/500000)⟩,
   ⟨areaIndex (1,2,7),true,(47187/500000)⟩, ⟨areaIndex (2,4,5),false,(689809/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(308971/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpmpStage0
