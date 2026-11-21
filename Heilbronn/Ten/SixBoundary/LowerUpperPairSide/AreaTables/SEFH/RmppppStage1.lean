module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(139803/250000)), ((469981/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((469981/1000000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((107499/500000),(788577/1000000)), ((57207/250000),(731889/1000000)), ((21133/200000),(566859/1000000)), ((92017/250000),(907/1000)), ((71/100),(1)), ((119863/1000000),(72123/250000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(421329362903/500000000000)⟩, ⟨areaIndex (3,8,9),false,(140792833779/200000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(444167565603/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(166401189663/250000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(16602976833/125000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(13279578009/31250000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(469981/1000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (421329362903/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (140792833779/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (444167565603/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (166401189663/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (16602976833/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (13279578009/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (469981/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 2 4 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 5 7 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 7 0 4 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 9 0 3 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 2 4 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 9 0 2 4 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 8 9 2 4 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (4,7,8,9)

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

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (2,4,5) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (4,5,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 9 0 2 4 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 9 1 2 3 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,5,7,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (3,8,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (4,8,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 31, 20],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 18, 16],⟨areaIndex (4,5,7),false,(656659/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 22, 16],⟨areaIndex (4,8,9),false,(656659/1000000)⟩⟩, .regular ⟨.polynomial 3,[47, 35, 46, 37, 7],⟨areaIndex (1,2,4),true,(109961/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[48, 36, 47, 38, 12],⟨areaIndex (2,5,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 4,[39, 35, 38, 36, 4],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[39, 25, 38, 27, 11],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 6,[61, 41, 55, 51, 13],⟨areaIndex (0,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 7,[62, 27, 56, 45, 14],⟨areaIndex (0,5,9),true,(115247/1000000)⟩⟩, .regular ⟨.polynomial 8,[43, 25, 3, 29, 7],⟨areaIndex (2,5,8),true,(11319/100000)⟩⟩,
   .regular ⟨.polynomial 9,[30, 25, 29, 26, 8],⟨areaIndex (5,8,9),true,(111459/1000000)⟩⟩, .regular ⟨.polynomial 10,[30, 24, 4, 0, 8],⟨areaIndex (5,7,9),true,(11571/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(11571/100000)⟩, ⟨areaIndex (5,8,9),true,(111459/1000000)⟩, ⟨areaIndex (2,5,8),true,(11319/100000)⟩,
   ⟨areaIndex (0,5,9),true,(115247/1000000)⟩, ⟨areaIndex (0,2,5),true,(25661/250000)⟩, ⟨areaIndex (4,7,9),true,(25661/250000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (2,5,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,4),true,(109961/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(656659/1000000)⟩, ⟨areaIndex (4,5,7),false,(656659/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[33, 63, 0, 64, 5, 4, 12],⟨areaIndex (0,2,7),true,(10783/100000)⟩⟩, .regular ⟨.polynomial 12,[29, 45, 26, 47, 2, 46, 12],⟨areaIndex (5,7,9),true,(961/8000)⟩⟩,
   .regular ⟨.polynomial 13,[62, 37, 33, 63, 5, 40, 23],⟨areaIndex (3,5,7),true,(11499/100000)⟩⟩, .regular ⟨.polynomial 14,[65, 1, 41, 6, 64, 34, 17],⟨areaIndex (0,4,7),true,(13759/125000)⟩⟩,
   .regular ⟨.polynomial 15,[50, 29, 11, 34, 48, 32, 16],⟨areaIndex (2,7,8),true,(24317/250000)⟩⟩, .regular ⟨.polynomial 16,[69, 3, 65, 46, 9, 10, 22],⟨areaIndex (0,7,9),true,(105423/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[52, 31, 39, 46, 51, 7, 15],⟨areaIndex (2,5,7),true,(153587/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 68, 55],⟨areaIndex (0,2,3),true,(29383/100000)⟩⟩,
   .regular ⟨.polynomial 19,[69, 2, 43],⟨areaIndex (0,3,9),true,(291423/1000000)⟩⟩, .regular ⟨.polynomial 20,[26, 11, 41],⟨areaIndex (2,4,8),false,(675387/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[22, 15, 8],⟨areaIndex (4,5,7),false,(61989/100000)⟩⟩, .regular ⟨.polynomial 22,[41, 16, 36],⟨areaIndex (4,8,9),true,(72161/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(72161/250000)⟩, ⟨areaIndex (4,5,7),false,(61989/100000)⟩, ⟨areaIndex (2,4,8),false,(675387/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(291423/1000000)⟩, ⟨areaIndex (0,2,3),true,(29383/100000)⟩, ⟨areaIndex (2,5,7),true,(153587/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(105423/1000000)⟩, ⟨areaIndex (2,7,8),true,(24317/250000)⟩, ⟨areaIndex (0,4,7),true,(13759/125000)⟩,
   ⟨areaIndex (3,5,7),true,(11499/100000)⟩, ⟨areaIndex (5,7,9),true,(961/8000)⟩, ⟨areaIndex (0,2,7),true,(10783/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[72],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 24,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 25,[60],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[39, 60, 11, 14, 6, 62, 51],⟨areaIndex (3,7,9),true,(28483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[39, 0, 10, 77, 75, 53, 4],⟨areaIndex (4,7,8),true,(23223/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[39, 49, 75, 76, 78, 55, 14],⟨areaIndex (3,7,8),true,(19127/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[37, 15, 69, 71, 73, 65, 25],⟨areaIndex (2,7,9),true,(149/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[9, 2, 14, 64, 66, 55, 53],⟨areaIndex (3,7,9),true,(118611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[34, 18, 0, 17, 12, 7, 83],⟨areaIndex (0,2,7),true,(37433/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[34, 46, 1, 3, 75, 71, 70],⟨areaIndex (1,5,7),true,(142263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[11, 50, 5, 54, 86, 9, 1],⟨areaIndex (0,2,8),true,(221991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[12, 51, 6, 55, 69, 16],⟨areaIndex (2,5,8),true,(3179/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(3179/25000)⟩, ⟨areaIndex (0,2,8),true,(221991/1000000)⟩, ⟨areaIndex (1,5,7),true,(142263/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(37433/250000)⟩, ⟨areaIndex (3,7,9),true,(118611/1000000)⟩, ⟨areaIndex (2,7,9),true,(149/1600)⟩,
   ⟨areaIndex (3,7,8),true,(19127/200000)⟩, ⟨areaIndex (4,7,8),true,(23223/200000)⟩, ⟨areaIndex (3,7,9),true,(28483/250000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[13, 52, 7, 56, 55, 22],⟨areaIndex (5,8,9),true,(6107/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[37, 0, 13, 57, 42, 69],⟨areaIndex (2,4,8),false,(646237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,9, false⟩,[38, 1, 14, 58, 41, 40],⟨areaIndex (3,8,9),false,(670637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[39, 2, 15, 59, 39],⟨areaIndex (4,8,9),false,(627519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 53, 33, 11, 92, 5, 91],⟨areaIndex (0,2,7),true,(10623/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 54, 34, 12, 75, 5, 36],⟨areaIndex (2,5,7),true,(94287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[2, 55, 35, 13, 61, 5],⟨areaIndex (5,7,9),true,(122831/1000000)⟩⟩, .regular ⟨.polynomial 26,[26, 59],⟨areaIndex (2,4,5),true,(348559/500000)⟩⟩,
   .regular ⟨.polynomial 27,[49, 77, 2],⟨areaIndex (4,5,7),false,(600003/1000000)⟩⟩, .regular ⟨.polynomial 28,[65, 16, 61],⟨areaIndex (4,5,7),true,(60423/200000)⟩⟩,
   .regular ⟨.polynomial 29,[101, 2, 21, 42, 58],⟨areaIndex (1,2,5),true,(108341/1000000)⟩⟩, .regular ⟨.polynomial 30,[22, 79, 98, 3, 59],⟨areaIndex (2,5,9),true,(102973/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(102973/1000000)⟩, ⟨areaIndex (1,2,5),true,(108341/1000000)⟩, ⟨areaIndex (4,5,7),true,(60423/200000)⟩,
   ⟨areaIndex (4,5,7),false,(600003/1000000)⟩, ⟨areaIndex (2,4,5),true,(348559/500000)⟩, ⟨areaIndex (5,7,9),true,(122831/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(94287/500000)⟩, ⟨areaIndex (0,2,7),true,(10623/62500)⟩, ⟨areaIndex (4,8,9),false,(627519/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(670637/1000000)⟩, ⟨areaIndex (2,4,8),false,(646237/1000000)⟩, ⟨areaIndex (5,8,9),true,(6107/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[1, 80, 91, 4, 52],⟨areaIndex (1,2,4),true,(5627/50000)⟩⟩, .regular ⟨.polynomial 31,[0, 68, 89, 81, 54],⟨areaIndex (1,4,9),true,(59013/500000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 50, 82, 77, 6],⟨areaIndex (3,4,9),false,(357479/1000000)⟩⟩, .regular ⟨.polynomial 5,[84, 70, 83, 5, 56],⟨areaIndex (4,7,9),true,(52541/500000)⟩⟩,
   .regular ⟨.polynomial 33,[27, 71, 100, 4, 57],⟨areaIndex (0,5,9),true,(3941/15625)⟩⟩, .regular ⟨.polynomial 8,[9, 69, 11, 73, 8],⟨areaIndex (2,5,8),true,(137281/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[74, 11, 73, 70, 9],⟨areaIndex (5,8,9),true,(7913/62500)⟩⟩, .regular ⟨.polynomial 34,[11, 108, 103, 98, 30, 5, 67],⟨areaIndex (1,5,9),true,(70163/500000)⟩⟩,
   .regular ⟨.polynomial 12,[72, 88, 69, 12, 1, 89, 18],⟨areaIndex (5,7,9),true,(65963/500000)⟩⟩, .regular ⟨.polynomial 13,[105, 25, 76, 106, 4, 83, 66],⟨areaIndex (3,5,7),true,(68791/500000)⟩⟩,
   .regular ⟨.polynomial 35,[103, 77, 100, 90, 11, 82, 32],⟨areaIndex (1,4,9),true,(1573/12500)⟩⟩, .regular ⟨.polynomial 14,[109, 2, 85, 6, 108, 78, 61],⟨areaIndex (0,4,7),true,(127451/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(127451/1000000)⟩, ⟨areaIndex (1,4,9),true,(1573/12500)⟩, ⟨areaIndex (3,5,7),true,(68791/500000)⟩,
   ⟨areaIndex (5,7,9),true,(65963/500000)⟩, ⟨areaIndex (1,5,9),true,(70163/500000)⟩, ⟨areaIndex (5,8,9),true,(7913/62500)⟩,
   ⟨areaIndex (2,5,8),true,(137281/1000000)⟩, ⟨areaIndex (0,5,9),true,(3941/15625)⟩, ⟨areaIndex (4,7,9),true,(52541/500000)⟩,
   ⟨areaIndex (3,4,9),false,(357479/1000000)⟩, ⟨areaIndex (1,4,9),true,(59013/500000)⟩, ⟨areaIndex (1,2,4),true,(5627/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[16, 73, 12, 31, 92, 76, 60],⟨areaIndex (2,7,8),true,(10139/100000)⟩⟩, .regular ⟨.polynomial 16,[113, 4, 109, 30, 36, 9, 66],⟨areaIndex (0,7,9),true,(133059/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[111, 0, 30],⟨areaIndex (0,3,9),true,(34467/100000)⟩⟩, .regular ⟨.polynomial 36,[5, 31, 6],⟨areaIndex (3,5,9),true,(388119/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[35, 12, 77],⟨areaIndex (4,8,9),true,(314197/1000000)⟩⟩, .regular ⟨.polynomial 25,[21],⟨areaIndex (2,3,4),false,(151441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[78, 99, 6, 25, 3, 101, 90],⟨areaIndex (3,7,9),true,(119549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[78, 0, 5, 116, 114, 92, 2],⟨areaIndex (4,7,8),true,(59567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[78, 88, 114, 115, 117, 94, 10],⟨areaIndex (3,7,8),true,(98343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[76, 11, 35, 110, 112, 104, 21],⟨areaIndex (2,7,9),true,(5871/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[75, 24, 28, 103, 105, 94, 6],⟨areaIndex (3,7,9),true,(31033/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[32, 84, 0, 2, 113, 109, 15],⟨areaIndex (1,5,7),true,(36493/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(36493/250000)⟩, ⟨areaIndex (3,7,9),true,(31033/250000)⟩, ⟨areaIndex (2,7,9),true,(5871/62500)⟩,
   ⟨areaIndex (3,7,8),true,(98343/1000000)⟩, ⟨areaIndex (4,7,8),true,(59567/500000)⟩, ⟨areaIndex (3,7,9),true,(119549/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(151441/500000)⟩, ⟨areaIndex (4,8,9),true,(314197/1000000)⟩, ⟨areaIndex (3,5,9),true,(388119/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(34467/100000)⟩, ⟨areaIndex (0,7,9),true,(133059/1000000)⟩, ⟨areaIndex (2,7,8),true,(10139/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[27, 88, 4, 92, 91, 15],⟨areaIndex (5,8,9),true,(128017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[73, 0, 8, 93, 78, 105],⟨areaIndex (2,4,8),false,(640089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,9, false⟩,[74, 1, 9, 94, 23, 76],⟨areaIndex (3,8,9),false,(81861/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[75, 2, 10, 95, 75],⟨areaIndex (4,8,9),false,(310821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 89, 24, 8, 32, 22, 28],⟨areaIndex (2,5,7),true,(98829/500000)⟩⟩, .regular ⟨.polynomial 26,[16, 93],⟨areaIndex (2,4,5),true,(17531/25000)⟩⟩,
   .regular ⟨.polynomial 27,[83, 111, 1],⟨areaIndex (4,5,7),false,(590919/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 8, 92],⟨areaIndex (3,8,9),true,(12619/40000)⟩⟩,
   .regular ⟨.polynomial 28,[100, 12, 96],⟨areaIndex (4,5,7),true,(152567/500000)⟩⟩, .regular ⟨.polynomial 29,[136, 3, 56, 32, 93],⟨areaIndex (1,2,5),true,(13699/125000)⟩⟩,
   .regular ⟨.polynomial 30,[57, 114, 133, 4, 94],⟨areaIndex (2,5,9),true,(6463/62500)⟩⟩, .regular ⟨.polynomial 3,[1, 115, 126, 5, 87],⟨areaIndex (1,2,4),true,(113291/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(113291/1000000)⟩, ⟨areaIndex (2,5,9),true,(6463/62500)⟩, ⟨areaIndex (1,2,5),true,(13699/125000)⟩,
   ⟨areaIndex (4,5,7),true,(152567/500000)⟩, ⟨areaIndex (3,8,9),true,(12619/40000)⟩, ⟨areaIndex (4,5,7),false,(590919/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(17531/25000)⟩, ⟨areaIndex (2,5,7),true,(98829/500000)⟩, ⟨areaIndex (4,8,9),false,(310821/500000)⟩,
   ⟨areaIndex (3,8,9),false,(81861/125000)⟩, ⟨areaIndex (2,4,8),false,(640089/1000000)⟩, ⟨areaIndex (5,8,9),true,(128017/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 32,[18, 84, 116, 111, 6],⟨areaIndex (3,4,9),false,(351631/1000000)⟩⟩, .regular ⟨.polynomial 5,[118, 104, 117, 4, 90],⟨areaIndex (4,7,9),true,(105401/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[61, 105, 134, 3, 91],⟨areaIndex (0,5,9),true,(126181/500000)⟩⟩, .regular ⟨.polynomial 8,[9, 103, 10, 107, 8],⟨areaIndex (2,5,8),true,(14147/100000)⟩⟩,
   .regular ⟨.polynomial 9,[108, 31, 107, 104, 9],⟨areaIndex (5,8,9),true,(25997/200000)⟩⟩, .regular ⟨.polynomial 34,[11, 142, 137, 132, 64, 30, 101],⟨areaIndex (1,5,9),true,(143233/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[106, 122, 103, 12, 1, 123, 16],⟨areaIndex (5,7,9),true,(67141/500000)⟩⟩, .regular ⟨.polynomial 13,[139, 20, 110, 140, 4, 117, 100],⟨areaIndex (3,5,7),true,(139347/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[137, 111, 134, 124, 10, 116, 66],⟨areaIndex (1,4,9),true,(125969/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 106, 10, 25, 125, 109, 93],⟨areaIndex (2,7,8),true,(4091/40000)⟩⟩,
   .regular ⟨.polynomial 16,[146, 3, 142, 24, 69, 8, 99],⟨areaIndex (0,7,9),true,(134673/1000000)⟩⟩, .regular ⟨.polynomial 22,[27, 9, 108],⟨areaIndex (4,8,9),true,(63507/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(63507/200000)⟩, ⟨areaIndex (0,7,9),true,(134673/1000000)⟩, ⟨areaIndex (2,7,8),true,(4091/40000)⟩,
   ⟨areaIndex (1,4,9),true,(125969/1000000)⟩, ⟨areaIndex (3,5,7),true,(139347/1000000)⟩, ⟨areaIndex (5,7,9),true,(67141/500000)⟩,
   ⟨areaIndex (1,5,9),true,(143233/1000000)⟩, ⟨areaIndex (5,8,9),true,(25997/200000)⟩, ⟨areaIndex (2,5,8),true,(14147/100000)⟩,
   ⟨areaIndex (0,5,9),true,(126181/500000)⟩, ⟨areaIndex (4,7,9),true,(105401/1000000)⟩, ⟨areaIndex (3,4,9),false,(351631/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[18],⟨areaIndex (2,3,4),false,(7469/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[108, 26, 2, 146, 144, 122, 1],⟨areaIndex (4,7,8),true,(14941/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[108, 118, 144, 145, 147, 124, 6],⟨areaIndex (3,7,8),true,(19711/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[106, 7, 27, 140, 142, 134, 16],⟨areaIndex (2,7,9),true,(93977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[26, 2, 6, 133, 135, 124, 20],⟨areaIndex (3,7,9),true,(125323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[26, 114, 0, 2, 143, 139, 11],⟨areaIndex (1,5,7),true,(147699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[23, 118, 4, 122, 121, 11],⟨areaIndex (5,8,9),true,(32589/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[103, 0, 7, 123, 108, 135],⟨areaIndex (2,4,8),false,(318821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,9, false⟩,[104, 1, 8, 124, 19, 106],⟨areaIndex (3,8,9),false,(130543/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[105, 2, 9, 125, 105],⟨areaIndex (4,8,9),false,(619303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 119, 20, 8, 28, 18, 23],⟨areaIndex (2,5,7),true,(199661/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 123],⟨areaIndex (2,4,5),true,(5617/8000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(5617/8000)⟩, ⟨areaIndex (2,5,7),true,(199661/1000000)⟩, ⟨areaIndex (4,8,9),false,(619303/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(130543/200000)⟩, ⟨areaIndex (2,4,8),false,(318821/500000)⟩, ⟨areaIndex (5,8,9),true,(32589/250000)⟩,
   ⟨areaIndex (1,5,7),true,(147699/1000000)⟩, ⟨areaIndex (3,7,9),true,(125323/1000000)⟩, ⟨areaIndex (2,7,9),true,(93977/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(19711/200000)⟩, ⟨areaIndex (4,7,8),true,(14941/125000)⟩, ⟨areaIndex (2,3,4),false,(7469/25000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[113, 141, 1],⟨areaIndex (4,5,7),false,(147229/250000)⟩⟩, .regular ⟨.polynomial 37,[10, 8, 122],⟨areaIndex (3,8,9),true,(158439/500000)⟩⟩,
   .regular ⟨.polynomial 28,[130, 12, 126],⟨areaIndex (4,5,7),true,(38191/125000)⟩⟩, .regular ⟨.polynomial 29,[166, 3, 86, 27, 123],⟨areaIndex (1,2,5),true,(109923/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[87, 144, 163, 4, 124],⟨areaIndex (2,5,9),true,(103501/1000000)⟩⟩, .regular ⟨.polynomial 32,[16, 113, 145, 140, 5],⟨areaIndex (3,4,9),false,(1082/3125)⟩⟩,
   .regular ⟨.polynomial 5,[147, 133, 146, 3, 119],⟨areaIndex (4,7,9),true,(52721/500000)⟩⟩, .regular ⟨.polynomial 33,[90, 134, 163, 2, 120],⟨areaIndex (0,5,9),true,(252391/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 132, 9, 136, 7],⟨areaIndex (2,5,8),true,(142407/1000000)⟩⟩, .regular ⟨.polynomial 9,[137, 26, 136, 133, 8],⟨areaIndex (5,8,9),true,(327/2500)⟩⟩,
   .regular ⟨.polynomial 34,[10, 171, 166, 161, 93, 25, 130],⟨areaIndex (1,5,9),true,(17921/125000)⟩⟩, .regular ⟨.polynomial 12,[135, 151, 132, 11, 1, 152, 15],⟨areaIndex (5,7,9),true,(67523/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(67523/500000)⟩, ⟨areaIndex (1,5,9),true,(17921/125000)⟩, ⟨areaIndex (5,8,9),true,(327/2500)⟩,
   ⟨areaIndex (2,5,8),true,(142407/1000000)⟩, ⟨areaIndex (0,5,9),true,(252391/1000000)⟩, ⟨areaIndex (4,7,9),true,(52721/500000)⟩,
   ⟨areaIndex (3,4,9),false,(1082/3125)⟩, ⟨areaIndex (2,5,9),true,(103501/1000000)⟩, ⟨areaIndex (1,2,5),true,(109923/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(38191/125000)⟩, ⟨areaIndex (3,8,9),true,(158439/500000)⟩, ⟨areaIndex (4,5,7),false,(147229/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[168, 19, 139, 169, 4, 146, 129],⟨areaIndex (3,5,7),true,(139727/1000000)⟩⟩, .regular ⟨.polynomial 35,[166, 140, 163, 153, 9, 145, 95],⟨areaIndex (1,4,9),true,(126003/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 135, 9, 24, 154, 138, 122],⟨areaIndex (2,7,8),true,(20487/200000)⟩⟩, .regular ⟨.polynomial 16,[175, 3, 171, 23, 98, 8, 128],⟨areaIndex (0,7,9),true,(67553/500000)⟩⟩,
   .regular ⟨.polynomial 22,[26, 9, 137],⟨areaIndex (4,8,9),true,(31797/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[136, 24, 1, 174, 172, 150, 0],⟨areaIndex (4,7,8),true,(5979/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[136, 146, 172, 173, 175, 152, 5],⟨areaIndex (3,7,8),true,(493/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[134, 6, 25, 168, 170, 162, 14],⟨areaIndex (2,7,9),true,(46993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[24, 2, 5, 161, 163, 152, 18],⟨areaIndex (3,7,9),true,(31413/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[24, 142, 0, 2, 171, 167, 10],⟨areaIndex (1,5,7),true,(2311/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[21, 146, 4, 150, 149, 10],⟨areaIndex (5,8,9),true,(3273/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[131, 0, 6, 151, 136, 163],⟨areaIndex (2,4,8),false,(159263/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(159263/250000)⟩, ⟨areaIndex (5,8,9),true,(3273/25000)⟩, ⟨areaIndex (1,5,7),true,(2311/15625)⟩,
   ⟨areaIndex (3,7,9),true,(31413/250000)⟩, ⟨areaIndex (2,7,9),true,(46993/500000)⟩, ⟨areaIndex (3,7,8),true,(493/5000)⟩,
   ⟨areaIndex (4,7,8),true,(5979/50000)⟩, ⟨areaIndex (4,8,9),true,(31797/100000)⟩, ⟨areaIndex (0,7,9),true,(67553/500000)⟩,
   ⟨areaIndex (2,7,8),true,(20487/200000)⟩, ⟨areaIndex (1,4,9),true,(126003/1000000)⟩, ⟨areaIndex (3,5,7),true,(139727/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,3,9, false⟩,[132, 1, 7, 152, 18, 134],⟨areaIndex (3,8,9),false,(40723/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[133, 2, 8, 153, 133],⟨areaIndex (4,8,9),false,(618739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 147, 19, 8, 26, 17, 21],⟨areaIndex (2,5,7),true,(200107/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 151],⟨areaIndex (2,4,5),true,(140457/200000)⟩⟩,
   .regular ⟨.polynomial 27,[141, 169, 1],⟨areaIndex (4,5,7),false,(58847/100000)⟩⟩, .regular ⟨.polynomial 37,[10, 8, 150],⟨areaIndex (3,8,9),true,(79313/250000)⟩⟩,
   .regular ⟨.polynomial 28,[158, 12, 154],⟨areaIndex (4,5,7),true,(15279/50000)⟩⟩, .regular ⟨.polynomial 30,[114, 171, 190, 3, 151],⟨areaIndex (2,5,9),true,(51759/500000)⟩⟩,
   .regular ⟨.polynomial 5,[173, 159, 172, 1, 145],⟨areaIndex (4,7,9),true,(13181/125000)⟩⟩, .regular ⟨.polynomial 33,[116, 160, 189, 1, 146],⟨areaIndex (0,5,9),true,(252397/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 158, 7, 162, 5],⟨areaIndex (2,5,8),true,(142611/1000000)⟩⟩, .regular ⟨.polynomial 9,[163, 23, 162, 159, 6],⟨areaIndex (5,8,9),true,(131019/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(131019/1000000)⟩, ⟨areaIndex (2,5,8),true,(142611/1000000)⟩, ⟨areaIndex (0,5,9),true,(252397/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(13181/125000)⟩, ⟨areaIndex (2,5,9),true,(51759/500000)⟩, ⟨areaIndex (4,5,7),true,(15279/50000)⟩,
   ⟨areaIndex (3,8,9),true,(79313/250000)⟩, ⟨areaIndex (4,5,7),false,(58847/100000)⟩, ⟨areaIndex (2,4,5),true,(140457/200000)⟩,
   ⟨areaIndex (2,5,7),true,(200107/1000000)⟩, ⟨areaIndex (4,8,9),false,(618739/1000000)⟩, ⟨areaIndex (3,8,9),false,(40723/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[8, 197, 192, 187, 119, 22, 156],⟨areaIndex (1,5,9),true,(28679/200000)⟩⟩, .regular ⟨.polynomial 12,[161, 177, 158, 9, 1, 178, 13],⟨areaIndex (5,7,9),true,(67613/500000)⟩⟩,
   .regular ⟨.polynomial 13,[194, 17, 165, 195, 4, 172, 155],⟨areaIndex (3,5,7),true,(17479/125000)⟩⟩, .regular ⟨.polynomial 15,[11, 160, 7, 21, 179, 163, 147],⟨areaIndex (2,7,8),true,(102461/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[200, 2, 196, 20, 123, 7, 153],⟨areaIndex (0,7,9),true,(135207/1000000)⟩⟩, .regular ⟨.polynomial 22,[23, 8, 162],⟨areaIndex (4,8,9),true,(79507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[161, 21, 1, 199, 197, 175, 0],⟨areaIndex (4,7,8),true,(59793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[161, 171, 197, 198, 200, 177, 4],⟨areaIndex (3,7,8),true,(98613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[159, 5, 22, 193, 195, 187, 12],⟨areaIndex (2,7,9),true,(93987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[21, 2, 5, 186, 188, 177, 15],⟨areaIndex (3,7,9),true,(125737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[21, 167, 0, 2, 196, 192, 9],⟨areaIndex (1,5,7),true,(74003/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[18, 171, 4, 175, 174, 9],⟨areaIndex (5,8,9),true,(16381/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(16381/125000)⟩, ⟨areaIndex (1,5,7),true,(74003/500000)⟩, ⟨areaIndex (3,7,9),true,(125737/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(93987/1000000)⟩, ⟨areaIndex (3,7,8),true,(98613/1000000)⟩, ⟨areaIndex (4,7,8),true,(59793/500000)⟩,
   ⟨areaIndex (4,8,9),true,(79507/250000)⟩, ⟨areaIndex (0,7,9),true,(135207/1000000)⟩, ⟨areaIndex (2,7,8),true,(102461/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(17479/125000)⟩, ⟨areaIndex (5,7,9),true,(67613/500000)⟩, ⟨areaIndex (1,5,9),true,(28679/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[156, 0, 6, 176, 161, 188],⟨areaIndex (2,4,8),false,(318459/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[157, 1, 7, 177, 157],⟨areaIndex (4,8,9),false,(618611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 171, 17, 7, 22, 15, 18],⟨areaIndex (2,5,7),true,(100099/500000)⟩⟩, .regular ⟨.polynomial 26,[11, 175],⟨areaIndex (2,4,5),true,(702311/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[165, 193, 1],⟨areaIndex (4,5,7),false,(588379/1000000)⟩⟩, .regular ⟨.polynomial 28,[181, 10, 177],⟨areaIndex (4,5,7),true,(152793/500000)⟩⟩,
   .regular ⟨.polynomial 30,[137, 194, 213, 2, 174],⟨areaIndex (2,5,9),true,(103521/1000000)⟩⟩, .regular ⟨.polynomial 5,[196, 182, 195, 1, 168],⟨areaIndex (4,7,9),true,(105449/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[139, 183, 212, 1, 169],⟨areaIndex (0,5,9),true,(126199/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 181, 6, 185, 4],⟨areaIndex (2,5,8),true,(142651/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[186, 20, 185, 182, 5],⟨areaIndex (5,8,9),true,(32767/250000)⟩⟩, .regular ⟨.polynomial 12,[183, 199, 180, 7, 0, 200, 10],⟨areaIndex (5,7,9),true,(27053/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(27053/200000)⟩, ⟨areaIndex (5,8,9),true,(32767/250000)⟩, ⟨areaIndex (2,5,8),true,(142651/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(126199/500000)⟩, ⟨areaIndex (4,7,9),true,(105449/1000000)⟩, ⟨areaIndex (2,5,9),true,(103521/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(152793/500000)⟩, ⟨areaIndex (4,5,7),false,(588379/1000000)⟩, ⟨areaIndex (2,4,5),true,(702311/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(100099/500000)⟩, ⟨areaIndex (4,8,9),false,(618611/1000000)⟩, ⟨areaIndex (2,4,8),false,(318459/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[216, 14, 187, 217, 3, 194, 177],⟨areaIndex (3,5,7),true,(139859/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 182, 6, 18, 201, 185, 169],⟨areaIndex (2,7,8),true,(20493/200000)⟩⟩,
   .regular ⟨.polynomial 16,[222, 2, 218, 17, 145, 6, 175],⟨areaIndex (0,7,9),true,(33807/250000)⟩⟩, .regular ⟨.polynomial 22,[20, 7, 184],⟨areaIndex (4,8,9),true,(63607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[183, 18, 1, 221, 219, 197, 0],⟨areaIndex (4,7,8),true,(119587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[180, 4, 18, 214, 216, 208, 10],⟨areaIndex (2,7,9),true,(23497/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[13, 190, 1, 194, 193, 6],⟨areaIndex (5,8,9),true,(65537/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[175, 0, 3, 195, 180, 207],⟨areaIndex (2,4,8),false,(636891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[176, 1, 4, 196, 176],⟨areaIndex (4,8,9),false,(123717/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 190, 13, 4, 17, 11, 14],⟨areaIndex (2,5,7),true,(40043/200000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 194],⟨areaIndex (2,4,5),true,(140463/200000)⟩⟩, .regular ⟨.polynomial 27,[184, 212, 1],⟨areaIndex (4,5,7),false,(294181/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(294181/500000)⟩, ⟨areaIndex (2,4,5),true,(140463/200000)⟩, ⟨areaIndex (2,5,7),true,(40043/200000)⟩,
   ⟨areaIndex (4,8,9),false,(123717/200000)⟩, ⟨areaIndex (2,4,8),false,(636891/1000000)⟩, ⟨areaIndex (5,8,9),true,(65537/500000)⟩,
   ⟨areaIndex (2,7,9),true,(23497/250000)⟩, ⟨areaIndex (4,7,8),true,(119587/1000000)⟩, ⟨areaIndex (4,8,9),true,(63607/200000)⟩,
   ⟨areaIndex (0,7,9),true,(33807/250000)⟩, ⟨areaIndex (2,7,8),true,(20493/200000)⟩, ⟨areaIndex (3,5,7),true,(139859/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[200, 7, 196],⟨areaIndex (4,5,7),true,(305587/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 17, 194],⟨areaIndex (4,8,9),true,(79509/250000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 198, 4, 202, 2],⟨areaIndex (2,5,8),true,(142659/1000000)⟩⟩, .regular ⟨.polynomial 9,[203, 15, 202, 199, 3],⟨areaIndex (5,8,9),true,(65539/500000)⟩⟩,
   .regular ⟨.polynomial 12,[200, 216, 197, 5, 0, 217, 8],⟨areaIndex (5,7,9),true,(135273/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 198, 22, 12, 217, 201, 185],⟨areaIndex (2,7,8),true,(51233/500000)⟩⟩,
   .regular ⟨.polynomial 39,[219, 0, 13],⟨areaIndex (2,4,8),true,(315053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[7, 203, 14, 207, 206, 2],⟨areaIndex (5,8,9),true,(131079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[188, 0, 6, 208, 193, 220],⟨areaIndex (2,4,8),false,(127377/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[189, 1, 7, 209, 189],⟨areaIndex (4,8,9),false,(30929/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 203, 26, 17, 11, 7, 27],⟨areaIndex (2,5,7),true,(100109/500000)⟩⟩, .regular ⟨.polynomial 26,[5, 207],⟨areaIndex (2,4,5),true,(175579/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(175579/250000)⟩, ⟨areaIndex (2,5,7),true,(100109/500000)⟩, ⟨areaIndex (4,8,9),false,(30929/50000)⟩,
   ⟨areaIndex (2,4,8),false,(127377/200000)⟩, ⟨areaIndex (5,8,9),true,(131079/1000000)⟩, ⟨areaIndex (2,4,8),true,(315053/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(51233/500000)⟩, ⟨areaIndex (5,7,9),true,(135273/1000000)⟩, ⟨areaIndex (5,8,9),true,(65539/500000)⟩,
   ⟨areaIndex (2,5,8),true,(142659/1000000)⟩, ⟨areaIndex (4,8,9),true,(79509/250000)⟩, ⟨areaIndex (4,5,7),true,(305587/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 27,[197, 225, 1],⟨areaIndex (4,5,7),false,(588359/1000000)⟩⟩, .regular ⟨.polynomial 9,[213, 8, 212, 209, 0],⟨areaIndex (5,8,9),true,(3277/25000)⟩⟩,
   .regular ⟨.polynomial 12,[210, 226, 207, 2, 0, 227, 5],⟨areaIndex (5,7,9),true,(5411/40000)⟩⟩, .regular ⟨.polynomial 16,[247, 0, 243, 21, 170, 31, 200],⟨areaIndex (0,7,9),true,(67617/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(67617/500000)⟩, ⟨areaIndex (5,7,9),true,(5411/40000)⟩, ⟨areaIndex (5,8,9),true,(3277/25000)⟩,
   ⟨areaIndex (4,5,7),false,(588359/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(67617/500000)⟩, ⟨areaIndex (2,4,5),true,(175579/250000)⟩, ⟨areaIndex (2,4,8),true,(315053/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(305587/1000000)⟩, ⟨areaIndex (4,7,8),true,(119587/1000000)⟩, ⟨areaIndex (5,8,9),true,(3277/25000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppppStage1
