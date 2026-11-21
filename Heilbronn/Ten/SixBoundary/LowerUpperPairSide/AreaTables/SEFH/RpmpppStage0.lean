module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(645551/1000000)), ((277727/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422535856427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (3,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 2 1 3 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 3 5 7 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 7 2 3 5 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 0 3 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 1 3 5 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 8 2 3 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 8 9 0 2 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 8 9 0 3 5 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 8 9 2 3 5 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,5,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (3,5,7,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (3,7,8,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,2,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 9 0 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 7 1 2 3 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,5,7,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (3,5,7,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (4,5,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 5 7 0 2 3 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,2,3,7)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,5,7,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (2,3,5,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (2,3,5) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨5,0,2,7,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 44, 25],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 42, 25],⟨areaIndex (0,3,8),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 32, 20],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 24, 17],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 28, 17],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 5,[43, 39, 42, 40, 12],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 35, 38, 36, 3],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 7,[54, 32, 51, 42, 16],⟨areaIndex (2,3,7),true,(36561/250000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 31, 53, 42, 12],⟨areaIndex (0,3,9),true,(58051/250000)⟩⟩, .regular ⟨.polynomial 9,[53, 32, 0, 34, 18],⟨areaIndex (3,7,9),true,(146939/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 33, 46, 44, 14],⟨areaIndex (1,3,9),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 11,[60, 46, 56, 49, 17],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (1,3,9),true,(133709/1000000)⟩, ⟨areaIndex (3,7,9),true,(146939/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(58051/250000)⟩, ⟨areaIndex (2,3,7),true,(36561/250000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(52731/500000)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,3,8),false,(694137/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 37, 57, 5, 16],⟨areaIndex (0,5,7),true,(28329/250000)⟩⟩, .regular ⟨.polynomial 13,[1, 36, 58, 7, 17],⟨areaIndex (0,5,9),true,(21191/125000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 29, 1, 38, 10],⟨areaIndex (0,5,8),true,(59767/500000)⟩⟩, .regular ⟨.polynomial 15,[53, 40, 51, 8, 19],⟨areaIndex (1,5,7),true,(51259/500000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 39, 52, 10, 20],⟨areaIndex (1,5,9),true,(35667/250000)⟩⟩, .regular ⟨.polynomial 17,[53, 32, 1, 41, 13],⟨areaIndex (1,5,8),true,(23587/200000)⟩⟩,
   .regular ⟨.polynomial 18,[53, 33, 11, 42, 14],⟨areaIndex (2,5,8),true,(1849/15625)⟩⟩, .regular ⟨.polynomial 19,[43, 33, 42, 34, 15],⟨areaIndex (5,8,9),true,(58263/500000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 39, 63, 45, 19],⟨areaIndex (3,4,7),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 21,[58, 44, 4, 55, 26],⟨areaIndex (2,5,9),true,(22107/200000)⟩⟩,
   .regular ⟨.polynomial 22,[58, 68, 45, 73, 11, 10, 33],⟨areaIndex (1,5,9),true,(162913/1000000)⟩⟩, .regular ⟨.polynomial 23,[38, 14, 35, 68, 3, 67, 21],⟨areaIndex (5,7,9),true,(17463/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(17463/125000)⟩, ⟨areaIndex (1,5,9),true,(162913/1000000)⟩, ⟨areaIndex (2,5,9),true,(22107/200000)⟩,
   ⟨areaIndex (3,4,7),true,(51063/500000)⟩, ⟨areaIndex (5,8,9),true,(58263/500000)⟩, ⟨areaIndex (2,5,8),true,(1849/15625)⟩,
   ⟨areaIndex (1,5,8),true,(23587/200000)⟩, ⟨areaIndex (1,5,9),true,(35667/250000)⟩, ⟨areaIndex (1,5,7),true,(51259/500000)⟩,
   ⟨areaIndex (0,5,8),true,(59767/500000)⟩, ⟨areaIndex (0,5,9),true,(21191/125000)⟩, ⟨areaIndex (0,5,7),true,(28329/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[47, 56, 2, 3, 58, 43, 28],⟨areaIndex (4,7,9),true,(6589/62500)⟩⟩, .regular ⟨.polynomial 25,[70, 37, 11, 47, 16, 40, 26],⟨areaIndex (0,7,8),true,(125171/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[62, 38, 3, 48, 15, 41, 27],⟨areaIndex (1,7,8),true,(28291/250000)⟩⟩, .regular ⟨.polynomial 27,[62, 39, 5, 49, 61, 42, 28],⟨areaIndex (2,7,8),true,(10253/100000)⟩⟩,
   .regular ⟨.polynomial 28,[75, 8, 73, 56, 16, 48, 32],⟨areaIndex (0,8,9),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 29,[74, 41, 54, 0, 73, 9, 24],⟨areaIndex (0,5,7),true,(178773/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[65, 42, 55, 58, 22, 10, 25],⟨areaIndex (2,5,7),true,(171197/1000000)⟩⟩, .regular ⟨.polynomial 31,[73, 16, 49],⟨areaIndex (0,4,5),true,(152767/500000)⟩⟩,
   .regular ⟨.polynomial 32,[36, 35, 55],⟨areaIndex (2,5,9),false,(765727/1000000)⟩⟩, .regular ⟨.polynomial 33,[25, 5, 55],⟨areaIndex (2,3,8),true,(170887/500000)⟩⟩,
   .regular ⟨.polynomial 34,[35, 24, 10],⟨areaIndex (3,5,7),false,(65933/125000)⟩⟩, .regular ⟨.polynomial 35,[57, 25, 47],⟨areaIndex (3,8,9),true,(332939/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(332939/1000000)⟩, ⟨areaIndex (3,5,7),false,(65933/125000)⟩, ⟨areaIndex (2,3,8),true,(170887/500000)⟩,
   ⟨areaIndex (2,5,9),false,(765727/1000000)⟩, ⟨areaIndex (0,4,5),true,(152767/500000)⟩, ⟨areaIndex (2,5,7),true,(171197/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(178773/1000000)⟩, ⟨areaIndex (0,8,9),true,(132293/1000000)⟩, ⟨areaIndex (2,7,8),true,(10253/100000)⟩,
   ⟨areaIndex (1,7,8),true,(28291/250000)⟩, ⟨areaIndex (0,7,8),true,(125171/1000000)⟩, ⟨areaIndex (4,7,9),true,(6589/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[4],⟨areaIndex (0,2,5),true,(152767/500000)⟩⟩, .regular ⟨.polynomial 37,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[47, 63, 8, 82, 1, 0],⟨areaIndex (2,5,7),false,(426793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[1, 63, 20, 5, 1],⟨areaIndex (2,3,8),false,(43479/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 62, 12, 32, 78, 76, 22],⟨areaIndex (1,5,7),true,(186819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[43, 60, 10, 73, 75, 67, 64],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 57, 64, 66, 78, 1],⟨areaIndex (1,5,8),true,(155301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 58, 65, 67, 78, 12],⟨areaIndex (2,5,8),true,(152547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[9, 59, 66, 68, 67, 20],⟨areaIndex (5,8,9),true,(73497/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[46, 21, 3, 70, 92, 8, 91],⟨areaIndex (0,2,7),true,(78671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,9, true⟩,[47, 22, 4, 71, 49, 13],⟨areaIndex (2,7,9),false,(456733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[48, 23, 5, 72, 48],⟨areaIndex (5,7,9),false,(189353/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(189353/500000)⟩, ⟨areaIndex (2,7,9),false,(456733/1000000)⟩, ⟨areaIndex (0,2,7),true,(78671/500000)⟩,
   ⟨areaIndex (5,8,9),true,(73497/500000)⟩, ⟨areaIndex (2,5,8),true,(152547/1000000)⟩, ⟨areaIndex (1,5,8),true,(155301/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(156401/1000000)⟩, ⟨areaIndex (1,5,7),true,(186819/1000000)⟩, ⟨areaIndex (2,3,8),false,(43479/62500)⟩,
   ⟨areaIndex (2,5,7),false,(426793/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(152767/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[49, 3, 12, 72, 57, 39],⟨areaIndex (0,3,8),false,(74269/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[50, 4, 13, 73, 11, 83],⟨areaIndex (2,3,8),false,(314499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[51, 5, 14, 74, 51],⟨areaIndex (3,8,9),false,(574113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[52, 6, 15, 75, 78, 68],⟨areaIndex (4,5,8),true,(96071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 64, 10, 74, 88, 9, 29],⟨areaIndex (1,5,7),true,(243797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 65, 11, 75, 88, 9, 31],⟨areaIndex (2,5,7),true,(108247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[3, 66, 12, 76, 77, 9],⟨areaIndex (5,7,9),true,(9529/62500)⟩⟩, .regular ⟨.polynomial 38,[29, 70],⟨areaIndex (0,3,5),true,(725021/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 71],⟨areaIndex (1,3,5),true,(356507/500000)⟩⟩, .regular ⟨.polynomial 40,[29, 72],⟨areaIndex (2,3,5),true,(35119/50000)⟩⟩,
   .regular ⟨.polynomial 41,[30, 73],⟨areaIndex (2,4,5),true,(35119/50000)⟩⟩, .regular ⟨.polynomial 42,[13, 102, 91],⟨areaIndex (0,2,4),true,(171671/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(171671/500000)⟩, ⟨areaIndex (2,4,5),true,(35119/50000)⟩, ⟨areaIndex (2,3,5),true,(35119/50000)⟩,
   ⟨areaIndex (1,3,5),true,(356507/500000)⟩, ⟨areaIndex (0,3,5),true,(725021/1000000)⟩, ⟨areaIndex (5,7,9),true,(9529/62500)⟩,
   ⟨areaIndex (2,5,7),true,(108247/500000)⟩, ⟨areaIndex (1,5,7),true,(243797/1000000)⟩, ⟨areaIndex (4,5,8),true,(96071/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(574113/1000000)⟩, ⟨areaIndex (2,3,8),false,(314499/500000)⟩, ⟨areaIndex (0,3,8),false,(74269/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 3,[61, 18, 5],⟨areaIndex (3,5,7),false,(252621/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 77, 76],⟨areaIndex (4,5,7),true,(282071/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[113, 3, 25, 101, 72],⟨areaIndex (1,2,5),true,(106327/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 97, 100, 5, 30],⟨areaIndex (1,2,3),true,(4911/50000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 95, 101, 5, 31],⟨areaIndex (1,2,4),true,(4911/50000)⟩⟩, .regular ⟨.polynomial 8,[112, 88, 9, 99, 27],⟨areaIndex (0,3,9),true,(250337/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 89, 9, 100, 28],⟨areaIndex (1,3,9),true,(148263/1000000)⟩⟩, .regular ⟨.polynomial 12,[30, 92, 11, 13, 29],⟨areaIndex (0,5,7),true,(267041/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[31, 91, 12, 46, 30],⟨areaIndex (0,5,9),true,(322139/1000000)⟩⟩, .regular ⟨.polynomial 14,[13, 84, 1, 93, 8],⟨areaIndex (0,5,8),true,(182609/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[94, 15, 93, 85, 9],⟨areaIndex (5,8,9),true,(4869/31250)⟩⟩, .regular ⟨.polynomial 20,[115, 9, 114, 96, 70],⟨areaIndex (3,4,7),true,(3209/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(3209/31250)⟩, ⟨areaIndex (5,8,9),true,(4869/31250)⟩, ⟨areaIndex (0,5,8),true,(182609/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(322139/1000000)⟩, ⟨areaIndex (0,5,7),true,(267041/1000000)⟩, ⟨areaIndex (1,3,9),true,(148263/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(250337/1000000)⟩, ⟨areaIndex (1,2,4),true,(4911/50000)⟩, ⟨areaIndex (1,2,3),true,(4911/50000)⟩,
   ⟨areaIndex (1,2,5),true,(106327/1000000)⟩, ⟨areaIndex (4,5,7),true,(282071/1000000)⟩, ⟨areaIndex (3,5,7),false,(252621/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[97, 84, 30, 87, 24],⟨areaIndex (3,7,8),true,(53461/500000)⟩⟩, .regular ⟨.polynomial 47,[11, 85, 48, 88, 25],⟨areaIndex (4,7,8),true,(47579/500000)⟩⟩,
   .regular ⟨.polynomial 48,[120, 97, 5, 108, 82],⟨areaIndex (2,5,9),true,(15007/125000)⟩⟩, .regular ⟨.polynomial 23,[90, 9, 87, 19, 4, 119, 26],⟨areaIndex (5,7,9),true,(5533/31250)⟩⟩,
   .regular ⟨.polynomial 49,[18, 124, 20, 113, 39, 9, 87],⟨areaIndex (1,5,9),true,(7919/40000)⟩⟩, .regular ⟨.polynomial 24,[100, 109, 2, 5, 111, 15, 39],⟨areaIndex (4,7,9),true,(56837/500000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 2, 112, 25, 115, 103, 39],⟨areaIndex (1,3,9),true,(77333/500000)⟩⟩, .regular ⟨.polynomial 25,[23, 91, 10, 6, 13, 94, 80],⟨areaIndex (0,7,8),true,(153729/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 92, 3, 7, 1, 95, 81],⟨areaIndex (1,7,8),true,(125121/1000000)⟩⟩, .regular ⟨.polynomial 27,[23, 93, 6, 8, 115, 96, 82],⟨areaIndex (2,7,8),true,(26657/250000)⟩⟩,
   .regular ⟨.polynomial 31,[124, 12, 30],⟨areaIndex (0,4,5),true,(2323/6250)⟩⟩, .regular ⟨.polynomial 51,[44, 36, 7],⟨areaIndex (2,5,9),false,(70647/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(70647/100000)⟩, ⟨areaIndex (0,4,5),true,(2323/6250)⟩, ⟨areaIndex (2,7,8),true,(26657/250000)⟩,
   ⟨areaIndex (1,7,8),true,(125121/1000000)⟩, ⟨areaIndex (0,7,8),true,(153729/1000000)⟩, ⟨areaIndex (1,3,9),true,(77333/500000)⟩,
   ⟨areaIndex (4,7,9),true,(56837/500000)⟩, ⟨areaIndex (1,5,9),true,(7919/40000)⟩, ⟨areaIndex (5,7,9),true,(5533/31250)⟩,
   ⟨areaIndex (2,5,9),true,(15007/125000)⟩, ⟨areaIndex (4,7,8),true,(47579/500000)⟩, ⟨areaIndex (3,7,8),true,(53461/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[108, 11, 99],⟨areaIndex (3,5,7),true,(146461/500000)⟩⟩, .regular ⟨.polynomial 34,[86, 43, 9],⟨areaIndex (3,5,7),false,(9613/20000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 87, 10],⟨areaIndex (3,7,9),false,(344129/1000000)⟩⟩, .regular ⟨.polynomial 35,[14, 45, 99],⟨areaIndex (3,8,9),true,(356323/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[36, 14, 103],⟨areaIndex (4,5,7),true,(284229/1000000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (0,2,5),true,(2323/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[99, 5, 22, 134, 99],⟨areaIndex (0,5,7),false,(98843/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[100, 6, 23, 135, 141, 34],⟨areaIndex (1,3,7),true,(7853/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[101, 7, 24, 136, 141, 98],⟨areaIndex (1,5,7),false,(10501/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[102, 8, 25, 137, 140, 35],⟨areaIndex (2,3,7),true,(9423/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[103, 9, 26, 138, 4, 56],⟨areaIndex (2,5,7),false,(385599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[104, 10, 27, 139, 29, 118],⟨areaIndex (3,7,9),true,(156647/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(156647/1000000)⟩, ⟨areaIndex (2,5,7),false,(385599/1000000)⟩, ⟨areaIndex (2,3,7),true,(9423/62500)⟩,
   ⟨areaIndex (1,5,7),false,(10501/20000)⟩, ⟨areaIndex (1,3,7),true,(7853/62500)⟩, ⟨areaIndex (0,5,7),false,(98843/200000)⟩,
   ⟨areaIndex (0,2,5),true,(2323/6250)⟩, ⟨areaIndex (4,5,7),true,(284229/1000000)⟩, ⟨areaIndex (3,8,9),true,(356323/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(344129/1000000)⟩, ⟨areaIndex (3,5,7),false,(9613/20000)⟩, ⟨areaIndex (3,5,7),true,(146461/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,5,9, true⟩,[105, 11, 28, 140, 27, 97],⟨areaIndex (5,7,9),false,(174963/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[103, 12, 44, 5, 134, 131, 22],⟨areaIndex (2,7,9),true,(96433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[48, 25, 16, 4, 8, 42, 28],⟨areaIndex (0,5,7),true,(153349/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[13, 114, 26, 123, 43, 0],⟨areaIndex (0,5,8),true,(1597/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[14, 115, 27, 124, 43, 47],⟨areaIndex (1,5,8),true,(185131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[15, 116, 28, 125, 43, 47],⟨areaIndex (2,5,8),true,(177791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[16, 117, 29, 126, 125, 26],⟨areaIndex (5,8,9),true,(84269/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[104, 27, 7, 18, 65, 137],⟨areaIndex (2,3,7),false,(174967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[105, 1, 16, 128, 113, 38],⟨areaIndex (0,3,8),false,(568789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[106, 2, 17, 129, 67, 139],⟨areaIndex (2,3,8),false,(151249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[107, 3, 18, 130, 107],⟨areaIndex (3,8,9),false,(552569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[108, 4, 19, 131, 134, 124],⟨areaIndex (4,5,8),true,(24633/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(24633/250000)⟩, ⟨areaIndex (3,8,9),false,(552569/1000000)⟩, ⟨areaIndex (2,3,8),false,(151249/250000)⟩,
   ⟨areaIndex (0,3,8),false,(568789/1000000)⟩, ⟨areaIndex (2,3,7),false,(174967/500000)⟩, ⟨areaIndex (5,8,9),true,(84269/500000)⟩,
   ⟨areaIndex (2,5,8),true,(177791/1000000)⟩, ⟨areaIndex (1,5,8),true,(185131/1000000)⟩, ⟨areaIndex (0,5,8),true,(1597/8000)⟩,
   ⟨areaIndex (0,5,7),true,(153349/500000)⟩, ⟨areaIndex (2,7,9),true,(96433/1000000)⟩, ⟨areaIndex (5,7,9),false,(174963/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,0,5, true⟩,[1, 120, 12, 35, 52, 8, 39],⟨areaIndex (0,5,7),true,(155879/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 121, 13, 36, 52, 8, 32],⟨areaIndex (1,5,7),true,(276461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[3, 122, 14, 37, 52, 8, 35],⟨areaIndex (2,5,7),true,(234431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[111, 35, 33, 22, 51, 21, 157],⟨areaIndex (0,2,7),true,(182937/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[32, 127],⟨areaIndex (0,3,5),true,(753579/1000000)⟩⟩, .regular ⟨.polynomial 39,[32, 128],⟨areaIndex (1,3,5),true,(724971/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[32, 129],⟨areaIndex (2,3,5),true,(353239/500000)⟩⟩, .regular ⟨.polynomial 41,[33, 130],⟨areaIndex (2,4,5),true,(353239/500000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 159, 148],⟨areaIndex (0,2,4),true,(368937/1000000)⟩⟩, .regular ⟨.polynomial 0,[126, 161, 8],⟨areaIndex (3,5,7),false,(475379/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 44, 133],⟨areaIndex (4,5,7),true,(28669/100000)⟩⟩, .regular ⟨.polynomial 44,[170, 3, 29, 54, 129],⟨areaIndex (1,2,5),true,(57969/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(57969/500000)⟩, ⟨areaIndex (4,5,7),true,(28669/100000)⟩, ⟨areaIndex (3,5,7),false,(475379/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(368937/1000000)⟩, ⟨areaIndex (2,4,5),true,(353239/500000)⟩, ⟨areaIndex (2,3,5),true,(353239/500000)⟩,
   ⟨areaIndex (1,3,5),true,(724971/1000000)⟩, ⟨areaIndex (0,3,5),true,(753579/1000000)⟩, ⟨areaIndex (0,2,7),true,(182937/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(234431/1000000)⟩, ⟨areaIndex (1,5,7),true,(276461/1000000)⟩, ⟨areaIndex (0,5,7),true,(155879/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[0, 154, 157, 5, 36],⟨areaIndex (1,2,3),true,(108263/1000000)⟩⟩, .regular ⟨.polynomial 54,[171, 36, 165, 7, 130],⟨areaIndex (1,3,7),true,(1983/15625)⟩⟩,
   .regular ⟨.polynomial 7,[131, 18, 166, 7, 37],⟨areaIndex (0,2,3),false,(41357/50000)⟩⟩, .regular ⟨.polynomial 8,[170, 146, 10, 157, 85],⟨areaIndex (0,3,9),true,(50653/200000)⟩⟩,
   .regular ⟨.polynomial 9,[168, 147, 0, 39, 133],⟨areaIndex (3,7,9),true,(157621/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 148, 11, 159, 87],⟨areaIndex (1,3,9),true,(78587/500000)⟩⟩,
   .regular ⟨.polynomial 12,[36, 41, 13, 15, 88],⟨areaIndex (0,5,7),true,(314813/1000000)⟩⟩, .regular ⟨.polynomial 13,[37, 150, 14, 52, 89],⟨areaIndex (0,5,9),true,(192071/500000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 143, 1, 152, 10],⟨areaIndex (0,5,8),true,(209013/1000000)⟩⟩, .regular ⟨.polynomial 19,[153, 53, 152, 144, 11],⟨areaIndex (5,8,9),true,(170407/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[39, 26, 174, 19, 45],⟨areaIndex (0,2,7),false,(64497/125000)⟩⟩, .regular ⟨.polynomial 20,[175, 12, 174, 46, 40],⟨areaIndex (3,4,7),true,(109069/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(109069/1000000)⟩, ⟨areaIndex (0,2,7),false,(64497/125000)⟩, ⟨areaIndex (5,8,9),true,(170407/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(209013/1000000)⟩, ⟨areaIndex (0,5,9),true,(192071/500000)⟩, ⟨areaIndex (0,5,7),true,(314813/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(78587/500000)⟩, ⟨areaIndex (3,7,9),true,(157621/1000000)⟩, ⟨areaIndex (0,3,9),true,(50653/200000)⟩,
   ⟨areaIndex (0,2,3),false,(41357/50000)⟩, ⟨areaIndex (1,3,7),true,(1983/15625)⟩, ⟨areaIndex (1,2,3),true,(108263/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 56,[39, 45, 10, 56, 47],⟨areaIndex (1,7,9),false,(4321/8000)⟩⟩, .regular ⟨.polynomial 57,[165, 57, 35, 14, 38],⟨areaIndex (4,7,9),true,(143/1250)⟩⟩,
   .regular ⟨.polynomial 46,[49, 146, 9, 149, 37],⟨areaIndex (3,7,8),true,(119741/1000000)⟩⟩, .regular ⟨.polynomial 47,[16, 147, 1, 150, 38],⟨areaIndex (4,7,8),true,(106597/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[182, 159, 8, 170, 144],⟨areaIndex (2,5,9),true,(63691/500000)⟩⟩, .regular ⟨.polynomial 23,[152, 13, 149, 24, 7, 181, 32],⟨areaIndex (5,7,9),true,(96243/500000)⟩⟩,
   .regular ⟨.polynomial 49,[23, 186, 25, 175, 48, 12, 15],⟨areaIndex (1,5,9),true,(234789/1000000)⟩⟩, .regular ⟨.polynomial 24,[162, 171, 2, 7, 173, 20, 101],⟨areaIndex (4,7,9),true,(115873/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[187, 2, 174, 13, 186, 55, 45],⟨areaIndex (0,3,9),true,(130697/500000)⟩⟩, .regular ⟨.polynomial 50,[20, 3, 175, 31, 178, 56, 46],⟨areaIndex (1,3,9),true,(191369/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[29, 154, 14, 7, 1, 157, 143],⟨areaIndex (0,7,8),true,(86223/500000)⟩⟩, .regular ⟨.polynomial 26,[29, 155, 4, 8, 1, 158, 144],⟨areaIndex (1,7,8),true,(34803/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(34803/250000)⟩, ⟨areaIndex (0,7,8),true,(86223/500000)⟩, ⟨areaIndex (1,3,9),true,(191369/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(130697/500000)⟩, ⟨areaIndex (4,7,9),true,(115873/1000000)⟩, ⟨areaIndex (1,5,9),true,(234789/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(96243/500000)⟩, ⟨areaIndex (2,5,9),true,(63691/500000)⟩, ⟨areaIndex (4,7,8),true,(106597/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(119741/1000000)⟩, ⟨areaIndex (4,7,9),true,(143/1250)⟩, ⟨areaIndex (1,7,9),false,(4321/8000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[29, 156, 7, 9, 178, 159, 145],⟨areaIndex (2,7,8),true,(6879/62500)⟩⟩, .regular ⟨.polynomial 59,[14, 189, 41],⟨areaIndex (0,2,3),false,(77291/100000)⟩⟩,
   .regular ⟨.polynomial 31,[188, 17, 38],⟨areaIndex (0,4,5),true,(80109/200000)⟩⟩, .regular ⟨.polynomial 60,[54, 14, 9],⟨areaIndex (1,5,9),false,(872689/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[172, 13, 163],⟨areaIndex (3,5,7),true,(305741/1000000)⟩⟩, .regular ⟨.polynomial 34,[150, 24, 11],⟨areaIndex (3,5,7),false,(58/125)⟩⟩,
   .regular ⟨.polynomial 34,[1, 151, 12],⟨areaIndex (3,7,9),false,(7897/25000)⟩⟩, .regular ⟨.polynomial 35,[16, 26, 163],⟨areaIndex (3,8,9),true,(185181/500000)⟩⟩,
   .regular ⟨.polynomial 53,[44, 16, 167],⟨areaIndex (4,5,7),true,(298129/1000000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (0,2,5),true,(80109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[163, 5, 27, 198, 163],⟨areaIndex (0,5,7),false,(120349/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[164, 6, 28, 199, 205, 41],⟨areaIndex (1,3,7),true,(129113/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(129113/1000000)⟩, ⟨areaIndex (0,5,7),false,(120349/250000)⟩, ⟨areaIndex (0,2,5),true,(80109/200000)⟩,
   ⟨areaIndex (4,5,7),true,(298129/1000000)⟩, ⟨areaIndex (3,8,9),true,(185181/500000)⟩, ⟨areaIndex (3,7,9),false,(7897/25000)⟩,
   ⟨areaIndex (3,5,7),false,(58/125)⟩, ⟨areaIndex (3,5,7),true,(305741/1000000)⟩, ⟨areaIndex (1,5,9),false,(872689/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(80109/200000)⟩, ⟨areaIndex (0,2,3),false,(77291/100000)⟩, ⟨areaIndex (2,7,8),true,(6879/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[165, 7, 29, 200, 203, 41],⟨areaIndex (2,3,7),true,(154551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[166, 8, 30, 201, 3, 119],⟨areaIndex (2,5,7),false,(356949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[167, 9, 31, 202, 17, 181],⟨areaIndex (3,7,9),true,(82067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,5,9, true⟩,[168, 10, 32, 203, 31, 160],⟨areaIndex (5,7,9),false,(155919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[166, 11, 50, 4, 197, 194, 23],⟨areaIndex (2,7,9),true,(97483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[55, 26, 16, 4, 7, 48, 32],⟨areaIndex (0,5,7),true,(345991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[12, 177, 27, 186, 49, 0],⟨areaIndex (0,5,8),true,(220387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[13, 178, 28, 187, 49, 53],⟨areaIndex (1,5,8),true,(100359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[14, 179, 29, 188, 49, 53],⟨areaIndex (2,5,8),true,(188587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[15, 180, 30, 189, 188, 27],⟨areaIndex (5,8,9),true,(177679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[167, 28, 7, 17, 128, 200],⟨areaIndex (2,3,7),false,(316997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[168, 1, 15, 191, 176, 26],⟨areaIndex (0,3,8),false,(139411/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(139411/250000)⟩, ⟨areaIndex (2,3,7),false,(316997/1000000)⟩, ⟨areaIndex (5,8,9),true,(177679/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(188587/1000000)⟩, ⟨areaIndex (1,5,8),true,(100359/500000)⟩, ⟨areaIndex (0,5,8),true,(220387/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(345991/1000000)⟩, ⟨areaIndex (2,7,9),true,(97483/1000000)⟩, ⟨areaIndex (5,7,9),false,(155919/500000)⟩,
   ⟨areaIndex (3,7,9),true,(82067/500000)⟩, ⟨areaIndex (2,5,7),false,(356949/1000000)⟩, ⟨areaIndex (2,3,7),true,(154551/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[169, 2, 16, 192, 130, 202],⟨areaIndex (2,3,8),false,(148703/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[170, 3, 17, 193, 170],⟨areaIndex (3,8,9),false,(135857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[171, 4, 18, 194, 197, 187],⟨areaIndex (4,5,8),true,(12447/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,5, true⟩,[1, 183, 12, 36, 58, 8, 43],⟨areaIndex (0,5,7),true,(347717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 184, 13, 37, 58, 8, 33],⟨areaIndex (1,5,7),true,(297943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[3, 185, 14, 38, 58, 8, 36],⟨areaIndex (2,5,7),true,(61243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[174, 36, 34, 21, 57, 20, 220],⟨areaIndex (0,2,7),true,(9901/50000)⟩⟩, .regular ⟨.polynomial 38,[32, 190],⟨areaIndex (0,3,5),true,(96537/125000)⟩⟩,
   .regular ⟨.polynomial 39,[32, 191],⟨areaIndex (1,3,5),true,(369531/500000)⟩⟩, .regular ⟨.polynomial 40,[32, 192],⟨areaIndex (2,3,5),true,(354957/500000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 221, 210],⟨areaIndex (0,2,4),true,(19201/50000)⟩⟩, .regular ⟨.polynomial 0,[188, 223, 7],⟨areaIndex (3,5,7),false,(21971/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(21971/50000)⟩, ⟨areaIndex (0,2,4),true,(19201/50000)⟩, ⟨areaIndex (2,3,5),true,(354957/500000)⟩,
   ⟨areaIndex (1,3,5),true,(369531/500000)⟩, ⟨areaIndex (0,3,5),true,(96537/125000)⟩, ⟨areaIndex (0,2,7),true,(9901/50000)⟩,
   ⟨areaIndex (2,5,7),true,(61243/250000)⟩, ⟨areaIndex (1,5,7),true,(297943/1000000)⟩, ⟨areaIndex (0,5,7),true,(347717/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(12447/125000)⟩, ⟨areaIndex (3,8,9),false,(135857/250000)⟩, ⟨areaIndex (2,3,8),false,(148703/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 43,[9, 44, 195],⟨areaIndex (4,5,7),true,(299173/1000000)⟩⟩, .regular ⟨.polynomial 61,[27, 215, 227, 3, 35],⟨areaIndex (2,5,9),true,(26723/200000)⟩⟩,
   .regular ⟨.polynomial 9,[191, 31, 226, 205, 33],⟨areaIndex (0,3,9),false,(43639/62500)⟩⟩, .regular ⟨.polynomial 13,[29, 206, 7, 1, 145],⟨areaIndex (0,5,9),true,(420251/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 199, 12, 208, 4],⟨areaIndex (0,5,8),true,(118521/500000)⟩⟩, .regular ⟨.polynomial 19,[209, 47, 208, 200, 5],⟨areaIndex (5,8,9),true,(93809/500000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 37, 230, 12, 31],⟨areaIndex (2,3,7),true,(17309/100000)⟩⟩, .regular ⟨.polynomial 55,[32, 20, 231, 13, 38],⟨areaIndex (0,2,7),false,(106151/250000)⟩⟩,
   .regular ⟨.polynomial 62,[1, 50, 27, 39, 30],⟨areaIndex (3,7,9),true,(176837/1000000)⟩⟩, .regular ⟨.polynomial 57,[221, 51, 28, 8, 31],⟨areaIndex (4,7,9),true,(65927/500000)⟩⟩,
   .regular ⟨.polynomial 46,[41, 202, 1, 205, 30],⟨areaIndex (3,7,8),true,(1799/12500)⟩⟩, .regular ⟨.polynomial 47,[10, 203, 1, 206, 31],⟨areaIndex (4,7,8),true,(25709/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(25709/200000)⟩, ⟨areaIndex (3,7,8),true,(1799/12500)⟩, ⟨areaIndex (4,7,9),true,(65927/500000)⟩,
   ⟨areaIndex (3,7,9),true,(176837/1000000)⟩, ⟨areaIndex (0,2,7),false,(106151/250000)⟩, ⟨areaIndex (2,3,7),true,(17309/100000)⟩,
   ⟨areaIndex (5,8,9),true,(93809/500000)⟩, ⟨areaIndex (0,5,8),true,(118521/500000)⟩, ⟨areaIndex (0,5,9),true,(420251/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(43639/62500)⟩, ⟨areaIndex (2,5,9),true,(26723/200000)⟩, ⟨areaIndex (4,5,7),true,(299173/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 48,[238, 215, 8, 226, 9],⟨areaIndex (2,5,9),true,(37103/250000)⟩⟩, .regular ⟨.polynomial 23,[208, 52, 205, 17, 7, 237, 25],⟨areaIndex (5,7,9),true,(203681/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 242, 18, 231, 40, 52, 46],⟨areaIndex (0,2,3),true,(245789/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 1, 229, 23, 241, 46, 37],⟨areaIndex (0,3,9),true,(38813/125000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 208, 3, 5, 230, 211, 197],⟨areaIndex (2,7,8),true,(58979/500000)⟩⟩, .regular ⟨.polynomial 59,[9, 241, 30],⟨areaIndex (0,2,3),false,(648601/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[240, 13, 27],⟨areaIndex (0,4,5),true,(214809/500000)⟩⟩, .regular ⟨.polynomial 63,[12, 25, 50],⟨areaIndex (2,3,5),true,(723803/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[224, 9, 215],⟨areaIndex (3,5,7),true,(1031/3125)⟩⟩, .regular ⟨.polynomial 34,[202, 12, 7],⟨areaIndex (3,5,7),false,(433589/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 203, 8],⟨areaIndex (3,7,9),false,(140253/500000)⟩⟩, .regular ⟨.polynomial 34,[2, 14, 9],⟨areaIndex (3,5,9),true,(355219/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(355219/500000)⟩, ⟨areaIndex (3,7,9),false,(140253/500000)⟩, ⟨areaIndex (3,5,7),false,(433589/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(1031/3125)⟩, ⟨areaIndex (2,3,5),true,(723803/1000000)⟩, ⟨areaIndex (0,4,5),true,(214809/500000)⟩,
   ⟨areaIndex (0,2,3),false,(648601/1000000)⟩, ⟨areaIndex (2,7,8),true,(58979/500000)⟩, ⟨areaIndex (0,3,9),true,(38813/125000)⟩,
   ⟨areaIndex (0,2,3),true,(245789/1000000)⟩, ⟨areaIndex (5,7,9),true,(203681/1000000)⟩, ⟨areaIndex (2,5,9),true,(37103/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 53,[33, 12, 219],⟨areaIndex (4,5,7),true,(321121/1000000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (0,2,5),true,(214809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[215, 5, 34, 250, 215],⟨areaIndex (0,5,7),false,(457217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[216, 6, 35, 251, 257, 30],⟨areaIndex (1,3,7),true,(26951/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[217, 7, 36, 252, 2, 170],⟨areaIndex (2,5,7),false,(31013/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[218, 8, 37, 253, 13, 5],⟨areaIndex (3,7,9),true,(191461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[216, 9, 37, 2, 247, 244, 17],⟨areaIndex (2,7,9),true,(100541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[42, 20, 14, 24, 5, 35, 26],⟨areaIndex (0,5,7),true,(48723/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,7, true⟩,[10, 227, 21, 236, 256, 5],⟨areaIndex (0,7,8),false,(120567/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[11, 228, 22, 237, 13, 39],⟨areaIndex (2,5,8),true,(207791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, false⟩,[12, 229, 23, 238, 215, 11],⟨areaIndex (3,8,9),false,(525039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 227, 5, 24, 15, 1, 22],⟨areaIndex (2,5,7),true,(16999/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(16999/62500)⟩, ⟨areaIndex (3,8,9),false,(525039/1000000)⟩, ⟨areaIndex (2,5,8),true,(207791/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(120567/500000)⟩, ⟨areaIndex (0,5,7),true,(48723/125000)⟩, ⟨areaIndex (2,7,9),true,(100541/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(191461/1000000)⟩, ⟨areaIndex (2,5,7),false,(31013/100000)⟩, ⟨areaIndex (1,3,7),true,(26951/200000)⟩,
   ⟨areaIndex (0,5,7),false,(457217/1000000)⟩, ⟨areaIndex (0,2,5),true,(214809/500000)⟩, ⟨areaIndex (4,5,7),true,(321121/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[216, 22, 26, 11, 37, 10, 262],⟨areaIndex (0,2,7),true,(215663/1000000)⟩⟩, .regular ⟨.polynomial 0,[261, 5, 16],⟨areaIndex (0,3,5),true,(25397/31250)⟩⟩,
   .regular ⟨.polynomial 64,[31, 2, 17],⟨areaIndex (2,3,5),true,(387497/500000)⟩⟩, .regular ⟨.polynomial 61,[13, 253, 265, 0, 21],⟨areaIndex (2,5,9),true,(172723/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 19, 2, 4, 182],⟨areaIndex (0,5,7),true,(19999/50000)⟩⟩, .regular ⟨.polynomial 12,[15, 20, 3, 5, 14],⟨areaIndex (2,3,5),true,(793457/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[16, 28, 1, 2, 13],⟨areaIndex (0,5,9),true,(504919/1000000)⟩⟩, .regular ⟨.polynomial 66,[5, 29, 0, 22, 224],⟨areaIndex (0,5,7),true,(8159/20000)⟩⟩,
   .regular ⟨.polynomial 67,[15, 225, 4, 23, 2],⟨areaIndex (5,7,9),false,(246383/1000000)⟩⟩, .regular ⟨.polynomial 68,[8, 240, 1, 28, 16],⟨areaIndex (0,7,8),true,(43967/200000)⟩⟩,
   .regular ⟨.polynomial 68,[13, 17, 9, 241, 2],⟨areaIndex (2,7,8),false,(2683/20000)⟩⟩, .regular ⟨.polynomial 69,[10, 239, 1, 16, 0],⟨areaIndex (0,7,9),true,(78567/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(78567/250000)⟩, ⟨areaIndex (2,7,8),false,(2683/20000)⟩, ⟨areaIndex (0,7,8),true,(43967/200000)⟩,
   ⟨areaIndex (5,7,9),false,(246383/1000000)⟩, ⟨areaIndex (0,5,7),true,(8159/20000)⟩, ⟨areaIndex (0,5,9),true,(504919/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(793457/1000000)⟩, ⟨areaIndex (0,5,7),true,(19999/50000)⟩, ⟨areaIndex (2,5,9),true,(172723/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(387497/500000)⟩, ⟨areaIndex (0,3,5),true,(25397/31250)⟩, ⟨areaIndex (0,2,7),true,(215663/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 70,[272, 34, 0, 27, 25],⟨areaIndex (0,5,7),true,(218579/500000)⟩⟩, .regular ⟨.polynomial 71,[0, 241, 1, 244, 4],⟨areaIndex (0,7,8),true,(141817/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(141817/500000)⟩, ⟨areaIndex (0,5,7),true,(218579/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 17)
    (index := areaIndex (0,7,8)) (low := (141817/500000))
    (high := (120567/500000)) hb20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmpppStage0
