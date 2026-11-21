module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(907/1000)), ((119863/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,9),false,(5234489787859/6280000000000)⟩,
   ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (5234489787859/6280000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4177914831/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,3) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,2,3) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,3,5) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 2 5 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 8 0 1 3 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 7 0 1 2 3

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 7 0 2 3 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,3,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,2,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,9) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,3,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (4,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 4 3 5 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 8 1 2 3 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,3,4,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 0 8 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 7 8 0 2 3 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 4 0 1 3 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 56, 38],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[14, 51, 38],⟨areaIndex (0,1,8),false,(508479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 53, 34],⟨areaIndex (0,2,7),false,(527343/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 56, 53],⟨areaIndex (2,3,8),false,(713343/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 36, 30],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 5,[64, 35, 60, 45, 13],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 34, 38, 35, 8],⟨areaIndex (2,5,7),true,(20813/200000)⟩⟩, .regular ⟨.polynomial 7,[62, 45, 58, 1, 20],⟨areaIndex (2,3,7),true,(106721/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 45, 58, 47, 21],⟨areaIndex (3,5,8),true,(25693/250000)⟩⟩, .regular ⟨.polynomial 9,[60, 37, 57, 1, 6],⟨areaIndex (3,4,7),true,(21133/200000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 44, 53, 47, 8],⟨areaIndex (3,8,9),true,(102057/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 61, 26, 66, 36, 63, 10],⟨areaIndex (2,5,8),true,(4773/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(4773/40000)⟩, ⟨areaIndex (3,8,9),true,(102057/1000000)⟩, ⟨areaIndex (3,4,7),true,(21133/200000)⟩,
   ⟨areaIndex (3,5,8),true,(25693/250000)⟩, ⟨areaIndex (2,3,7),true,(106721/1000000)⟩, ⟨areaIndex (2,5,7),true,(20813/200000)⟩,
   ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩, ⟨areaIndex (2,3,8),false,(713343/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(527343/1000000)⟩, ⟨areaIndex (0,1,8),false,(508479/1000000)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[66, 49, 0, 70, 57, 6, 16],⟨areaIndex (0,2,8),true,(119743/1000000)⟩⟩, .regular ⟨.polynomial 13,[42, 51, 31, 7, 41, 52, 18],⟨areaIndex (2,5,7),true,(26817/200000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 39, 52, 1, 65, 55, 10],⟨areaIndex (0,1,7),true,(142463/1000000)⟩⟩, .regular ⟨.polynomial 15,[74, 5, 9, 63, 73, 43, 25],⟨areaIndex (1,4,7),true,(115409/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[71, 31, 47, 62, 66, 2, 11],⟨areaIndex (0,2,8),true,(132099/1000000)⟩⟩, .regular ⟨.polynomial 17,[30, 2, 55],⟨areaIndex (0,3,7),false,(80627/125000)⟩⟩,
   .regular ⟨.polynomial 18,[28, 1, 68],⟨areaIndex (2,3,8),false,(168561/250000)⟩⟩, .regular ⟨.polynomial 19,[2, 66, 46],⟨areaIndex (0,2,4),true,(318099/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[70, 63, 9],⟨areaIndex (0,3,9),true,(288057/1000000)⟩⟩, .regular ⟨.polynomial 21,[59, 5, 11],⟨areaIndex (1,3,4),true,(157037/500000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 50, 12],⟨areaIndex (2,3,4),true,(152693/500000)⟩⟩, .regular ⟨.polynomial 23,[15, 48, 43],⟨areaIndex (2,3,8),true,(292721/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(292721/1000000)⟩, ⟨areaIndex (2,3,4),true,(152693/500000)⟩, ⟨areaIndex (1,3,4),true,(157037/500000)⟩,
   ⟨areaIndex (0,3,9),true,(288057/1000000)⟩, ⟨areaIndex (0,2,4),true,(318099/1000000)⟩, ⟨areaIndex (2,3,8),false,(168561/250000)⟩,
   ⟨areaIndex (0,3,7),false,(80627/125000)⟩, ⟨areaIndex (0,2,8),true,(132099/1000000)⟩, ⟨areaIndex (1,4,7),true,(115409/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(142463/1000000)⟩, ⟨areaIndex (2,5,7),true,(26817/200000)⟩, ⟨areaIndex (0,2,8),true,(119743/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[51, 12, 41],⟨areaIndex (2,4,5),true,(12213/40000)⟩⟩, .regular ⟨.polynomial 25,[16, 45, 40],⟨areaIndex (3,5,7),true,(72193/250000)⟩⟩,
   .regular ⟨.polynomial 26,[20],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 27,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 27,[61],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(347307/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,3,4),false,(27787/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[44, 69, 82, 16, 43, 38],⟨areaIndex (0,4,7),false,(377491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[42, 8, 82, 15, 45, 26],⟨areaIndex (1,3,8),false,(129839/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,9, true⟩,[43, 9, 83, 16, 44, 73, 36],⟨areaIndex (1,8,9),false,(28747/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[43, 61, 81, 17, 13, 64, 55],⟨areaIndex (3,8,9),true,(113577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[17, 55, 79, 85, 84, 58, 53],⟨areaIndex (4,5,8),true,(119817/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(119817/1000000)⟩, ⟨areaIndex (3,8,9),true,(113577/1000000)⟩, ⟨areaIndex (1,8,9),false,(28747/40000)⟩,
   ⟨areaIndex (1,3,8),false,(129839/200000)⟩, ⟨areaIndex (0,4,7),false,(377491/500000)⟩, ⟨areaIndex (2,3,4),false,(27787/40000)⟩,
   ⟨areaIndex (2,4,5),false,(347307/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (3,5,7),true,(72193/250000)⟩, ⟨areaIndex (2,4,5),true,(12213/40000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[42, 1, 79, 86, 44, 36],⟨areaIndex (2,8,9),false,(588413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[5, 53, 81, 84, 16, 58, 56],⟨areaIndex (3,8,9),true,(117027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 58, 74, 76, 78, 68, 62],⟨areaIndex (2,7,9),true,(23929/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[5, 53, 74, 75, 17, 61, 60],⟨areaIndex (3,4,7),true,(15201/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 0, 68, 32, 95, 20],⟨areaIndex (0,2,7),true,(70889/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[10, 1, 69, 33, 50, 48],⟨areaIndex (0,4,7),false,(741761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 2, 70, 34, 75, 17],⟨areaIndex (2,5,7),true,(27963/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[12, 3, 71, 35, 12],⟨areaIndex (3,4,7),false,(247477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 4, 72, 36, 16, 67],⟨areaIndex (3,5,7),false,(157987/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 5, 73, 37, 15, 16],⟨areaIndex (4,5,7),false,(535877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[18, 37, 34, 22, 105, 104, 103],⟨areaIndex (0,1,8),true,(172067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[28, 67, 72, 39, 106, 105, 0],⟨areaIndex (0,1,7),true,(47103/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(47103/250000)⟩, ⟨areaIndex (0,1,8),true,(172067/1000000)⟩, ⟨areaIndex (4,5,7),false,(535877/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(157987/250000)⟩, ⟨areaIndex (3,4,7),false,(247477/500000)⟩, ⟨areaIndex (2,5,7),true,(27963/200000)⟩,
   ⟨areaIndex (0,4,7),false,(741761/1000000)⟩, ⟨areaIndex (0,2,7),true,(70889/500000)⟩, ⟨areaIndex (3,4,7),true,(15201/125000)⟩,
   ⟨areaIndex (2,7,9),true,(23929/200000)⟩, ⟨areaIndex (3,8,9),true,(117027/1000000)⟩, ⟨areaIndex (2,8,9),false,(588413/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[11, 62, 9, 73, 25, 70, 69],⟨areaIndex (3,4,7),true,(15821/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 64, 69, 40, 107, 106, 1],⟨areaIndex (0,1,8),true,(98481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 65, 70, 41, 105, 104, 9],⟨areaIndex (0,2,8),true,(94689/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 66, 71, 42, 84, 8],⟨areaIndex (2,5,8),true,(124869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[6, 67, 68, 16, 101, 10],⟨areaIndex (0,4,8),false,(1463/3125)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[7, 68, 69, 17, 24, 9],⟨areaIndex (3,4,8),false,(47033/125000)⟩⟩,
   .regular ⟨.polynomial 0,[67, 6, 92],⟨areaIndex (0,3,7),false,(599067/1000000)⟩⟩, .regular ⟨.polynomial 1,[68, 5, 105],⟨areaIndex (1,3,8),false,(590517/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[66, 5, 106],⟨areaIndex (2,3,8),false,(123393/200000)⟩⟩, .regular ⟨.polynomial 29,[6, 104, 84],⟨areaIndex (0,2,4),true,(187689/500000)⟩⟩,
   .regular ⟨.polynomial 30,[108, 101, 20],⟨areaIndex (0,3,9),true,(303027/1000000)⟩⟩, .regular ⟨.polynomial 31,[51, 87, 10],⟨areaIndex (2,3,4),true,(326289/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(326289/1000000)⟩, ⟨areaIndex (0,3,9),true,(303027/1000000)⟩, ⟨areaIndex (0,2,4),true,(187689/500000)⟩,
   ⟨areaIndex (2,3,8),false,(123393/200000)⟩, ⟨areaIndex (1,3,8),false,(590517/1000000)⟩, ⟨areaIndex (0,3,7),false,(599067/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(47033/125000)⟩, ⟨areaIndex (0,4,8),false,(1463/3125)⟩, ⟨areaIndex (2,5,8),true,(124869/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(94689/500000)⟩, ⟨areaIndex (0,1,8),true,(98481/500000)⟩, ⟨areaIndex (3,4,7),true,(15821/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[87, 8, 24],⟨areaIndex (2,4,5),true,(168843/500000)⟩⟩, .regular ⟨.polynomial 33,[86, 22, 75],⟨areaIndex (2,8,9),true,(61129/200000)⟩⟩,
   .regular ⟨.polynomial 34,[26, 78, 77],⟨areaIndex (4,5,7),true,(305817/1000000)⟩⟩, .regular ⟨.polynomial 6,[96, 91, 55, 2, 32],⟨areaIndex (2,5,7),true,(144787/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[118, 87, 113, 97, 34],⟨areaIndex (0,3,5),true,(105369/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 115, 80, 120, 90, 0, 10],⟨areaIndex (2,5,8),true,(36643/250000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 93, 81, 6, 57, 94, 36],⟨areaIndex (3,7,8),true,(24027/250000)⟩⟩, .regular ⟨.polynomial 37,[61, 82, 106, 92, 40, 0, 39],⟨areaIndex (1,7,8),true,(23287/250000)⟩⟩,
   .regular ⟨.polynomial 38,[118, 15, 14],⟨areaIndex (0,3,4),false,(11741/15625)⟩⟩, .regular ⟨.polynomial 39,[119, 113, 2],⟨areaIndex (0,3,7),true,(70527/250000)⟩⟩,
   .regular ⟨.polynomial 40,[108, 2, 3],⟨areaIndex (1,3,8),true,(17641/62500)⟩⟩, .regular ⟨.polynomial 23,[63, 96, 4],⟨areaIndex (2,3,8),true,(295829/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(295829/1000000)⟩, ⟨areaIndex (1,3,8),true,(17641/62500)⟩, ⟨areaIndex (0,3,7),true,(70527/250000)⟩,
   ⟨areaIndex (0,3,4),false,(11741/15625)⟩, ⟨areaIndex (1,7,8),true,(23287/250000)⟩, ⟨areaIndex (3,7,8),true,(24027/250000)⟩,
   ⟨areaIndex (2,5,8),true,(36643/250000)⟩, ⟨areaIndex (0,3,5),true,(105369/1000000)⟩, ⟨areaIndex (2,5,7),true,(144787/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(305817/1000000)⟩, ⟨areaIndex (2,8,9),true,(61129/200000)⟩, ⟨areaIndex (2,4,5),true,(168843/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[99, 6, 36],⟨areaIndex (2,4,5),true,(359389/1000000)⟩⟩, .regular ⟨.polynomial 28,[13],⟨areaIndex (2,4,5),false,(673711/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(640611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[88, 113, 5, 27, 87, 6],⟨areaIndex (0,4,7),false,(182329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[89, 114, 6, 28, 131, 70],⟨areaIndex (2,3,7),true,(107093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[90, 6, 127, 27, 12, 116],⟨areaIndex (3,5,8),true,(107081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[88, 6, 128, 27, 86, 78],⟨areaIndex (2,8,9),false,(145047/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[24, 12, 123, 129, 128, 102, 16],⟨areaIndex (4,5,8),true,(63019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[4, 96, 124, 127, 21, 101, 99],⟨areaIndex (3,8,9),true,(119781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[25, 14, 13, 119, 121, 111, 19],⟨areaIndex (2,7,9),true,(126489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 33, 110, 5, 137, 24],⟨areaIndex (0,2,7),true,(163503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[8, 34, 111, 6, 92, 14],⟨areaIndex (0,4,7),false,(715307/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(715307/1000000)⟩, ⟨areaIndex (0,2,7),true,(163503/1000000)⟩, ⟨areaIndex (2,7,9),true,(126489/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(119781/1000000)⟩, ⟨areaIndex (4,5,8),true,(63019/500000)⟩, ⟨areaIndex (2,8,9),false,(145047/250000)⟩,
   ⟨areaIndex (3,5,8),true,(107081/1000000)⟩, ⟨areaIndex (2,3,7),true,(107093/1000000)⟩, ⟨areaIndex (0,4,7),false,(182329/250000)⟩,
   ⟨areaIndex (2,3,4),false,(640611/1000000)⟩, ⟨areaIndex (2,4,5),false,(673711/1000000)⟩, ⟨areaIndex (2,4,5),true,(359389/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[9, 35, 112, 7, 9],⟨areaIndex (3,4,7),false,(220259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 36, 113, 8, 57, 108],⟨areaIndex (3,5,7),false,(121631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 37, 114, 9, 12, 57],⟨areaIndex (4,5,7),false,(507703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[30, 20, 112, 10, 146, 145, 37],⟨areaIndex (0,1,7),true,(201639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 102, 6, 113, 28, 110, 109],⟨areaIndex (3,4,7),true,(65197/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 104, 22, 11, 147, 146, 1],⟨areaIndex (0,1,8),true,(102017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 105, 23, 12, 145, 144, 7],⟨areaIndex (0,2,8),true,(197319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[4, 106, 107, 11, 140, 7],⟨areaIndex (0,4,8),false,(87243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 107, 108, 12, 63, 7],⟨areaIndex (3,4,8),false,(67037/200000)⟩⟩, .regular ⟨.polynomial 0,[106, 5, 131],⟨areaIndex (0,3,7),false,(7323/12500)⟩⟩,
   .regular ⟨.polynomial 1,[107, 4, 144],⟨areaIndex (1,3,8),false,(116689/200000)⟩⟩, .regular ⟨.polynomial 3,[105, 4, 145],⟨areaIndex (2,3,8),false,(9516/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(9516/15625)⟩, ⟨areaIndex (1,3,8),false,(116689/200000)⟩, ⟨areaIndex (0,3,7),false,(7323/12500)⟩,
   ⟨areaIndex (3,4,8),false,(67037/200000)⟩, ⟨areaIndex (0,4,8),false,(87243/200000)⟩, ⟨areaIndex (0,2,8),true,(197319/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(102017/500000)⟩, ⟨areaIndex (3,4,7),true,(65197/500000)⟩, ⟨areaIndex (0,1,7),true,(201639/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(507703/1000000)⟩, ⟨areaIndex (3,5,7),false,(121631/200000)⟩, ⟨areaIndex (3,4,7),false,(220259/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[5, 143, 123],⟨areaIndex (0,2,4),true,(383319/1000000)⟩⟩, .regular ⟨.polynomial 30,[147, 140, 16],⟨areaIndex (0,3,9),true,(305781/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 126, 9],⟨areaIndex (2,3,4),true,(330487/1000000)⟩⟩, .regular ⟨.polynomial 32,[126, 33, 19],⟨areaIndex (2,4,5),true,(36561/100000)⟩⟩,
   .regular ⟨.polynomial 33,[125, 18, 114],⟨areaIndex (2,8,9),true,(312489/1000000)⟩⟩, .regular ⟨.polynomial 41,[23, 34, 116],⟨areaIndex (3,5,7),true,(296189/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 118, 117],⟨areaIndex (4,5,7),true,(156019/500000)⟩⟩, .regular ⟨.polynomial 6,[136, 131, 26, 3, 28],⟨areaIndex (2,5,7),true,(16187/100000)⟩⟩,
   .regular ⟨.polynomial 35,[158, 127, 153, 137, 30],⟨areaIndex (0,3,5),true,(54319/500000)⟩⟩, .regular ⟨.polynomial 11,[1, 155, 120, 160, 130, 0, 11],⟨areaIndex (2,5,8),true,(19139/125000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 133, 121, 7, 28, 134, 32],⟨areaIndex (3,7,8),true,(12661/125000)⟩⟩, .regular ⟨.polynomial 37,[101, 122, 146, 132, 80, 0, 79],⟨areaIndex (1,7,8),true,(3/32)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(3/32)⟩, ⟨areaIndex (3,7,8),true,(12661/125000)⟩, ⟨areaIndex (2,5,8),true,(19139/125000)⟩,
   ⟨areaIndex (0,3,5),true,(54319/500000)⟩, ⟨areaIndex (2,5,7),true,(16187/100000)⟩, ⟨areaIndex (4,5,7),true,(156019/500000)⟩,
   ⟨areaIndex (3,5,7),true,(296189/1000000)⟩, ⟨areaIndex (2,8,9),true,(312489/1000000)⟩, ⟨areaIndex (2,4,5),true,(36561/100000)⟩,
   ⟨areaIndex (2,3,4),true,(330487/1000000)⟩, ⟨areaIndex (0,3,9),true,(305781/1000000)⟩, ⟨areaIndex (0,2,4),true,(383319/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[158, 16, 15],⟨areaIndex (0,3,4),false,(424/625)⟩⟩, .regular ⟨.polynomial 39,[159, 153, 2],⟨areaIndex (0,3,7),true,(35911/125000)⟩⟩,
   .regular ⟨.polynomial 40,[148, 2, 3],⟨areaIndex (1,3,8),true,(144019/500000)⟩⟩, .regular ⟨.polynomial 23,[34, 136, 4],⟨areaIndex (2,3,8),true,(301381/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[139, 6, 32],⟨areaIndex (2,4,5),true,(7443/20000)⟩⟩, .regular ⟨.polynomial 28,[14],⟨areaIndex (2,4,5),false,(669513/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(12557/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[128, 153, 5, 27, 127, 6],⟨areaIndex (0,4,7),false,(711329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[129, 154, 6, 28, 171, 110],⟨areaIndex (2,3,7),true,(53857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[130, 155, 7, 29, 171, 90, 89],⟨areaIndex (2,5,7),false,(29439/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[131, 7, 168, 28, 13, 157],⟨areaIndex (3,5,8),true,(54421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[129, 7, 169, 28, 127, 119],⟨areaIndex (2,8,9),false,(23137/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(23137/40000)⟩, ⟨areaIndex (3,5,8),true,(54421/500000)⟩, ⟨areaIndex (2,5,7),false,(29439/62500)⟩,
   ⟨areaIndex (2,3,7),true,(53857/500000)⟩, ⟨areaIndex (0,4,7),false,(711329/1000000)⟩, ⟨areaIndex (2,3,4),false,(12557/20000)⟩,
   ⟨areaIndex (2,4,5),false,(669513/1000000)⟩, ⟨areaIndex (2,4,5),true,(7443/20000)⟩, ⟨areaIndex (2,3,8),true,(301381/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(144019/500000)⟩, ⟨areaIndex (0,3,7),true,(35911/125000)⟩, ⟨areaIndex (0,3,4),false,(424/625)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[26, 13, 164, 170, 169, 143, 17],⟨areaIndex (4,5,8),true,(127771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[5, 137, 165, 168, 23, 142, 140],⟨areaIndex (3,8,9),true,(120819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[27, 15, 14, 160, 162, 152, 21],⟨areaIndex (2,7,9),true,(63993/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 34, 151, 6, 178, 26],⟨areaIndex (0,2,7),true,(2107/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[9, 35, 152, 7, 133, 15],⟨areaIndex (0,4,7),false,(700239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[10, 36, 153, 8, 10],⟨areaIndex (3,4,7),false,(6674/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 37, 154, 9, 98, 149],⟨areaIndex (3,5,7),false,(601091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 38, 155, 10, 13, 98],⟨areaIndex (4,5,7),false,(500807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[32, 21, 153, 11, 187, 186, 38],⟨areaIndex (0,1,7),true,(51103/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 143, 6, 154, 30, 151, 150],⟨areaIndex (3,4,7),true,(131183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 145, 23, 11, 188, 187, 1],⟨areaIndex (0,1,8),true,(206159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 146, 24, 12, 186, 185, 7],⟨areaIndex (0,2,8),true,(199667/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(199667/1000000)⟩, ⟨areaIndex (0,1,8),true,(206159/1000000)⟩, ⟨areaIndex (3,4,7),true,(131183/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(51103/250000)⟩, ⟨areaIndex (4,5,7),false,(500807/1000000)⟩, ⟨areaIndex (3,5,7),false,(601091/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(6674/15625)⟩, ⟨areaIndex (0,4,7),false,(700239/1000000)⟩, ⟨areaIndex (0,2,7),true,(2107/12500)⟩,
   ⟨areaIndex (2,7,9),true,(63993/500000)⟩, ⟨areaIndex (3,8,9),true,(120819/1000000)⟩, ⟨areaIndex (4,5,8),true,(127771/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[4, 147, 148, 11, 181, 7],⟨areaIndex (0,4,8),false,(4229/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 148, 149, 12, 104, 7],⟨areaIndex (3,4,8),false,(162661/500000)⟩⟩,
   .regular ⟨.polynomial 0,[147, 5, 172],⟨areaIndex (0,3,7),false,(583067/1000000)⟩⟩, .regular ⟨.polynomial 3,[145, 3, 185],⟨areaIndex (2,3,8),false,(151669/250000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 183, 163],⟨areaIndex (0,2,4),true,(385667/1000000)⟩⟩, .regular ⟨.polynomial 30,[187, 180, 15],⟨areaIndex (0,3,9),true,(306819/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 166, 8],⟨areaIndex (2,3,4),true,(331897/1000000)⟩⟩, .regular ⟨.polynomial 32,[166, 33, 18],⟨areaIndex (2,4,5),true,(373883/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 33, 155],⟨areaIndex (3,5,7),true,(30313/100000)⟩⟩, .regular ⟨.polynomial 34,[20, 157, 156],⟨areaIndex (4,5,7),true,(313771/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[175, 170, 25, 2, 27],⟨areaIndex (2,5,7),true,(166941/1000000)⟩⟩, .regular ⟨.polynomial 35,[197, 166, 192, 176, 29],⟨areaIndex (0,3,5),true,(109319/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(109319/1000000)⟩, ⟨areaIndex (2,5,7),true,(166941/1000000)⟩, ⟨areaIndex (4,5,7),true,(313771/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(30313/100000)⟩, ⟨areaIndex (2,4,5),true,(373883/1000000)⟩, ⟨areaIndex (2,3,4),true,(331897/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(306819/1000000)⟩, ⟨areaIndex (0,2,4),true,(385667/1000000)⟩, ⟨areaIndex (2,3,8),false,(151669/250000)⟩,
   ⟨areaIndex (0,3,7),false,(583067/1000000)⟩, ⟨areaIndex (3,4,8),false,(162661/500000)⟩, ⟨areaIndex (0,4,8),false,(4229/10000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 42,[27, 2, 172, 3, 26],⟨areaIndex (3,4,7),true,(131603/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 195, 160, 200, 170, 1, 10],⟨areaIndex (2,5,8),true,(154757/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 173, 161, 7, 27, 174, 32],⟨areaIndex (3,7,8),true,(3229/31250)⟩⟩, .regular ⟨.polynomial 37,[141, 162, 186, 172, 120, 0, 119],⟨areaIndex (1,7,8),true,(23497/250000)⟩⟩,
   .regular ⟨.polynomial 38,[198, 15, 14],⟨areaIndex (0,3,4),false,(327611/500000)⟩⟩, .regular ⟨.polynomial 39,[199, 193, 2],⟨areaIndex (0,3,7),true,(18083/62500)⟩⟩,
   .regular ⟨.polynomial 40,[188, 2, 3],⟨areaIndex (1,3,8),true,(72579/250000)⟩⟩, .regular ⟨.polynomial 22,[34, 179, 6],⟨areaIndex (2,3,4),true,(332317/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[179, 6, 31],⟨areaIndex (2,4,5),true,(46941/125000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(667683/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(78059/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[168, 193, 5, 26, 210, 149],⟨areaIndex (2,3,7),true,(53979/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(53979/500000)⟩, ⟨areaIndex (2,3,4),false,(78059/125000)⟩, ⟨areaIndex (2,4,5),false,(667683/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(46941/125000)⟩, ⟨areaIndex (2,3,4),true,(332317/1000000)⟩, ⟨areaIndex (1,3,8),true,(72579/250000)⟩,
   ⟨areaIndex (0,3,7),true,(18083/62500)⟩, ⟨areaIndex (0,3,4),false,(327611/500000)⟩, ⟨areaIndex (1,7,8),true,(23497/250000)⟩,
   ⟨areaIndex (3,7,8),true,(3229/31250)⟩, ⟨areaIndex (2,5,8),true,(154757/1000000)⟩, ⟨areaIndex (3,4,7),true,(131603/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[169, 194, 6, 27, 210, 129, 128],⟨areaIndex (2,5,7),false,(234339/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[170, 6, 207, 26, 13, 196],⟨areaIndex (3,5,8),true,(27337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[23, 11, 202, 208, 207, 181, 16],⟨areaIndex (4,5,8),true,(128213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[34, 175, 203, 206, 21, 180, 178],⟨areaIndex (3,8,9),true,(121397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 15, 188, 4, 215, 23],⟨areaIndex (0,2,7),true,(42507/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 16, 189, 5, 170, 12],⟨areaIndex (0,4,7),false,(695461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 17, 190, 6, 7],⟨areaIndex (3,4,7),false,(211757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 18, 191, 7, 135, 186],⟨areaIndex (3,5,7),false,(299523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 19, 192, 8, 10, 135],⟨areaIndex (4,5,7),false,(498391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[29, 18, 190, 9, 224, 223, 34],⟨areaIndex (0,1,7),true,(102633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 181, 19, 8, 224, 223, 0],⟨areaIndex (0,1,8),true,(51699/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 182, 20, 9, 222, 221, 6],⟨areaIndex (0,2,8),true,(200363/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(200363/1000000)⟩, ⟨areaIndex (0,1,8),true,(51699/250000)⟩, ⟨areaIndex (0,1,7),true,(102633/500000)⟩,
   ⟨areaIndex (4,5,7),false,(498391/1000000)⟩, ⟨areaIndex (3,5,7),false,(299523/500000)⟩, ⟨areaIndex (3,4,7),false,(211757/500000)⟩,
   ⟨areaIndex (0,4,7),false,(695461/1000000)⟩, ⟨areaIndex (0,2,7),true,(42507/250000)⟩, ⟨areaIndex (3,8,9),true,(121397/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(128213/1000000)⟩, ⟨areaIndex (3,5,8),true,(27337/250000)⟩, ⟨areaIndex (2,5,7),false,(234339/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[3, 183, 184, 9, 217, 6],⟨areaIndex (0,4,8),false,(418561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 184, 185, 10, 140, 6],⟨areaIndex (3,4,8),false,(161279/500000)⟩⟩,
   .regular ⟨.polynomial 0,[183, 4, 208],⟨areaIndex (0,3,7),false,(582213/1000000)⟩⟩, .regular ⟨.polynomial 3,[181, 3, 221],⟨areaIndex (2,3,8),false,(30299/50000)⟩⟩,
   .regular ⟨.polynomial 30,[222, 215, 12],⟨areaIndex (0,3,9),true,(307397/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 201, 28],⟨areaIndex (2,3,4),true,(332561/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[201, 28, 15],⟨areaIndex (2,4,5),true,(37597/100000)⟩⟩, .regular ⟨.polynomial 41,[17, 28, 190],⟨areaIndex (3,5,7),true,(76419/250000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 192, 191],⟨areaIndex (4,5,7),true,(314213/1000000)⟩⟩, .regular ⟨.polynomial 6,[210, 205, 21, 2, 22],⟨areaIndex (2,5,7),true,(168351/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[232, 201, 227, 211, 24],⟨areaIndex (0,3,5),true,(109619/1000000)⟩⟩, .regular ⟨.polynomial 42,[23, 2, 207, 3, 22],⟨areaIndex (3,4,7),true,(133033/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(133033/1000000)⟩, ⟨areaIndex (0,3,5),true,(109619/1000000)⟩, ⟨areaIndex (2,5,7),true,(168351/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(314213/1000000)⟩, ⟨areaIndex (3,5,7),true,(76419/250000)⟩, ⟨areaIndex (2,4,5),true,(37597/100000)⟩,
   ⟨areaIndex (2,3,4),true,(332561/1000000)⟩, ⟨areaIndex (0,3,9),true,(307397/1000000)⟩, ⟨areaIndex (2,3,8),false,(30299/50000)⟩,
   ⟨areaIndex (0,3,7),false,(582213/1000000)⟩, ⟨areaIndex (3,4,8),false,(161279/500000)⟩, ⟨areaIndex (0,4,8),false,(418561/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[2, 230, 195, 235, 205, 1, 9],⟨areaIndex (2,5,8),true,(155257/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 226, 204, 13, 6, 231, 153],⟨areaIndex (0,4,8),true,(46597/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 209, 197, 8, 24, 210, 28],⟨areaIndex (3,7,8),true,(104129/1000000)⟩⟩, .regular ⟨.polynomial 44,[238, 198, 4, 208, 237, 0, 155],⟨areaIndex (0,7,8),true,(23269/250000)⟩⟩,
   .regular ⟨.polynomial 37,[178, 199, 223, 209, 157, 1, 156],⟨areaIndex (1,7,8),true,(94081/1000000)⟩⟩, .regular ⟨.polynomial 19,[17, 3, 212],⟨areaIndex (0,2,4),true,(386557/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[236, 17, 16],⟨areaIndex (0,3,4),false,(648119/1000000)⟩⟩, .regular ⟨.polynomial 39,[237, 3, 4],⟨areaIndex (0,3,7),true,(58041/200000)⟩⟩,
   .regular ⟨.polynomial 40,[226, 3, 5],⟨areaIndex (1,3,8),true,(29121/100000)⟩⟩, .regular ⟨.polynomial 22,[33, 217, 9],⟨areaIndex (2,3,4),true,(333991/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[217, 9, 31],⟨areaIndex (2,4,5),true,(37647/100000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(666009/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(666009/1000000)⟩, ⟨areaIndex (2,4,5),true,(37647/100000)⟩, ⟨areaIndex (2,3,4),true,(333991/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(29121/100000)⟩, ⟨areaIndex (0,3,7),true,(58041/200000)⟩, ⟨areaIndex (0,3,4),false,(648119/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(386557/1000000)⟩, ⟨areaIndex (1,7,8),true,(94081/1000000)⟩, ⟨areaIndex (0,7,8),true,(23269/250000)⟩,
   ⟨areaIndex (3,7,8),true,(104129/1000000)⟩, ⟨areaIndex (0,4,8),true,(46597/500000)⟩, ⟨areaIndex (2,5,8),true,(155257/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(62353/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[206, 231, 5, 27, 248, 187],⟨areaIndex (2,3,7),true,(108063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[207, 232, 6, 28, 248, 167, 166],⟨areaIndex (2,5,7),false,(467669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[208, 6, 245, 28, 16, 234],⟨areaIndex (3,5,8),true,(54779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[25, 13, 12, 246, 245, 219, 19],⟨areaIndex (4,5,8),true,(25667/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[35, 213, 13, 15, 24, 218, 216],⟨areaIndex (3,8,9),true,(12167/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 18, 226, 4, 253, 12],⟨areaIndex (0,2,7),true,(21313/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 19, 227, 5, 208, 12],⟨areaIndex (0,4,7),false,(173493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 20, 228, 6, 7],⟨areaIndex (3,4,7),false,(422467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 21, 229, 7, 173, 224],⟨areaIndex (3,5,7),false,(149603/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 22, 230, 8, 10, 173],⟨areaIndex (4,5,7),false,(496889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[31, 20, 228, 9, 262, 261, 36],⟨areaIndex (0,1,7),true,(25691/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(25691/125000)⟩, ⟨areaIndex (4,5,7),false,(496889/1000000)⟩, ⟨areaIndex (3,5,7),false,(149603/250000)⟩,
   ⟨areaIndex (3,4,7),false,(422467/1000000)⟩, ⟨areaIndex (0,4,7),false,(173493/250000)⟩, ⟨areaIndex (0,2,7),true,(21313/125000)⟩,
   ⟨areaIndex (3,8,9),true,(12167/100000)⟩, ⟨areaIndex (4,5,8),true,(25667/200000)⟩, ⟨areaIndex (3,5,8),true,(54779/500000)⟩,
   ⟨areaIndex (2,5,7),false,(467669/1000000)⟩, ⟨areaIndex (2,3,7),true,(108063/1000000)⟩, ⟨areaIndex (2,3,4),false,(62353/100000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 219, 21, 8, 262, 261, 0],⟨areaIndex (0,1,8),true,(207003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 220, 22, 9, 260, 259, 6],⟨areaIndex (0,2,8),true,(200591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[3, 221, 222, 9, 255, 6],⟨areaIndex (0,4,8),false,(52099/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 222, 223, 10, 178, 6],⟨areaIndex (3,4,8),false,(160799/500000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 23],⟨areaIndex (0,1,3),true,(694007/1000000)⟩⟩, .regular ⟨.polynomial 0,[222, 5, 247],⟨areaIndex (0,3,7),false,(581951/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 28, 237],⟨areaIndex (0,2,4),true,(77357/200000)⟩⟩, .regular ⟨.polynomial 30,[261, 254, 13],⟨areaIndex (0,3,9),true,(30767/100000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 240, 32],⟨areaIndex (2,3,4),true,(20881/62500)⟩⟩, .regular ⟨.polynomial 32,[240, 32, 16],⟨areaIndex (2,4,5),true,(23537/62500)⟩⟩,
   .regular ⟨.polynomial 41,[18, 31, 229],⟨areaIndex (3,5,7),true,(306687/1000000)⟩⟩, .regular ⟨.polynomial 34,[18, 231, 230],⟨areaIndex (4,5,7),true,(62867/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(62867/200000)⟩, ⟨areaIndex (3,5,7),true,(306687/1000000)⟩, ⟨areaIndex (2,4,5),true,(23537/62500)⟩,
   ⟨areaIndex (2,3,4),true,(20881/62500)⟩, ⟨areaIndex (0,3,9),true,(30767/100000)⟩, ⟨areaIndex (0,2,4),true,(77357/200000)⟩,
   ⟨areaIndex (0,3,7),false,(581951/1000000)⟩, ⟨areaIndex (0,1,3),true,(694007/1000000)⟩, ⟨areaIndex (3,4,8),false,(160799/500000)⟩,
   ⟨areaIndex (0,4,8),false,(52099/125000)⟩, ⟨areaIndex (0,2,8),true,(200591/1000000)⟩, ⟨areaIndex (0,1,8),true,(207003/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 46,[189, 244, 258, 2, 21],⟨areaIndex (1,2,4),true,(4793/50000)⟩⟩, .regular ⟨.polynomial 6,[250, 245, 23, 3, 24],⟨areaIndex (2,5,7),true,(168777/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[272, 241, 267, 251, 26],⟨areaIndex (0,3,5),true,(54947/500000)⟩⟩, .regular ⟨.polynomial 42,[25, 3, 247, 4, 24],⟨areaIndex (3,4,7),true,(133619/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 270, 235, 275, 245, 1, 10],⟨areaIndex (2,5,8),true,(155439/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 266, 244, 15, 7, 271, 193],⟨areaIndex (0,4,8),true,(46719/500000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 250, 260, 11, 34, 5, 29],⟨areaIndex (0,1,7),true,(25727/125000)⟩⟩, .regular ⟨.polynomial 36,[8, 250, 238, 10, 27, 251, 31],⟨areaIndex (3,7,8),true,(4191/40000)⟩⟩,
   .regular ⟨.polynomial 44,[279, 239, 5, 249, 278, 0, 196],⟨areaIndex (0,7,8),true,(93171/1000000)⟩⟩, .regular ⟨.polynomial 37,[219, 240, 264, 250, 198, 1, 197],⟨areaIndex (1,7,8),true,(23539/250000)⟩⟩,
   .regular ⟨.polynomial 17,[239, 3, 264],⟨areaIndex (0,3,7),false,(581663/1000000)⟩⟩, .regular ⟨.polynomial 19,[21, 5, 254],⟨areaIndex (0,2,4),true,(387029/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(387029/1000000)⟩, ⟨areaIndex (0,3,7),false,(581663/1000000)⟩, ⟨areaIndex (1,7,8),true,(23539/250000)⟩,
   ⟨areaIndex (0,7,8),true,(93171/1000000)⟩, ⟨areaIndex (3,7,8),true,(4191/40000)⟩, ⟨areaIndex (0,1,7),true,(25727/125000)⟩,
   ⟨areaIndex (0,4,8),true,(46719/500000)⟩, ⟨areaIndex (2,5,8),true,(155439/1000000)⟩, ⟨areaIndex (3,4,7),true,(133619/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(54947/500000)⟩, ⟨areaIndex (2,5,7),true,(168777/1000000)⟩, ⟨areaIndex (1,2,4),true,(4793/50000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 38,[278, 21, 20],⟨areaIndex (0,3,4),false,(64539/100000)⟩⟩, .regular ⟨.polynomial 39,[279, 4, 5],⟨areaIndex (0,3,7),true,(145473/500000)⟩⟩,
   .regular ⟨.polynomial 40,[268, 4, 6],⟨areaIndex (1,3,8),true,(291931/1000000)⟩⟩, .regular ⟨.polynomial 22,[37, 259, 11],⟨areaIndex (2,3,4),true,(167341/500000)⟩⟩,
   .regular ⟨.polynomial 24,[259, 11, 35],⟨areaIndex (2,4,5),true,(188387/500000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(332659/500000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(311613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[248, 273, 5, 12, 290, 229],⟨areaIndex (2,3,7),true,(13519/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[249, 274, 6, 13, 290, 209, 208],⟨areaIndex (2,5,7),false,(466817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[250, 6, 287, 32, 18, 276],⟨areaIndex (3,5,8),true,(109739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[11, 14, 13, 288, 287, 261, 22],⟨areaIndex (4,5,8),true,(32097/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[39, 255, 14, 17, 27, 260, 258],⟨areaIndex (3,8,9),true,(15221/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(15221/125000)⟩, ⟨areaIndex (4,5,8),true,(32097/250000)⟩, ⟨areaIndex (3,5,8),true,(109739/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(466817/1000000)⟩, ⟨areaIndex (2,3,7),true,(13519/125000)⟩, ⟨areaIndex (2,3,4),false,(311613/500000)⟩,
   ⟨areaIndex (2,4,5),false,(332659/500000)⟩, ⟨areaIndex (2,4,5),true,(188387/500000)⟩, ⟨areaIndex (2,3,4),true,(167341/500000)⟩,
   ⟨areaIndex (1,3,8),true,(291931/1000000)⟩, ⟨areaIndex (0,3,7),true,(145473/500000)⟩, ⟨areaIndex (0,3,4),false,(64539/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 20, 268, 4, 295, 12],⟨areaIndex (0,2,7),true,(42681/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 21, 269, 5, 250, 12],⟨areaIndex (0,4,7),false,(173337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 22, 270, 6, 7],⟨areaIndex (3,4,7),false,(211037/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 23, 271, 7, 215, 266],⟨areaIndex (3,5,7),false,(598119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 24, 272, 8, 10, 215],⟨areaIndex (4,5,7),false,(496243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 260, 21, 7, 36, 302, 22],⟨areaIndex (0,1,8),true,(207147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 261, 22, 8, 301, 300, 5],⟨areaIndex (0,2,8),true,(50177/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 262, 263, 8, 296, 5],⟨areaIndex (0,4,8),false,(416041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 263, 264, 9, 219, 5],⟨areaIndex (3,4,8),false,(321221/1000000)⟩⟩, .regular ⟨.polynomial 45,[24, 23],⟨areaIndex (0,1,3),true,(694177/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 265],⟨areaIndex (1,3,5),true,(347003/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 29, 278],⟨areaIndex (0,2,4),true,(193573/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(193573/500000)⟩, ⟨areaIndex (1,3,5),true,(347003/500000)⟩, ⟨areaIndex (0,1,3),true,(694177/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(321221/1000000)⟩, ⟨areaIndex (0,4,8),false,(416041/1000000)⟩, ⟨areaIndex (0,2,8),true,(50177/250000)⟩,
   ⟨areaIndex (0,1,8),true,(207147/1000000)⟩, ⟨areaIndex (4,5,7),false,(496243/1000000)⟩, ⟨areaIndex (3,5,7),false,(598119/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(211037/500000)⟩, ⟨areaIndex (0,4,7),false,(173337/250000)⟩, ⟨areaIndex (0,2,7),true,(42681/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[302, 295, 12],⟨areaIndex (0,3,9),true,(38471/125000)⟩⟩, .regular ⟨.polynomial 31,[17, 281, 33],⟨areaIndex (2,3,4),true,(334771/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[281, 33, 15],⟨areaIndex (2,4,5),true,(376827/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 31, 270],⟨areaIndex (3,5,7),true,(153757/500000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 272, 271],⟨areaIndex (4,5,7),true,(78597/250000)⟩⟩, .regular ⟨.polynomial 46,[230, 285, 299, 2, 20],⟨areaIndex (1,2,4),true,(48041/500000)⟩⟩,
   .regular ⟨.polynomial 6,[291, 286, 22, 3, 23],⟨areaIndex (2,5,7),true,(84477/500000)⟩⟩, .regular ⟨.polynomial 8,[40, 28, 309, 8, 272],⟨areaIndex (3,5,8),true,(5487/50000)⟩⟩,
   .regular ⟨.polynomial 35,[314, 283, 309, 293, 26],⟨areaIndex (0,3,5),true,(110009/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 4, 289, 5, 24],⟨areaIndex (3,4,7),true,(1341/10000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 312, 277, 317, 287, 1, 35],⟨areaIndex (2,5,8),true,(155563/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 308, 286, 16, 8, 313, 235],⟨areaIndex (0,4,8),true,(11693/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(11693/125000)⟩, ⟨areaIndex (2,5,8),true,(155563/1000000)⟩, ⟨areaIndex (3,4,7),true,(1341/10000)⟩,
   ⟨areaIndex (0,3,5),true,(110009/1000000)⟩, ⟨areaIndex (3,5,8),true,(5487/50000)⟩, ⟨areaIndex (2,5,7),true,(84477/500000)⟩,
   ⟨areaIndex (1,2,4),true,(48041/500000)⟩, ⟨areaIndex (4,5,7),true,(78597/250000)⟩, ⟨areaIndex (3,5,7),true,(153757/500000)⟩,
   ⟨areaIndex (2,4,5),true,(376827/1000000)⟩, ⟨areaIndex (2,3,4),true,(334771/1000000)⟩, ⟨areaIndex (0,3,9),true,(38471/125000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 47,[14, 292, 302, 12, 34, 6, 29],⟨areaIndex (0,1,7),true,(206213/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 292, 280, 11, 5, 293, 31],⟨areaIndex (3,7,8),true,(657/6250)⟩⟩,
   .regular ⟨.polynomial 44,[321, 281, 5, 291, 320, 0, 238],⟨areaIndex (0,7,8),true,(46609/500000)⟩⟩, .regular ⟨.polynomial 37,[261, 282, 16, 292, 240, 1, 239],⟨areaIndex (1,7,8),true,(94197/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[281, 3, 306],⟨areaIndex (0,3,7),false,(290633/500000)⟩⟩, .regular ⟨.polynomial 19,[22, 5, 296],⟨areaIndex (0,2,4),true,(96813/250000)⟩⟩,
   .regular ⟨.polynomial 38,[320, 22, 21],⟨areaIndex (0,3,4),false,(322131/500000)⟩⟩, .regular ⟨.polynomial 39,[321, 4, 5],⟨areaIndex (0,3,7),true,(145669/500000)⟩⟩,
   .regular ⟨.polynomial 40,[310, 4, 6],⟨areaIndex (1,3,8),true,(292317/1000000)⟩⟩, .regular ⟨.polynomial 22,[37, 301, 11],⟨areaIndex (2,3,4),true,(83813/250000)⟩⟩,
   .regular ⟨.polynomial 24,[301, 11, 35],⟨areaIndex (2,4,5),true,(376951/1000000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(166187/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(166187/250000)⟩, ⟨areaIndex (2,4,5),true,(376951/1000000)⟩, ⟨areaIndex (2,3,4),true,(83813/250000)⟩,
   ⟨areaIndex (1,3,8),true,(292317/1000000)⟩, ⟨areaIndex (0,3,7),true,(145669/500000)⟩, ⟨areaIndex (0,3,4),false,(322131/500000)⟩,
   ⟨areaIndex (0,2,4),true,(96813/250000)⟩, ⟨areaIndex (0,3,7),false,(290633/500000)⟩, ⟨areaIndex (1,7,8),true,(94197/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(46609/500000)⟩, ⟨areaIndex (3,7,8),true,(657/6250)⟩, ⟨areaIndex (0,1,7),true,(206213/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(623049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[290, 315, 5, 12, 332, 271],⟨areaIndex (2,3,7),true,(108199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[291, 316, 6, 13, 332, 251, 250],⟨areaIndex (2,5,7),false,(233183/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[292, 6, 329, 33, 18, 28],⟨areaIndex (3,5,8),true,(54913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[11, 14, 13, 330, 329, 303, 23],⟨areaIndex (4,5,8),true,(128421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[39, 297, 14, 17, 28, 302, 300],⟨areaIndex (3,8,9),true,(121807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 20, 310, 4, 337, 12],⟨areaIndex (0,2,7),true,(4271/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 21, 311, 5, 292, 12],⟨areaIndex (0,4,7),false,(693059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 22, 312, 6, 7],⟨areaIndex (3,4,7),false,(8437/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 23, 313, 7, 257, 308],⟨areaIndex (3,5,7),false,(149489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 24, 314, 8, 10, 257],⟨areaIndex (4,5,7),false,(495759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 302, 21, 7, 37, 344, 22],⟨areaIndex (0,1,8),true,(103647/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(103647/500000)⟩, ⟨areaIndex (4,5,7),false,(495759/1000000)⟩, ⟨areaIndex (3,5,7),false,(149489/250000)⟩,
   ⟨areaIndex (3,4,7),false,(8437/20000)⟩, ⟨areaIndex (0,4,7),false,(693059/1000000)⟩, ⟨areaIndex (0,2,7),true,(4271/25000)⟩,
   ⟨areaIndex (3,8,9),true,(121807/1000000)⟩, ⟨areaIndex (4,5,8),true,(128421/1000000)⟩, ⟨areaIndex (3,5,8),true,(54913/500000)⟩,
   ⟨areaIndex (2,5,7),false,(233183/500000)⟩, ⟨areaIndex (2,3,7),true,(108199/1000000)⟩, ⟨areaIndex (2,3,4),false,(623049/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 303, 22, 8, 343, 342, 5],⟨areaIndex (0,2,8),true,(20077/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 304, 305, 8, 338, 5],⟨areaIndex (0,4,8),false,(41559/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 305, 306, 9, 261, 5],⟨areaIndex (3,4,8),false,(320983/1000000)⟩⟩, .regular ⟨.polynomial 45,[24, 23],⟨areaIndex (0,1,3),true,(138853/200000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 307],⟨areaIndex (1,3,5),true,(694047/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 29, 320],⟨areaIndex (0,2,4),true,(193657/500000)⟩⟩,
   .regular ⟨.polynomial 30,[344, 337, 12],⟨areaIndex (0,3,9),true,(307807/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 323, 33],⟨areaIndex (2,3,4),true,(335299/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[323, 33, 15],⟨areaIndex (2,4,5),true,(47123/125000)⟩⟩, .regular ⟨.polynomial 41,[17, 31, 312],⟨areaIndex (3,5,7),true,(153973/500000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 314, 313],⟨areaIndex (4,5,7),true,(314421/1000000)⟩⟩, .regular ⟨.polynomial 46,[272, 327, 341, 2, 20],⟨areaIndex (1,2,4),true,(48103/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(48103/500000)⟩, ⟨areaIndex (4,5,7),true,(314421/1000000)⟩, ⟨areaIndex (3,5,7),true,(153973/500000)⟩,
   ⟨areaIndex (2,4,5),true,(47123/125000)⟩, ⟨areaIndex (2,3,4),true,(335299/1000000)⟩, ⟨areaIndex (0,3,9),true,(307807/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(193657/500000)⟩, ⟨areaIndex (1,3,5),true,(694047/1000000)⟩, ⟨areaIndex (0,1,3),true,(138853/200000)⟩,
   ⟨areaIndex (3,4,8),false,(320983/1000000)⟩, ⟨areaIndex (0,4,8),false,(41559/100000)⟩, ⟨areaIndex (0,2,8),true,(20077/100000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 6,[333, 328, 22, 3, 23],⟨areaIndex (2,5,7),true,(169057/1000000)⟩⟩, .regular ⟨.polynomial 8,[40, 28, 351, 8, 314],⟨areaIndex (3,5,8),true,(109831/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[356, 325, 351, 335, 26],⟨areaIndex (0,3,5),true,(110103/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 4, 331, 5, 24],⟨areaIndex (3,4,7),true,(26871/200000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 354, 319, 359, 329, 1, 35],⟨areaIndex (2,5,8),true,(155701/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 350, 328, 16, 8, 355, 277],⟨areaIndex (0,4,8),true,(4681/50000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 334, 344, 12, 34, 6, 29],⟨areaIndex (0,1,7),true,(51607/250000)⟩⟩, .regular ⟨.polynomial 36,[9, 334, 322, 11, 5, 335, 31],⟨areaIndex (3,7,8),true,(105357/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[363, 323, 5, 333, 362, 0, 280],⟨areaIndex (0,7,8),true,(23313/250000)⟩⟩, .regular ⟨.polynomial 37,[303, 324, 16, 334, 282, 1, 281],⟨areaIndex (1,7,8),true,(23557/250000)⟩⟩,
   .regular ⟨.polynomial 17,[323, 3, 348],⟨areaIndex (0,3,7),false,(581051/1000000)⟩⟩, .regular ⟨.polynomial 19,[22, 5, 338],⟨areaIndex (0,2,4),true,(38739/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(38739/100000)⟩, ⟨areaIndex (0,3,7),false,(581051/1000000)⟩, ⟨areaIndex (1,7,8),true,(23557/250000)⟩,
   ⟨areaIndex (0,7,8),true,(23313/250000)⟩, ⟨areaIndex (3,7,8),true,(105357/1000000)⟩, ⟨areaIndex (0,1,7),true,(51607/250000)⟩,
   ⟨areaIndex (0,4,8),true,(4681/50000)⟩, ⟨areaIndex (2,5,8),true,(155701/1000000)⟩, ⟨areaIndex (3,4,7),true,(26871/200000)⟩,
   ⟨areaIndex (0,3,5),true,(110103/1000000)⟩, ⟨areaIndex (3,5,8),true,(109831/1000000)⟩, ⟨areaIndex (2,5,7),true,(169057/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 38,[362, 22, 21],⟨areaIndex (0,3,4),false,(643573/1000000)⟩⟩, .regular ⟨.polynomial 39,[363, 4, 5],⟨areaIndex (0,3,7),true,(291609/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[352, 4, 6],⟨areaIndex (1,3,8),true,(58517/200000)⟩⟩, .regular ⟨.polynomial 22,[37, 343, 11],⟨areaIndex (2,3,4),true,(167777/500000)⟩⟩,
   .regular ⟨.polynomial 24,[343, 11, 35],⟨areaIndex (2,4,5),true,(188561/500000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(332223/500000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(311439/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[332, 357, 5, 12, 374, 313],⟨areaIndex (2,3,7),true,(108231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[333, 358, 6, 13, 374, 293, 292],⟨areaIndex (2,5,7),false,(93211/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[334, 6, 371, 33, 18, 28],⟨areaIndex (3,5,8),true,(21979/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[11, 14, 13, 372, 371, 345, 23],⟨areaIndex (4,5,8),true,(128439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[39, 339, 14, 17, 28, 344, 342],⟨areaIndex (3,8,9),true,(3807/31250)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(3807/31250)⟩, ⟨areaIndex (4,5,8),true,(128439/1000000)⟩, ⟨areaIndex (3,5,8),true,(21979/200000)⟩,
   ⟨areaIndex (2,5,7),false,(93211/200000)⟩, ⟨areaIndex (2,3,7),true,(108231/1000000)⟩, ⟨areaIndex (2,3,4),false,(311439/500000)⟩,
   ⟨areaIndex (2,4,5),false,(332223/500000)⟩, ⟨areaIndex (2,4,5),true,(188561/500000)⟩, ⟨areaIndex (2,3,4),true,(167777/500000)⟩,
   ⟨areaIndex (1,3,8),true,(58517/200000)⟩, ⟨areaIndex (0,3,7),true,(291609/1000000)⟩, ⟨areaIndex (0,3,4),false,(643573/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 20, 352, 4, 379, 12],⟨areaIndex (0,2,7),true,(170931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 21, 353, 5, 334, 12],⟨areaIndex (0,4,7),false,(692859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 22, 354, 6, 298, 349],⟨areaIndex (3,5,7),false,(29891/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 342, 19, 5, 35, 384, 20],⟨areaIndex (0,1,8),true,(103693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 343, 20, 6, 383, 382, 3],⟨areaIndex (0,2,8),true,(10041/50000)⟩⟩, .regular ⟨.polynomial 45,[20, 19],⟨areaIndex (0,1,3),true,(69433/100000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 345],⟨areaIndex (1,3,5),true,(347039/500000)⟩⟩, .regular ⟨.polynomial 29,[2, 25, 358],⟨areaIndex (0,2,4),true,(4843/12500)⟩⟩,
   .regular ⟨.polynomial 30,[382, 375, 8],⟨areaIndex (0,3,9),true,(19239/62500)⟩⟩, .regular ⟨.polynomial 31,[13, 361, 29],⟨areaIndex (2,3,4),true,(167793/500000)⟩⟩,
   .regular ⟨.polynomial 32,[361, 29, 11],⟨areaIndex (2,4,5),true,(18857/50000)⟩⟩, .regular ⟨.polynomial 41,[13, 27, 350],⟨areaIndex (3,5,7),true,(77063/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(77063/250000)⟩, ⟨areaIndex (2,4,5),true,(18857/50000)⟩, ⟨areaIndex (2,3,4),true,(167793/500000)⟩,
   ⟨areaIndex (0,3,9),true,(19239/62500)⟩, ⟨areaIndex (0,2,4),true,(4843/12500)⟩, ⟨areaIndex (1,3,5),true,(347039/500000)⟩,
   ⟨areaIndex (0,1,3),true,(69433/100000)⟩, ⟨areaIndex (0,2,8),true,(10041/50000)⟩, ⟨areaIndex (0,1,8),true,(103693/500000)⟩,
   ⟨areaIndex (3,5,7),false,(29891/50000)⟩, ⟨areaIndex (0,4,7),false,(692859/1000000)⟩, ⟨areaIndex (0,2,7),true,(170931/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 34,[13, 352, 351],⟨areaIndex (4,5,7),true,(314439/1000000)⟩⟩, .regular ⟨.polynomial 46,[310, 365, 379, 2, 16],⟨areaIndex (1,2,4),true,(96301/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[371, 366, 18, 3, 19],⟨areaIndex (2,5,7),true,(3383/20000)⟩⟩, .regular ⟨.polynomial 8,[36, 24, 389, 8, 352],⟨areaIndex (3,5,8),true,(109899/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[394, 363, 389, 373, 22],⟨areaIndex (0,3,5),true,(110153/1000000)⟩⟩, .regular ⟨.polynomial 42,[21, 4, 369, 5, 20],⟨areaIndex (3,4,7),true,(33633/250000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 392, 357, 397, 367, 1, 31],⟨areaIndex (2,5,8),true,(155781/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 388, 366, 14, 8, 393, 315],⟨areaIndex (0,4,8),true,(93671/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 372, 382, 12, 30, 6, 25],⟨areaIndex (0,1,7),true,(1033/5000)⟩⟩, .regular ⟨.polynomial 36,[9, 372, 360, 11, 5, 373, 27],⟨areaIndex (3,7,8),true,(105497/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[401, 361, 5, 371, 400, 0, 318],⟨areaIndex (0,7,8),true,(93271/1000000)⟩⟩, .regular ⟨.polynomial 37,[341, 362, 16, 372, 320, 1, 319],⟨areaIndex (1,7,8),true,(11781/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(11781/125000)⟩, ⟨areaIndex (0,7,8),true,(93271/1000000)⟩, ⟨areaIndex (3,7,8),true,(105497/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(1033/5000)⟩, ⟨areaIndex (0,4,8),true,(93671/1000000)⟩, ⟨areaIndex (2,5,8),true,(155781/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(33633/250000)⟩, ⟨areaIndex (0,3,5),true,(110153/1000000)⟩, ⟨areaIndex (3,5,8),true,(109899/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(3383/20000)⟩, ⟨areaIndex (1,2,4),true,(96301/1000000)⟩, ⟨areaIndex (4,5,7),true,(314439/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 17,[361, 3, 386],⟨areaIndex (0,3,7),false,(580879/1000000)⟩⟩, .regular ⟨.polynomial 19,[20, 5, 376],⟨areaIndex (0,2,4),true,(387491/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[400, 3, 4],⟨areaIndex (0,3,7),true,(36471/125000)⟩⟩, .regular ⟨.polynomial 40,[389, 3, 5],⟨areaIndex (1,3,8),true,(58549/200000)⟩⟩,
   .regular ⟨.polynomial 22,[32, 380, 10],⟨areaIndex (2,3,4),true,(335763/1000000)⟩⟩, .regular ⟨.polynomial 24,[380, 10, 30],⟨areaIndex (2,4,5),true,(18861/50000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(664237/1000000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(31139/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[369, 394, 5, 11, 411, 350],⟨areaIndex (2,3,7),true,(433/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[370, 395, 6, 12, 411, 330, 329],⟨areaIndex (2,5,7),false,(29117/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[371, 6, 408, 30, 17, 27],⟨areaIndex (3,5,8),true,(21987/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[10, 13, 12, 409, 408, 382, 22],⟨areaIndex (4,5,8),true,(32113/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(32113/250000)⟩, ⟨areaIndex (3,5,8),true,(21987/200000)⟩, ⟨areaIndex (2,5,7),false,(29117/62500)⟩,
   ⟨areaIndex (2,3,7),true,(433/4000)⟩, ⟨areaIndex (2,3,4),false,(31139/50000)⟩, ⟨areaIndex (2,4,5),false,(664237/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(18861/50000)⟩, ⟨areaIndex (2,3,4),true,(335763/1000000)⟩, ⟨areaIndex (1,3,8),true,(58549/200000)⟩,
   ⟨areaIndex (0,3,7),true,(36471/125000)⟩, ⟨areaIndex (0,2,4),true,(387491/1000000)⟩, ⟨areaIndex (0,3,7),false,(580879/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[34, 376, 13, 16, 27, 381, 379],⟨areaIndex (3,8,9),true,(24367/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 19, 389, 4, 416, 11],⟨areaIndex (0,2,7),true,(170987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 20, 390, 5, 334, 385],⟨areaIndex (3,5,7),false,(29887/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 378, 17, 4, 33, 420, 18],⟨areaIndex (0,1,8),true,(207451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 379, 18, 5, 419, 418, 2],⟨areaIndex (0,2,8),true,(4017/20000)⟩⟩, .regular ⟨.polynomial 45,[18, 17],⟨areaIndex (0,1,3),true,(694369/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 381],⟨areaIndex (1,3,5),true,(347049/500000)⟩⟩, .regular ⟨.polynomial 1,[380, 3, 417],⟨areaIndex (1,3,8),false,(145007/250000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 24, 395],⟨areaIndex (0,2,4),true,(387521/1000000)⟩⟩, .regular ⟨.polynomial 30,[419, 412, 8],⟨areaIndex (0,3,9),true,(61567/200000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 398, 28],⟨areaIndex (2,3,4),true,(167891/500000)⟩⟩, .regular ⟨.polynomial 32,[398, 28, 11],⟨areaIndex (2,4,5),true,(377233/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(377233/1000000)⟩, ⟨areaIndex (2,3,4),true,(167891/500000)⟩, ⟨areaIndex (0,3,9),true,(61567/200000)⟩,
   ⟨areaIndex (0,2,4),true,(387521/1000000)⟩, ⟨areaIndex (1,3,8),false,(145007/250000)⟩, ⟨areaIndex (1,3,5),true,(347049/500000)⟩,
   ⟨areaIndex (0,1,3),true,(694369/1000000)⟩, ⟨areaIndex (0,2,8),true,(4017/20000)⟩, ⟨areaIndex (0,1,8),true,(207451/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(29887/50000)⟩, ⟨areaIndex (0,2,7),true,(170987/1000000)⟩, ⟨areaIndex (3,8,9),true,(24367/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 41,[13, 26, 387],⟨areaIndex (3,5,7),true,(19277/62500)⟩⟩, .regular ⟨.polynomial 34,[13, 389, 388],⟨areaIndex (4,5,7),true,(78613/250000)⟩⟩,
   .regular ⟨.polynomial 46,[347, 402, 416, 2, 16],⟨areaIndex (1,2,4),true,(48179/500000)⟩⟩, .regular ⟨.polynomial 6,[408, 403, 18, 3, 19],⟨areaIndex (2,5,7),true,(42301/250000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 24, 426, 9, 389],⟨areaIndex (3,5,8),true,(109937/1000000)⟩⟩, .regular ⟨.polynomial 35,[431, 400, 426, 410, 22],⟨areaIndex (0,3,5),true,(27547/250000)⟩⟩,
   .regular ⟨.polynomial 42,[21, 4, 406, 5, 20],⟨areaIndex (3,4,7),true,(33659/250000)⟩⟩, .regular ⟨.polynomial 11,[3, 429, 394, 434, 404, 1, 30],⟨areaIndex (2,5,8),true,(77921/500000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 408, 418, 11, 29, 5, 24],⟨areaIndex (0,1,7),true,(103351/500000)⟩⟩, .regular ⟨.polynomial 36,[8, 408, 396, 10, 4, 409, 26],⟨areaIndex (3,7,8),true,(26397/250000)⟩⟩,
   .regular ⟨.polynomial 44,[437, 397, 4, 407, 436, 0, 354],⟨areaIndex (0,7,8),true,(23321/250000)⟩⟩, .regular ⟨.polynomial 37,[377, 398, 16, 408, 356, 1, 355],⟨areaIndex (1,7,8),true,(4713/50000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(4713/50000)⟩, ⟨areaIndex (0,7,8),true,(23321/250000)⟩, ⟨areaIndex (3,7,8),true,(26397/250000)⟩,
   ⟨areaIndex (0,1,7),true,(103351/500000)⟩, ⟨areaIndex (2,5,8),true,(77921/500000)⟩, ⟨areaIndex (3,4,7),true,(33659/250000)⟩,
   ⟨areaIndex (0,3,5),true,(27547/250000)⟩, ⟨areaIndex (3,5,8),true,(109937/1000000)⟩, ⟨areaIndex (2,5,7),true,(42301/250000)⟩,
   ⟨areaIndex (1,2,4),true,(48179/500000)⟩, ⟨areaIndex (4,5,7),true,(78613/250000)⟩, ⟨areaIndex (3,5,7),true,(19277/62500)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 39,[434, 1, 2],⟨areaIndex (0,3,7),true,(9121/31250)⟩⟩, .regular ⟨.polynomial 40,[423, 1, 3],⟨areaIndex (1,3,8),true,(18303/62500)⟩⟩,
   .regular ⟨.polynomial 24,[413, 6, 26],⟨areaIndex (2,4,5),true,(188647/500000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,3,4),false,(311353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[401, 426, 3, 7, 443, 382],⟨areaIndex (2,3,7),true,(108263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[402, 3, 439, 25, 11, 22],⟨areaIndex (3,5,8),true,(54981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[22, 8, 6, 428, 447, 12, 435],⟨areaIndex (0,5,7),true,(95793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 12, 419, 2, 363, 414],⟨areaIndex (3,5,7),false,(597683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[0, 407, 10, 2, 386, 365, 434],⟨areaIndex (1,2,8),true,(4857/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(4857/50000)⟩, ⟨areaIndex (3,5,7),false,(597683/1000000)⟩, ⟨areaIndex (0,5,7),true,(95793/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(54981/500000)⟩, ⟨areaIndex (2,3,7),true,(108263/1000000)⟩, ⟨areaIndex (2,3,4),false,(311353/500000)⟩,
   ⟨areaIndex (2,4,5),true,(188647/500000)⟩, ⟨areaIndex (1,3,8),true,(18303/62500)⟩, ⟨areaIndex (0,3,7),true,(9121/31250)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(694369/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,3,7),true,(9121/31250)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(61567/200000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(95793/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(4857/50000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpmpStage0
