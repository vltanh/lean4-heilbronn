module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmppmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341553/500000)), ((21139/200000),(201211/500000)), ((475741/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((79249/250000),(880419/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((460289/1000000),(881851/1000000)), ((195639/1000000),(683183/1000000)), ((21133/200000),(634979/1000000)), ((2649/8000),(907/1000)), ((71/100),(1)), ((119863/1000000),(461543/1000000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(410998478481/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,5),false,(393939/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(955756087/1000000000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(880419/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(774889337403/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,3),false,(193301467817/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(58661634611/250000000000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(36730133803/100000000000)⟩, ⟨areaIndex (0,2,3),true,(175583661359/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (410998478481/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955756087/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868977828237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (880419/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (774889337403/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (193301467817/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (58661634611/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (36730133803/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (175583661359/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (3,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,3,5,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 4 7 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 8 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 9 1 2 3 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 9 1 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 9 3 4 5 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (4,7,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,5,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,8,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (4,8,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨9,2,4,5,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨9,2,4,7,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 1 2 4 5 7 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 1 3 4 5 7 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 3 0 4 5 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 4 7 0 2 5 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 7 1 2 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 4 8 0 2 3 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 4 9 0 1 3 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 4 9 1 2 3 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 9 1 3 5 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 5 7 1 2 4 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 7 9 0 2 4 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,2,3,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (2,3,4,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (2,4,7,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (1,4,9) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (2,3,5) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 0 2 1 4 5 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 0 2 4 7 8 9

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 0 7 2 3 4 5

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 0 8 2 4 5 7

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 0 8 2 4 5 9

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 1 3 0 4 8 9

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 2 3 1 4 5 9

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 2 7 0 3 4 5

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 3 7 0 1 4 9

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 3 7 0 4 5 9

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 3 7 0 4 8 9

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 4 7 0 1 2 9

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 4 7 0 2 3 5

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 4 8 0 2 5 9

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 5 9 0 1 2 3

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 5 9 1 3 4 7

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 7 8 0 2 4 9

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 7 8 1 2 3 5

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 7 8 1 2 4 9

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .six 7 9 1 2 4 8

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .affine (0,3,7,9)

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (0,4,7,9)

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .affine (0,5,7,9)

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .affine (2,3,5,7)

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .affine (2,3,5,9)

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (2,3,7,8)

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .affine (2,5,7,9)

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .fan (0,4,9) 7

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .plucker ⟨0,1,2,7,9⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause118 : Clause := [(relation118.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 21, 18],⟨areaIndex (3,4,8),false,(207939/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 19, 16],⟨areaIndex (5,8,9),false,(449997/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 38, 47, 40, 15],⟨areaIndex (1,2,5),true,(106453/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 27, 39, 34, 6],⟨areaIndex (1,3,4),true,(258363/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 33, 39, 34, 12],⟨areaIndex (3,5,7),true,(162431/1000000)⟩⟩, .regular ⟨.polynomial 5,[41, 24, 39, 26, 6],⟨areaIndex (1,3,8),true,(59893/250000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 23, 46, 32, 15],⟨areaIndex (2,4,5),true,(23629/62500)⟩⟩, .regular ⟨.polynomial 7,[50, 22, 46, 33, 16],⟨areaIndex (2,4,8),true,(145913/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 8, 30, 26, 32],⟨areaIndex (4,8,9),false,(145409/250000)⟩⟩, .regular ⟨.polynomial 9,[54, 33, 49, 45, 14],⟨areaIndex (0,3,5),true,(27691/125000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 28, 50, 31, 12],⟨areaIndex (0,5,8),true,(118163/1000000)⟩⟩, .regular ⟨.polynomial 11,[47, 29, 44, 32, 13],⟨areaIndex (1,5,8),true,(104471/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(104471/500000)⟩, ⟨areaIndex (0,5,8),true,(118163/1000000)⟩, ⟨areaIndex (0,3,5),true,(27691/125000)⟩,
   ⟨areaIndex (4,8,9),false,(145409/250000)⟩, ⟨areaIndex (2,4,8),true,(145913/1000000)⟩, ⟨areaIndex (2,4,5),true,(23629/62500)⟩,
   ⟨areaIndex (1,3,8),true,(59893/250000)⟩, ⟨areaIndex (3,5,7),true,(162431/1000000)⟩, ⟨areaIndex (1,3,4),true,(258363/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(106453/1000000)⟩, ⟨areaIndex (5,8,9),false,(449997/1000000)⟩, ⟨areaIndex (3,4,8),false,(207939/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[42, 30, 5, 33, 14],⟨areaIndex (2,5,8),true,(232329/1000000)⟩⟩, .regular ⟨.polynomial 13,[34, 28, 32, 31, 11],⟨areaIndex (3,4,8),true,(2883/25000)⟩⟩,
   .regular ⟨.polynomial 13,[35, 29, 33, 32, 13],⟨areaIndex (5,8,9),true,(249563/1000000)⟩⟩, .regular ⟨.polynomial 14,[52, 32, 47, 41, 19],⟨areaIndex (2,5,9),true,(14961/100000)⟩⟩,
   .regular ⟨.polynomial 15,[33, 30, 32, 1, 7],⟨areaIndex (5,7,9),true,(150869/1000000)⟩⟩, .regular ⟨.polynomial 16,[31, 13, 32, 52, 33, 11, 23],⟨areaIndex (4,7,8),true,(102643/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[65, 36, 54, 57, 63, 4, 30],⟨areaIndex (1,4,8),true,(1179/12500)⟩⟩, .regular ⟨.polynomial 18,[57, 2, 48, 51, 54, 3, 20],⟨areaIndex (1,2,7),true,(95599/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[58, 3, 56, 45, 17, 40, 23],⟨areaIndex (1,7,9),true,(28343/250000)⟩⟩, .regular ⟨.polynomial 20,[45, 35, 39, 41, 42, 37, 20],⟨areaIndex (5,7,9),true,(207969/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[61, 11, 40],⟨areaIndex (0,4,5),true,(304163/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 58, 52],⟨areaIndex (1,2,3),true,(281599/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(281599/1000000)⟩, ⟨areaIndex (0,4,5),true,(304163/1000000)⟩, ⟨areaIndex (5,7,9),true,(207969/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(28343/250000)⟩, ⟨areaIndex (1,2,7),true,(95599/1000000)⟩, ⟨areaIndex (1,4,8),true,(1179/12500)⟩,
   ⟨areaIndex (4,7,8),true,(102643/1000000)⟩, ⟨areaIndex (5,7,9),true,(150869/1000000)⟩, ⟨areaIndex (2,5,9),true,(14961/100000)⟩,
   ⟨areaIndex (5,8,9),true,(249563/1000000)⟩, ⟨areaIndex (3,4,8),true,(2883/25000)⟩, ⟨areaIndex (2,5,8),true,(232329/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[5, 12, 42],⟨areaIndex (1,4,5),true,(198131/500000)⟩⟩, .regular ⟨.polynomial 24,[17, 12, 43],⟨areaIndex (2,4,5),true,(235621/500000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 47, 44],⟨areaIndex (3,4,5),true,(7533/25000)⟩⟩, .regular ⟨.polynomial 25,[29, 13, 48],⟨areaIndex (4,5,8),false,(185619/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 48, 6],⟨areaIndex (3,5,9),true,(2317/5000)⟩⟩, .regular ⟨.polynomial 27,[11, 45, 43],⟨areaIndex (4,8,9),true,(288643/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (1,2,5),true,(281599/1000000)⟩⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (0,2,5),true,(304163/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (2,3,5),false,(17467/25000)⟩⟩, .regular ⟨.polynomial 31,[64],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(264379/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[45, 53, 24, 74, 79, 66, 65],⟨areaIndex (2,3,8),true,(163457/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(163457/500000)⟩, ⟨areaIndex (2,3,4),false,(264379/500000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(17467/25000)⟩, ⟨areaIndex (0,2,5),true,(304163/1000000)⟩, ⟨areaIndex (1,2,5),true,(281599/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(288643/1000000)⟩, ⟨areaIndex (3,5,9),true,(2317/5000)⟩, ⟨areaIndex (4,5,8),false,(185619/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(7533/25000)⟩, ⟨areaIndex (2,4,5),true,(235621/500000)⟩, ⟨areaIndex (1,4,5),true,(198131/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[46, 54, 25, 75, 77, 59, 31],⟨areaIndex (3,7,8),true,(25333/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,5, false⟩,[43, 57, 16, 72, 12, 10, 54],⟨areaIndex (4,5,7),true,(365741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[44, 58, 17, 73, 19, 24, 8],⟨areaIndex (4,7,8),true,(61687/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,5,8, true⟩,[45, 59, 18, 74, 27, 60, 24],⟨areaIndex (5,7,8),true,(129001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 63, 67, 69, 9, 76, 15],⟨areaIndex (1,5,7),true,(179417/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 64, 68, 70, 71, 15],⟨areaIndex (2,5,7),true,(4737/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 37, 0, 71, 90, 89, 87],⟨areaIndex (0,1,7),true,(114221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[10, 38, 1, 72, 10],⟨areaIndex (2,5,7),false,(443249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[11, 39, 2, 73, 75, 17],⟨areaIndex (3,4,7),true,(10497/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 63, 32, 37, 13, 22],⟨areaIndex (0,5,8),true,(34311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[48, 64, 67, 32, 90, 89, 14],⟨areaIndex (0,2,8),true,(66033/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[49, 65, 68, 33, 83, 22],⟨areaIndex (1,5,8),true,(1893/8000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(1893/8000)⟩, ⟨areaIndex (0,2,8),true,(66033/200000)⟩, ⟨areaIndex (0,5,8),true,(34311/250000)⟩,
   ⟨areaIndex (3,4,7),true,(10497/100000)⟩, ⟨areaIndex (2,5,7),false,(443249/1000000)⟩, ⟨areaIndex (0,1,7),true,(114221/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(4737/25000)⟩, ⟨areaIndex (1,5,7),true,(179417/500000)⟩, ⟨areaIndex (5,7,8),true,(129001/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(61687/500000)⟩, ⟨areaIndex (4,5,7),true,(365741/1000000)⟩, ⟨areaIndex (3,7,8),true,(25333/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[50, 66, 69, 34, 79, 14],⟨areaIndex (2,4,8),false,(39339/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[51, 67, 70, 35, 79, 23],⟨areaIndex (2,5,8),true,(127163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[52, 68, 71, 36, 78, 76, 34],⟨areaIndex (2,8,9),true,(76741/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[53, 69, 72, 37, 73, 51],⟨areaIndex (4,8,9),false,(411933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[54, 70, 73, 38, 23, 69],⟨areaIndex (5,8,9),true,(54647/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[54, 31, 73, 48, 29, 22, 90],⟨areaIndex (1,2,7),true,(162723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[54, 1, 24, 72, 27, 76],⟨areaIndex (3,4,8),true,(11633/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[55, 2, 25, 73, 55],⟨areaIndex (5,8,9),false,(220177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[4, 70, 72, 17, 99, 9, 98],⟨areaIndex (0,2,7),true,(208471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,4, false⟩,[5, 71, 73, 18, 96, 66],⟨areaIndex (0,4,7),false,(461733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,9, false⟩,[6, 72, 74, 19, 84, 7],⟨areaIndex (2,7,9),true,(97639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,5, true⟩,[7, 73, 75, 20, 31, 59],⟨areaIndex (4,5,7),false,(123187/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(123187/250000)⟩, ⟨areaIndex (2,7,9),true,(97639/1000000)⟩, ⟨areaIndex (0,4,7),false,(461733/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(208471/1000000)⟩, ⟨areaIndex (5,8,9),false,(220177/500000)⟩, ⟨areaIndex (3,4,8),true,(11633/100000)⟩,
   ⟨areaIndex (1,2,7),true,(162723/1000000)⟩, ⟨areaIndex (5,8,9),true,(54647/200000)⟩, ⟨areaIndex (4,8,9),false,(411933/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(76741/500000)⟩, ⟨areaIndex (2,5,8),true,(127163/500000)⟩, ⟨areaIndex (2,4,8),false,(39339/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[8, 74, 76, 21, 77, 7],⟨areaIndex (5,7,9),true,(218367/1000000)⟩⟩, .regular ⟨.polynomial 32,[21, 75],⟨areaIndex (4,5,9),true,(728851/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 103, 91],⟨areaIndex (0,2,3),true,(394471/1000000)⟩⟩, .regular ⟨.polynomial 34,[102, 17, 81],⟨areaIndex (0,4,5),true,(80811/250000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 99, 93],⟨areaIndex (1,2,3),true,(348723/1000000)⟩⟩, .regular ⟨.polynomial 36,[46, 17, 83],⟨areaIndex (1,4,5),true,(84789/200000)⟩⟩,
   .regular ⟨.polynomial 37,[95, 93, 21],⟨areaIndex (2,3,4),true,(29097/100000)⟩⟩, .regular ⟨.polynomial 38,[59, 17, 85],⟨areaIndex (2,4,5),true,(493239/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[95, 9, 84],⟨areaIndex (2,4,9),true,(283639/1000000)⟩⟩, .regular ⟨.polynomial 0,[14, 90, 87],⟨areaIndex (3,4,5),true,(30233/100000)⟩⟩,
   .regular ⟨.polynomial 40,[65, 90, 9],⟨areaIndex (3,5,9),true,(236899/500000)⟩⟩, .regular ⟨.polynomial 41,[34, 91, 85],⟨areaIndex (3,8,9),true,(71833/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(71833/250000)⟩, ⟨areaIndex (3,5,9),true,(236899/500000)⟩, ⟨areaIndex (3,4,5),true,(30233/100000)⟩,
   ⟨areaIndex (2,4,9),true,(283639/1000000)⟩, ⟨areaIndex (2,4,5),true,(493239/1000000)⟩, ⟨areaIndex (2,3,4),true,(29097/100000)⟩,
   ⟨areaIndex (1,4,5),true,(84789/200000)⟩, ⟨areaIndex (1,2,3),true,(348723/1000000)⟩, ⟨areaIndex (0,4,5),true,(80811/250000)⟩,
   ⟨areaIndex (0,2,3),true,(394471/1000000)⟩, ⟨areaIndex (4,5,9),true,(728851/1000000)⟩, ⟨areaIndex (5,7,9),true,(218367/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[33, 88, 86],⟨areaIndex (4,8,9),true,(154687/500000)⟩⟩, .regular ⟨.polynomial 43,[10, 5, 41, 6, 40],⟨areaIndex (0,2,4),true,(8103/20000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 6, 43, 7, 41],⟨areaIndex (1,2,4),true,(363457/1000000)⟩⟩, .regular ⟨.polynomial 45,[44, 6, 112, 7, 82],⟨areaIndex (2,5,9),true,(32413/200000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 6, 112, 9, 43],⟨areaIndex (1,3,4),true,(12603/31250)⟩⟩, .regular ⟨.polynomial 46,[12, 98, 113, 41, 44],⟨areaIndex (1,3,8),true,(65999/200000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 5, 117, 9, 87],⟨areaIndex (2,4,8),true,(172383/1000000)⟩⟩, .regular ⟨.polynomial 47,[83, 45, 13, 10, 17],⟨areaIndex (1,2,4),false,(173659/250000)⟩⟩,
   .regular ⟨.polynomial 48,[48, 18, 16, 4, 46],⟨areaIndex (0,5,9),true,(380133/1000000)⟩⟩, .regular ⟨.polynomial 49,[50, 19, 15, 5, 47],⟨areaIndex (1,5,9),true,(189979/500000)⟩⟩,
   .regular ⟨.polynomial 11,[118, 100, 16, 103, 84],⟨areaIndex (1,5,8),true,(6079/25000)⟩⟩, .regular ⟨.polynomial 12,[113, 101, 15, 104, 85],⟨areaIndex (2,5,8),true,(259519/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(259519/1000000)⟩, ⟨areaIndex (1,5,8),true,(6079/25000)⟩, ⟨areaIndex (1,5,9),true,(189979/500000)⟩,
   ⟨areaIndex (0,5,9),true,(380133/1000000)⟩, ⟨areaIndex (1,2,4),false,(173659/250000)⟩, ⟨areaIndex (2,4,8),true,(172383/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(65999/200000)⟩, ⟨areaIndex (1,3,4),true,(12603/31250)⟩, ⟨areaIndex (2,5,9),true,(32413/200000)⟩,
   ⟨areaIndex (1,2,4),true,(363457/1000000)⟩, ⟨areaIndex (0,2,4),true,(8103/20000)⟩, ⟨areaIndex (4,8,9),true,(154687/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[105, 22, 13, 102, 86],⟨areaIndex (5,8,9),true,(283917/1000000)⟩⟩, .regular ⟨.polynomial 51,[114, 47, 112, 80, 41],⟨areaIndex (3,4,7),true,(55409/500000)⟩⟩,
   .regular ⟨.polynomial 52,[39, 104, 125, 2, 37],⟨areaIndex (0,5,8),true,(10891/62500)⟩⟩, .regular ⟨.polynomial 13,[108, 14, 15, 105, 31],⟨areaIndex (3,4,8),true,(6301/50000)⟩⟩,
   .regular ⟨.polynomial 14,[125, 26, 6, 19, 92],⟨areaIndex (2,5,9),true,(202023/1000000)⟩⟩, .regular ⟨.polynomial 53,[20, 4, 0, 16, 89],⟨areaIndex (2,8,9),true,(174003/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 104, 0, 106, 38],⟨areaIndex (2,7,9),true,(103319/1000000)⟩⟩, .regular ⟨.polynomial 15,[29, 105, 107, 6, 39],⟨areaIndex (5,7,9),true,(228647/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[54, 129, 0, 17, 108, 61, 92],⟨areaIndex (1,2,7),true,(87169/500000)⟩⟩, .regular ⟨.polynomial 56,[1, 16, 109, 129, 31, 128, 33],⟨areaIndex (1,3,9),true,(219543/500000)⟩⟩,
   .regular ⟨.polynomial 16,[108, 17, 21, 129, 110, 16, 100],⟨areaIndex (4,7,8),true,(551/4000)⟩⟩, .regular ⟨.polynomial 57,[31, 123, 33, 32, 14, 28, 62],⟨areaIndex (0,4,9),true,(15321/25000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(15321/25000)⟩, ⟨areaIndex (4,7,8),true,(551/4000)⟩, ⟨areaIndex (1,3,9),true,(219543/500000)⟩,
   ⟨areaIndex (1,2,7),true,(87169/500000)⟩, ⟨areaIndex (5,7,9),true,(228647/1000000)⟩, ⟨areaIndex (2,7,9),true,(103319/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(174003/1000000)⟩, ⟨areaIndex (2,5,9),true,(202023/1000000)⟩, ⟨areaIndex (3,4,8),true,(6301/50000)⟩,
   ⟨areaIndex (0,5,8),true,(10891/62500)⟩, ⟨areaIndex (3,4,7),true,(55409/500000)⟩, ⟨areaIndex (5,8,9),true,(283917/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[64, 112, 15, 123, 138, 58, 38],⟨areaIndex (2,5,9),true,(211493/1000000)⟩⟩, .regular ⟨.polynomial 59,[32, 59, 133, 124, 66, 11, 64],⟨areaIndex (1,4,7),true,(307883/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[145, 116, 134, 137, 143, 10, 110],⟨areaIndex (1,4,8),true,(1909/20000)⟩⟩, .regular ⟨.polynomial 60,[36, 117, 129, 138, 67, 11, 50],⟨areaIndex (0,3,5),true,(417461/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[147, 116, 135, 4, 57, 122, 104],⟨areaIndex (0,3,7),true,(96139/1000000)⟩⟩, .regular ⟨.polynomial 62,[68, 105, 137, 32, 70, 123, 39],⟨areaIndex (1,2,3),false,(561221/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[37, 40, 138, 33, 71, 124, 69],⟨areaIndex (1,4,9),true,(647303/1000000)⟩⟩, .regular ⟨.polynomial 63,[139, 119, 62, 125, 138, 41, 107],⟨areaIndex (3,5,7),true,(45317/250000)⟩⟩,
   .regular ⟨.polynomial 64,[29, 12, 35, 63, 141, 66, 108],⟨areaIndex (2,5,7),true,(251901/1000000)⟩⟩, .regular ⟨.polynomial 65,[31, 119, 144, 14, 58, 121, 56],⟨areaIndex (0,7,9),true,(247823/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[41, 14, 142, 15, 75, 126, 73],⟨areaIndex (1,7,9),true,(241227/1000000)⟩⟩, .regular ⟨.polynomial 66,[50, 6, 136],⟨areaIndex (0,2,3),true,(39761/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(39761/100000)⟩, ⟨areaIndex (1,7,9),true,(241227/1000000)⟩, ⟨areaIndex (0,7,9),true,(247823/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(251901/1000000)⟩, ⟨areaIndex (3,5,7),true,(45317/250000)⟩, ⟨areaIndex (1,4,9),true,(647303/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(561221/1000000)⟩, ⟨areaIndex (0,3,7),true,(96139/1000000)⟩, ⟨areaIndex (0,3,5),true,(417461/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(1909/20000)⟩, ⟨areaIndex (1,4,7),true,(307883/1000000)⟩, ⟨areaIndex (2,5,9),true,(211493/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[147, 21, 126],⟨areaIndex (0,4,5),true,(5629/15625)⟩⟩, .regular ⟨.polynomial 22,[16, 144, 138],⟨areaIndex (1,2,3),true,(180169/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 27, 128],⟨areaIndex (1,4,5),true,(43161/100000)⟩⟩, .regular ⟨.polynomial 67,[140, 138, 25],⟨areaIndex (2,3,4),true,(148409/500000)⟩⟩,
   .regular ⟨.polynomial 24,[33, 28, 130],⟨areaIndex (2,4,5),true,(262451/500000)⟩⟩, .regular ⟨.polynomial 68,[140, 22, 129],⟨areaIndex (2,4,9),true,(289319/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[26, 135, 132],⟨areaIndex (3,4,5),true,(15601/50000)⟩⟩, .regular ⟨.polynomial 26,[11, 135, 23],⟨areaIndex (3,5,9),true,(100583/200000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 132, 130],⟨areaIndex (4,8,9),true,(259/800)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (1,2,5),true,(180169/500000)⟩⟩,
   .regular ⟨.polynomial 29,[9],⟨areaIndex (0,2,5),true,(5629/15625)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,5),false,(34399/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(34399/50000)⟩, ⟨areaIndex (0,2,5),true,(5629/15625)⟩, ⟨areaIndex (1,2,5),true,(180169/500000)⟩,
   ⟨areaIndex (4,8,9),true,(259/800)⟩, ⟨areaIndex (3,5,9),true,(100583/200000)⟩, ⟨areaIndex (3,4,5),true,(15601/50000)⟩,
   ⟨areaIndex (2,4,9),true,(289319/1000000)⟩, ⟨areaIndex (2,4,5),true,(262451/500000)⟩, ⟨areaIndex (2,3,4),true,(148409/500000)⟩,
   ⟨areaIndex (1,4,5),true,(43161/100000)⟩, ⟨areaIndex (1,2,3),true,(180169/500000)⟩, ⟨areaIndex (0,4,5),true,(5629/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[8],⟨areaIndex (2,4,5),false,(351591/500000)⟩⟩, .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(237549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[133, 142, 16, 21, 170, 12, 159],⟨areaIndex (1,2,7),true,(11073/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[133, 141, 36, 162, 15, 11, 153],⟨areaIndex (2,3,8),true,(346029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[22, 153, 159, 1, 47, 12],⟨areaIndex (3,4,7),true,(23203/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[23, 154, 160, 2, 161, 155],⟨areaIndex (3,5,7),true,(10043/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[24, 155, 161, 3, 43, 42, 147],⟨areaIndex (5,7,8),true,(36369/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,5, false⟩,[133, 147, 20, 162, 16, 12, 65],⟨areaIndex (4,5,7),true,(47861/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 3, 155, 157, 9, 28, 19],⟨areaIndex (0,5,7),true,(371453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 4, 156, 158, 11, 165, 18],⟨areaIndex (1,5,7),true,(422389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 4, 25, 159, 178, 177, 175],⟨areaIndex (0,1,7),true,(121651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[11, 5, 26, 160, 11],⟨areaIndex (2,5,7),false,(9853/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(9853/25000)⟩, ⟨areaIndex (0,1,7),true,(121651/1000000)⟩, ⟨areaIndex (1,5,7),true,(422389/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(371453/1000000)⟩, ⟨areaIndex (4,5,7),true,(47861/125000)⟩, ⟨areaIndex (5,7,8),true,(36369/250000)⟩,
   ⟨areaIndex (3,5,7),true,(10043/50000)⟩, ⟨areaIndex (3,4,7),true,(23203/200000)⟩, ⟨areaIndex (2,3,8),true,(346029/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(11073/62500)⟩, ⟨areaIndex (2,3,4),false,(237549/500000)⟩, ⟨areaIndex (2,4,5),false,(351591/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[12, 6, 27, 161, 20, 17],⟨areaIndex (3,4,7),true,(32209/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,8, false⟩,[13, 7, 28, 162, 9, 154],⟨areaIndex (3,7,8),true,(28399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[14, 8, 29, 163, 162, 18],⟨areaIndex (3,7,9),true,(19027/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[137, 153, 156, 47, 27, 61, 16],⟨areaIndex (0,2,8),true,(47459/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[138, 154, 157, 48, 36, 27],⟨areaIndex (0,5,8),true,(183601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[139, 155, 158, 49, 27, 62, 19],⟨areaIndex (1,2,8),true,(180537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[140, 156, 159, 50, 174, 27],⟨areaIndex (1,5,8),true,(24497/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[141, 157, 160, 51, 45, 36, 57],⟨areaIndex (1,8,9),true,(45703/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[142, 158, 161, 52, 28, 19],⟨areaIndex (2,4,8),false,(3011/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[143, 159, 162, 53, 171, 28],⟨areaIndex (2,5,8),true,(133497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[144, 160, 163, 54, 26, 80],⟨areaIndex (5,8,9),true,(290791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[83, 16, 48, 161, 29, 46, 52],⟨areaIndex (2,8,9),true,(188473/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(188473/1000000)⟩, ⟨areaIndex (5,8,9),true,(290791/1000000)⟩, ⟨areaIndex (2,5,8),true,(133497/500000)⟩,
   ⟨areaIndex (2,4,8),false,(3011/10000)⟩, ⟨areaIndex (1,8,9),true,(45703/100000)⟩, ⟨areaIndex (1,5,8),true,(24497/100000)⟩,
   ⟨areaIndex (1,2,8),true,(180537/500000)⟩, ⟨areaIndex (0,5,8),true,(183601/1000000)⟩, ⟨areaIndex (0,2,8),true,(47459/125000)⟩,
   ⟨areaIndex (3,7,9),true,(19027/200000)⟩, ⟨areaIndex (3,7,8),true,(28399/250000)⟩, ⟨areaIndex (3,4,7),true,(32209/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[144, 52, 160, 16, 144],⟨areaIndex (5,7,9),false,(346109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[145, 2, 28, 163, 30, 167],⟨areaIndex (3,4,8),true,(133413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[146, 3, 29, 164, 146],⟨areaIndex (5,8,9),false,(405247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[95, 161, 163, 52, 73, 11, 189],⟨areaIndex (0,2,7),true,(7131/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[96, 162, 164, 53, 73, 10, 185],⟨areaIndex (1,2,7),true,(214581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,4, false⟩,[97, 163, 165, 54, 50, 153],⟨areaIndex (1,4,7),false,(22753/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,9, false⟩,[98, 164, 166, 55, 47, 10],⟨areaIndex (1,7,9),true,(249319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[99, 165, 167, 56, 38, 9, 54],⟨areaIndex (2,5,7),true,(294779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,9, false⟩,[100, 166, 168, 57, 38, 8],⟨areaIndex (2,7,9),true,(26967/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[101, 167, 169, 58, 91, 10],⟨areaIndex (5,7,9),true,(230199/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 168],⟨areaIndex (4,5,9),true,(372663/500000)⟩⟩, .regular ⟨.polynomial 33,[7, 54, 184],⟨areaIndex (0,2,3),true,(417331/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(417331/1000000)⟩, ⟨areaIndex (4,5,9),true,(372663/500000)⟩, ⟨areaIndex (5,7,9),true,(230199/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(26967/250000)⟩, ⟨areaIndex (2,5,7),true,(294779/1000000)⟩, ⟨areaIndex (1,7,9),true,(249319/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(22753/50000)⟩, ⟨areaIndex (1,2,7),true,(214581/1000000)⟩, ⟨areaIndex (0,2,7),true,(7131/31250)⟩,
   ⟨areaIndex (5,8,9),false,(405247/1000000)⟩, ⟨areaIndex (3,4,8),true,(133413/1000000)⟩, ⟨areaIndex (5,7,9),false,(346109/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 34,[195, 19, 174],⟨areaIndex (0,4,5),true,(369601/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 192, 186],⟨areaIndex (1,2,3),true,(400581/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[59, 19, 176],⟨areaIndex (1,4,5),true,(21671/50000)⟩⟩, .regular ⟨.polynomial 69,[61, 8, 175],⟨areaIndex (1,4,9),true,(325101/500000)⟩⟩,
   .regular ⟨.polynomial 37,[189, 187, 27],⟨areaIndex (2,3,4),true,(78709/250000)⟩⟩, .regular ⟨.polynomial 70,[41, 190, 9],⟨areaIndex (3,5,7),false,(300201/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[83, 20, 180],⟨areaIndex (2,4,5),true,(532377/1000000)⟩⟩, .regular ⟨.polynomial 39,[190, 10, 179],⟨areaIndex (2,4,9),true,(73467/250000)⟩⟩,
   .regular ⟨.polynomial 0,[18, 185, 182],⟨areaIndex (3,4,5),true,(319413/1000000)⟩⟩, .regular ⟨.polynomial 40,[39, 30, 11],⟨areaIndex (3,5,9),true,(263097/500000)⟩⟩,
   .regular ⟨.polynomial 41,[32, 31, 180],⟨areaIndex (3,8,9),true,(301731/1000000)⟩⟩, .regular ⟨.polynomial 71,[215, 7, 213, 204, 87],⟨areaIndex (0,1,9),true,(6537/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(6537/62500)⟩, ⟨areaIndex (3,8,9),true,(301731/1000000)⟩, ⟨areaIndex (3,5,9),true,(263097/500000)⟩,
   ⟨areaIndex (3,4,5),true,(319413/1000000)⟩, ⟨areaIndex (2,4,9),true,(73467/250000)⟩, ⟨areaIndex (2,4,5),true,(532377/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(300201/1000000)⟩, ⟨areaIndex (2,3,4),true,(78709/250000)⟩, ⟨areaIndex (1,4,9),true,(325101/500000)⟩,
   ⟨areaIndex (1,4,5),true,(21671/50000)⟩, ⟨areaIndex (1,2,3),true,(400581/1000000)⟩, ⟨areaIndex (0,4,5),true,(369601/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 43,[12, 5, 49, 7, 48],⟨areaIndex (0,2,4),true,(487803/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 6, 51, 8, 49],⟨areaIndex (1,2,4),true,(474879/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[52, 6, 207, 7, 90],⟨areaIndex (2,5,9),true,(111859/500000)⟩⟩, .regular ⟨.polynomial 3,[13, 6, 207, 10, 51],⟨areaIndex (1,3,4),true,(14479/31250)⟩⟩,
   .regular ⟨.polynomial 72,[11, 46, 201, 7, 52],⟨areaIndex (3,4,7),true,(16887/125000)⟩⟩, .regular ⟨.polynomial 73,[219, 56, 212, 13, 182],⟨areaIndex (1,4,8),true,(116899/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[5, 46, 17, 201, 53],⟨areaIndex (0,4,7),true,(157247/500000)⟩⟩, .regular ⟨.polynomial 6,[6, 20, 18, 11, 54],⟨areaIndex (0,4,9),true,(671499/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[185, 55, 19, 12, 21],⟨areaIndex (0,2,4),false,(171161/250000)⟩⟩, .regular ⟨.polynomial 47,[7, 22, 18, 13, 56],⟨areaIndex (1,4,9),true,(684471/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 23, 19, 14, 182],⟨areaIndex (2,4,5),true,(276939/500000)⟩⟩, .regular ⟨.polynomial 47,[183, 58, 20, 15, 24],⟨areaIndex (1,2,4),false,(648953/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(648953/1000000)⟩, ⟨areaIndex (2,4,5),true,(276939/500000)⟩, ⟨areaIndex (1,4,9),true,(684471/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(171161/250000)⟩, ⟨areaIndex (0,4,9),true,(671499/1000000)⟩, ⟨areaIndex (0,4,7),true,(157247/500000)⟩,
   ⟨areaIndex (1,4,8),true,(116899/1000000)⟩, ⟨areaIndex (3,4,7),true,(16887/125000)⟩, ⟨areaIndex (1,3,4),true,(14479/31250)⟩,
   ⟨areaIndex (2,5,9),true,(111859/500000)⟩, ⟨areaIndex (1,2,4),true,(474879/1000000)⟩, ⟨areaIndex (0,2,4),true,(487803/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 75,[10, 63, 6, 16, 184],⟨areaIndex (2,4,8),true,(43291/200000)⟩⟩, .regular ⟨.polynomial 76,[62, 16, 24, 211, 60],⟨areaIndex (0,3,5),true,(96439/200000)⟩⟩,
   .regular ⟨.polynomial 48,[63, 27, 25, 11, 61],⟨areaIndex (0,5,9),true,(124859/250000)⟩⟩, .regular ⟨.polynomial 11,[219, 201, 24, 204, 185],⟨areaIndex (1,5,8),true,(245397/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[214, 202, 5, 205, 186],⟨areaIndex (2,5,8),true,(54767/200000)⟩⟩, .regular ⟨.polynomial 50,[206, 30, 19, 203, 187],⟨areaIndex (5,8,9),true,(18761/62500)⟩⟩,
   .regular ⟨.polynomial 77,[55, 13, 11, 221, 36],⟨areaIndex (0,3,7),true,(100387/1000000)⟩⟩, .regular ⟨.polynomial 78,[222, 35, 57, 216, 25],⟨areaIndex (1,2,7),true,(222173/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[223, 60, 58, 15, 38],⟨areaIndex (3,5,7),true,(203647/1000000)⟩⟩, .regular ⟨.polynomial 51,[218, 61, 216, 0, 57],⟨areaIndex (3,4,7),true,(138403/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[219, 36, 37, 1, 58],⟨areaIndex (3,7,9),true,(13757/125000)⟩⟩, .regular ⟨.polynomial 81,[63, 205, 207, 64, 46],⟨areaIndex (4,7,8),true,(35493/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(35493/250000)⟩, ⟨areaIndex (3,7,9),true,(13757/125000)⟩, ⟨areaIndex (3,4,7),true,(138403/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(203647/1000000)⟩, ⟨areaIndex (1,2,7),true,(222173/1000000)⟩, ⟨areaIndex (0,3,7),true,(100387/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(18761/62500)⟩, ⟨areaIndex (2,5,8),true,(54767/200000)⟩, ⟨areaIndex (1,5,8),true,(245397/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(124859/250000)⟩, ⟨areaIndex (0,3,5),true,(96439/200000)⟩, ⟨areaIndex (2,4,8),true,(43291/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 52,[56, 210, 231, 7, 51],⟨areaIndex (0,5,8),true,(201847/1000000)⟩⟩, .regular ⟨.polynomial 13,[214, 76, 26, 211, 46],⟨areaIndex (3,4,8),true,(143541/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[26, 30, 18, 231, 198],⟨areaIndex (0,2,9),true,(21447/200000)⟩⟩, .regular ⟨.polynomial 83,[0, 40, 12, 31, 204],⟨areaIndex (2,5,9),true,(51513/200000)⟩⟩,
   .regular ⟨.polynomial 53,[32, 10, 0, 79, 196],⟨areaIndex (2,8,9),true,(104379/500000)⟩⟩, .regular ⟨.polynomial 54,[33, 211, 0, 213, 145],⟨areaIndex (2,7,9),true,(4539/40000)⟩⟩,
   .regular ⟨.polynomial 15,[43, 212, 214, 12, 146],⟨areaIndex (5,7,9),true,(236037/1000000)⟩⟩, .regular ⟨.polynomial 84,[40, 4, 44, 247, 21, 80, 22],⟨areaIndex (1,5,9),true,(529293/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[8, 5, 214, 31, 216, 64, 148],⟨areaIndex (0,2,7),true,(232803/1000000)⟩⟩, .regular ⟨.polynomial 86,[81, 143, 36, 0, 22, 14, 40],⟨areaIndex (0,5,7),false,(298093/500000)⟩⟩,
   .regular ⟨.polynomial 86,[41, 73, 37, 1, 23, 15, 82],⟨areaIndex (0,4,7),true,(35889/100000)⟩⟩, .regular ⟨.polynomial 87,[75, 67, 51, 242, 230, 10, 82],⟨areaIndex (0,7,8),true,(8513/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(8513/31250)⟩, ⟨areaIndex (0,4,7),true,(35889/100000)⟩, ⟨areaIndex (0,5,7),false,(298093/500000)⟩,
   ⟨areaIndex (0,2,7),true,(232803/1000000)⟩, ⟨areaIndex (1,5,9),true,(529293/1000000)⟩, ⟨areaIndex (5,7,9),true,(236037/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(4539/40000)⟩, ⟨areaIndex (2,8,9),true,(104379/500000)⟩, ⟨areaIndex (2,5,9),true,(51513/200000)⟩,
   ⟨areaIndex (0,2,9),true,(21447/200000)⟩, ⟨areaIndex (3,4,8),true,(143541/1000000)⟩, ⟨areaIndex (0,5,8),true,(201847/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 88,[49, 68, 8, 243, 40, 11, 83],⟨areaIndex (0,8,9),true,(104169/200000)⟩⟩, .regular ⟨.polynomial 89,[244, 111, 88, 252, 0, 33, 214],⟨areaIndex (1,3,8),true,(47947/125000)⟩⟩,
   .regular ⟨.polynomial 16,[220, 34, 89, 241, 222, 0, 212],⟨areaIndex (4,7,8),true,(154659/1000000)⟩⟩, .regular ⟨.polynomial 57,[216, 87, 50, 235, 24, 46, 52],⟨areaIndex (0,2,3),false,(138833/250000)⟩⟩,
   .regular ⟨.polynomial 57,[51, 236, 53, 52, 25, 47, 88],⟨areaIndex (0,4,9),true,(730633/1000000)⟩⟩, .regular ⟨.polynomial 90,[213, 89, 54, 51, 9, 48, 50],⟨areaIndex (2,3,9),false,(306021/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[45, 9, 53, 239, 28, 237, 78],⟨areaIndex (0,3,4),true,(389671/1000000)⟩⟩, .regular ⟨.polynomial 92,[257, 20, 2, 246, 43, 21, 215],⟨areaIndex (0,3,7),true,(55723/500000)⟩⟩,
   .regular ⟨.polynomial 93,[55, 21, 57, 0, 29, 22, 221],⟨areaIndex (3,5,7),true,(219129/1000000)⟩⟩, .regular ⟨.polynomial 94,[252, 22, 96, 1, 8, 23, 222],⟨areaIndex (3,7,8),true,(134527/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[262, 230, 251, 11, 46, 241, 64],⟨areaIndex (0,2,9),true,(113727/1000000)⟩⟩, .regular ⟨.polynomial 96,[59, 87, 33, 242, 96, 25, 95],⟨areaIndex (0,4,7),true,(369917/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(369917/1000000)⟩, ⟨areaIndex (0,2,9),true,(113727/1000000)⟩, ⟨areaIndex (3,7,8),true,(134527/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(219129/1000000)⟩, ⟨areaIndex (0,3,7),true,(55723/500000)⟩, ⟨areaIndex (0,3,4),true,(389671/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(306021/1000000)⟩, ⟨areaIndex (0,4,9),true,(730633/1000000)⟩, ⟨areaIndex (0,2,3),false,(138833/250000)⟩,
   ⟨areaIndex (4,7,8),true,(154659/1000000)⟩, ⟨areaIndex (1,3,8),true,(47947/125000)⟩, ⟨areaIndex (0,8,9),true,(104169/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 58,[97, 232, 33, 243, 1, 88, 158],⟨areaIndex (2,5,9),true,(133731/500000)⟩⟩, .regular ⟨.polynomial 59,[59, 89, 253, 244, 99, 27, 97],⟨areaIndex (1,4,7),true,(75471/200000)⟩⟩,
   .regular ⟨.polynomial 97,[99, 101, 1, 257, 3, 236, 77],⟨areaIndex (0,5,9),true,(126273/250000)⟩⟩, .regular ⟨.polynomial 62,[99, 223, 255, 55, 101, 241, 64],⟨areaIndex (1,2,3),false,(259099/500000)⟩⟩,
   .regular ⟨.polynomial 62,[100, 224, 62, 65, 102, 242, 256],⟨areaIndex (2,4,9),false,(27407/62500)⟩⟩, .regular ⟨.polynomial 63,[59, 225, 257, 237, 256, 66, 91],⟨areaIndex (3,4,9),false,(320059/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[52, 23, 58, 92, 259, 94, 226],⟨areaIndex (2,5,7),true,(312809/1000000)⟩⟩, .regular ⟨.polynomial 98,[271, 57, 65, 4, 270, 6, 15],⟨areaIndex (1,5,9),true,(26747/50000)⟩⟩,
   .regular ⟨.polynomial 99,[52, 25, 34, 0, 259, 69, 74],⟨areaIndex (3,5,9),true,(34709/62500)⟩⟩, .regular ⟨.polynomial 100,[56, 239, 61, 21, 10, 18, 234],⟨areaIndex (2,7,8),true,(40621/250000)⟩⟩,
   .regular ⟨.polynomial 101,[68, 99, 262, 0, 108, 12, 106],⟨areaIndex (1,7,8),true,(298301/1000000)⟩⟩, .regular ⟨.polynomial 102,[57, 241, 63, 0, 264, 20, 231],⟨areaIndex (2,7,8),true,(168253/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(168253/1000000)⟩, ⟨areaIndex (1,7,8),true,(298301/1000000)⟩, ⟨areaIndex (2,7,8),true,(40621/250000)⟩,
   ⟨areaIndex (3,5,9),true,(34709/62500)⟩, ⟨areaIndex (1,5,9),true,(26747/50000)⟩, ⟨areaIndex (2,5,7),true,(312809/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(320059/1000000)⟩, ⟨areaIndex (2,4,9),false,(27407/62500)⟩, ⟨areaIndex (1,2,3),false,(259099/500000)⟩,
   ⟨areaIndex (0,5,9),true,(126273/250000)⟩, ⟨areaIndex (1,4,7),true,(75471/200000)⟩, ⟨areaIndex (2,5,9),true,(133731/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 65,[59, 242, 267, 30, 92, 244, 87],⟨areaIndex (0,7,9),true,(302983/1000000)⟩⟩, .regular ⟨.polynomial 103,[59, 243, 55, 31, 91, 245, 88],⟨areaIndex (1,7,9),true,(151127/500000)⟩⟩,
   .regular ⟨.polynomial 66,[29, 18, 259],⟨areaIndex (0,2,3),true,(437249/1000000)⟩⟩, .regular ⟨.polynomial 104,[19, 2, 40],⟨areaIndex (0,3,9),true,(104897/200000)⟩⟩,
   .regular ⟨.polynomial 21,[271, 39, 250],⟨areaIndex (0,4,5),true,(387847/1000000)⟩⟩, .regular ⟨.polynomial 105,[17, 242, 249],⟨areaIndex (0,7,9),false,(20861/50000)⟩⟩,
   .regular ⟨.polynomial 105,[18, 5, 250],⟨areaIndex (0,4,9),true,(7659/10000)⟩⟩, .regular ⟨.polynomial 106,[33, 1, 36],⟨areaIndex (0,5,9),false,(777369/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[48, 271, 265],⟨areaIndex (1,2,3),true,(408173/1000000)⟩⟩, .regular ⟨.polynomial 23,[63, 53, 255],⟨areaIndex (1,4,5),true,(7114/15625)⟩⟩,
   .regular ⟨.polynomial 67,[267, 265, 48],⟨areaIndex (2,3,4),true,(324403/1000000)⟩⟩, .regular ⟨.polynomial 107,[268, 16, 26],⟨areaIndex (2,3,5),true,(312469/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(312469/500000)⟩, ⟨areaIndex (2,3,4),true,(324403/1000000)⟩, ⟨areaIndex (1,4,5),true,(7114/15625)⟩,
   ⟨areaIndex (1,2,3),true,(408173/1000000)⟩, ⟨areaIndex (0,5,9),false,(777369/1000000)⟩, ⟨areaIndex (0,4,9),true,(7659/10000)⟩,
   ⟨areaIndex (0,7,9),false,(20861/50000)⟩, ⟨areaIndex (0,4,5),true,(387847/1000000)⟩, ⟨areaIndex (0,3,9),true,(104897/200000)⟩,
   ⟨areaIndex (0,2,3),true,(437249/1000000)⟩, ⟨areaIndex (1,7,9),true,(151127/500000)⟩, ⟨areaIndex (0,7,9),true,(302983/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 107,[120, 269, 27],⟨areaIndex (2,5,7),false,(375851/1000000)⟩⟩, .regular ⟨.polynomial 108,[121, 24, 16],⟨areaIndex (2,3,9),true,(67413/500000)⟩⟩,
   .regular ⟨.polynomial 108,[122, 32, 25],⟨areaIndex (3,5,9),false,(726539/1000000)⟩⟩, .regular ⟨.polynomial 109,[272, 15, 29],⟨areaIndex (2,3,8),true,(19789/50000)⟩⟩,
   .regular ⟨.polynomial 24,[63, 59, 262],⟨areaIndex (2,4,5),true,(58329/100000)⟩⟩, .regular ⟨.polynomial 110,[4, 28, 46],⟨areaIndex (2,7,9),true,(3989/31250)⟩⟩,
   .regular ⟨.polynomial 25,[52, 267, 264],⟨areaIndex (3,4,5),true,(329541/1000000)⟩⟩, .regular ⟨.polynomial 26,[34, 56, 48],⟨areaIndex (3,5,9),true,(282611/500000)⟩⟩,
   .regular ⟨.polynomial 27,[41, 264, 262],⟨areaIndex (4,8,9),true,(340659/1000000)⟩⟩, .regular ⟨.polynomial 28,[12],⟨areaIndex (1,2,5),true,(408173/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[17],⟨areaIndex (0,2,5),true,(387847/1000000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,5),false,(670459/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(670459/1000000)⟩, ⟨areaIndex (0,2,5),true,(387847/1000000)⟩, ⟨areaIndex (1,2,5),true,(408173/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(340659/1000000)⟩, ⟨areaIndex (3,5,9),true,(282611/500000)⟩, ⟨areaIndex (3,4,5),true,(329541/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(3989/31250)⟩, ⟨areaIndex (2,4,5),true,(58329/100000)⟩, ⟨areaIndex (2,3,8),true,(19789/50000)⟩,
   ⟨areaIndex (3,5,9),false,(726539/1000000)⟩, ⟨areaIndex (2,3,9),true,(67413/500000)⟩, ⟨areaIndex (2,5,7),false,(375851/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[12],⟨areaIndex (3,4,5),false,(187531/500000)⟩⟩, .regular ⟨.polynomial 31,[14],⟨areaIndex (2,4,5),false,(675597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[46, 283, 42, 53, 22, 12],⟨areaIndex (3,7,9),true,(114891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[264, 271, 26, 39, 303, 85, 292],⟨areaIndex (1,2,7),true,(11223/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,2, true⟩,[36, 285, 291, 0, 304, 48],⟨areaIndex (0,2,7),false,(339313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[37, 286, 292, 1, 293, 17],⟨areaIndex (3,5,7),true,(8837/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,5, false⟩,[264, 3, 28, 293, 20, 11, 103],⟨areaIndex (4,5,7),true,(101249/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,8, false⟩,[263, 275, 29, 41, 85, 10],⟨areaIndex (4,7,8),true,(80221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 2, 37, 289, 308, 307, 305],⟨areaIndex (0,1,7),true,(129509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[9, 3, 38, 290, 22, 14],⟨areaIndex (3,4,7),true,(30521/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,8, false⟩,[10, 4, 39, 291, 18, 283],⟨areaIndex (3,7,8),true,(71657/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[11, 5, 40, 292, 21, 15],⟨areaIndex (3,7,9),true,(122829/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(122829/1000000)⟩, ⟨areaIndex (3,7,8),true,(71657/500000)⟩, ⟨areaIndex (3,4,7),true,(30521/200000)⟩,
   ⟨areaIndex (0,1,7),true,(129509/1000000)⟩, ⟨areaIndex (4,7,8),true,(80221/500000)⟩, ⟨areaIndex (4,5,7),true,(101249/250000)⟩,
   ⟨areaIndex (3,5,7),true,(8837/40000)⟩, ⟨areaIndex (0,2,7),false,(339313/1000000)⟩, ⟨areaIndex (1,2,7),true,(11223/50000)⟩,
   ⟨areaIndex (3,7,9),true,(114891/1000000)⟩, ⟨areaIndex (2,4,5),false,(675597/1000000)⟩, ⟨areaIndex (3,4,5),false,(187531/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[12, 6, 41, 293, 10, 11],⟨areaIndex (4,5,7),false,(441667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[11, 283, 80, 84, 26, 18],⟨areaIndex (3,4,8),true,(150237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[45, 282, 20, 293, 15, 33, 47],⟨areaIndex (0,5,7),true,(51589/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[14, 285, 288, 1, 36, 98, 16],⟨areaIndex (0,2,8),true,(424881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[15, 286, 289, 2, 36, 33, 49],⟨areaIndex (0,8,9),true,(57457/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[16, 287, 290, 3, 32, 99, 19],⟨areaIndex (1,2,8),true,(424713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[17, 288, 291, 4, 30, 25],⟨areaIndex (2,5,8),true,(299591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[18, 289, 292, 5, 49, 28],⟨areaIndex (3,8,9),false,(445597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[19, 290, 293, 6, 294, 272],⟨areaIndex (4,8,9),false,(195647/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,7, false⟩,[20, 291, 294, 7, 15, 14],⟨areaIndex (5,7,8),true,(77601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 288, 10, 11, 34, 3, 57],⟨areaIndex (2,5,7),true,(175463/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[10, 1, 15, 293, 42, 8],⟨areaIndex (0,5,8),true,(27899/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(27899/125000)⟩, ⟨areaIndex (2,5,7),true,(175463/500000)⟩, ⟨areaIndex (5,7,8),true,(77601/500000)⟩,
   ⟨areaIndex (4,8,9),false,(195647/500000)⟩, ⟨areaIndex (3,8,9),false,(445597/1000000)⟩, ⟨areaIndex (2,5,8),true,(299591/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(424713/1000000)⟩, ⟨areaIndex (0,8,9),true,(57457/100000)⟩, ⟨areaIndex (0,2,8),true,(424881/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(51589/125000)⟩, ⟨areaIndex (3,4,8),true,(150237/1000000)⟩, ⟨areaIndex (4,5,7),false,(441667/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[3, 290, 292, 16, 107, 8, 61],⟨areaIndex (0,2,7),true,(276587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[4, 291, 293, 17, 42, 8],⟨areaIndex (0,7,9),true,(318593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[5, 292, 294, 18, 108, 8, 315],⟨areaIndex (1,2,7),true,(262601/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 67, 308],⟨areaIndex (0,2,3),true,(481033/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[319, 4, 298],⟨areaIndex (0,4,5),true,(51149/125000)⟩⟩, .regular ⟨.polynomial 111,[65, 3, 297],⟨areaIndex (0,4,9),true,(78151/100000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 317, 311],⟨areaIndex (1,2,3),true,(448601/1000000)⟩⟩, .regular ⟨.polynomial 37,[312, 310, 21],⟨areaIndex (2,3,4),true,(67721/200000)⟩⟩,
   .regular ⟨.polynomial 70,[313, 9, 26],⟨areaIndex (2,3,5),true,(664851/1000000)⟩⟩, .regular ⟨.polynomial 70,[33, 314, 10],⟨areaIndex (3,5,7),false,(226533/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[105, 15, 304],⟨areaIndex (2,4,5),true,(304523/500000)⟩⟩, .regular ⟨.polynomial 112,[335, 9, 26, 72, 30],⟨areaIndex (0,1,9),true,(16341/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(16341/125000)⟩, ⟨areaIndex (2,4,5),true,(304523/500000)⟩, ⟨areaIndex (3,5,7),false,(226533/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(664851/1000000)⟩, ⟨areaIndex (2,3,4),true,(67721/200000)⟩, ⟨areaIndex (1,2,3),true,(448601/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(78151/100000)⟩, ⟨areaIndex (0,4,5),true,(51149/125000)⟩, ⟨areaIndex (0,2,3),true,(481033/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(262601/1000000)⟩, ⟨areaIndex (0,7,9),true,(318593/1000000)⟩, ⟨areaIndex (0,2,7),true,(276587/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 113,[333, 6, 0, 7, 52],⟨areaIndex (0,1,4),true,(40577/250000)⟩⟩, .regular ⟨.polynomial 114,[9, 8, 38, 78, 112],⟨areaIndex (0,3,5),true,(254123/500000)⟩⟩,
   .regular ⟨.polynomial 115,[338, 118, 1, 7, 110],⟨areaIndex (0,1,3),true,(44649/250000)⟩⟩, .regular ⟨.polynomial 116,[339, 6, 40, 8, 83],⟨areaIndex (1,2,5),true,(212323/500000)⟩⟩,
   .regular ⟨.polynomial 43,[115, 40, 41, 8, 5],⟨areaIndex (0,2,3),false,(538053/1000000)⟩⟩, .regular ⟨.polynomial 44,[113, 41, 1, 9, 6],⟨areaIndex (1,2,3),false,(14947/31250)⟩⟩,
   .regular ⟨.polynomial 117,[3, 323, 14, 329, 0],⟨areaIndex (0,3,7),true,(2004/15625)⟩⟩, .regular ⟨.polynomial 118,[5, 324, 0, 10, 9],⟨areaIndex (0,2,3),true,(585071/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(585071/1000000)⟩, ⟨areaIndex (0,3,7),true,(2004/15625)⟩, ⟨areaIndex (1,2,3),false,(14947/31250)⟩,
   ⟨areaIndex (0,2,3),false,(538053/1000000)⟩, ⟨areaIndex (1,2,5),true,(212323/500000)⟩, ⟨areaIndex (0,1,3),true,(44649/250000)⟩,
   ⟨areaIndex (0,3,5),true,(254123/500000)⟩, ⟨areaIndex (0,1,4),true,(40577/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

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
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  exact false_of_endpoints (l := 0) (u := 3)
    (index := areaIndex (0,2,3)) (low := (585071/1000000))
    (high := (538053/1000000)) hb25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmmmpStage0
