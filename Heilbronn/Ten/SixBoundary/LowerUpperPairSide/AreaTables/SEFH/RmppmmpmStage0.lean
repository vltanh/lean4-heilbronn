module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmppmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmmpmStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(410998478481/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(955756087/1000000000)⟩, ⟨areaIndex (2,3,4),false,(133648143/200000000)⟩, ⟨areaIndex (1,4,5),false,(880419/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(774889337403/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(193301467817/250000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(79249/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,5,9),true,(58661634611/250000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(73807331187/250000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(36730133803/100000000000)⟩,
   ⟨areaIndex (0,2,3),true,(175583661359/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (141146929887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (133648143/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (58661634611/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (73807331187/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 4 2 3 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 8 1 2 3 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 8 1 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 8 1 3 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 3 4 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 3 4 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 5 0 2 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 5 0 4 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 7 2 3 5 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 9 2 3 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 9 1 2 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 9 0 2 3 4

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,5,8)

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

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,2,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (3,4,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,5,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (4,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,5,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 4 3 5 7 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 5 0 3 4 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 8 0 2 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 8 2 3 5 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 9 0 2 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,4,5,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (3,5,7,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,3,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,3,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 0 8 2 3 4 5

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 8 0 3 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,2,3,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,3,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (3,4,7,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (3,5,7,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (2,3,4) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 3 5 2 4 7 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 5 8 2 3 4 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 19, 13],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 23, 20],⟨areaIndex (5,7,9),false,(442107/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[54, 39, 52, 41, 14],⟨areaIndex (1,2,5),true,(106453/1000000)⟩⟩, .regular ⟨.polynomial 2,[35, 31, 34, 32, 7],⟨areaIndex (2,5,7),true,(140701/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[41, 27, 39, 29, 5],⟨areaIndex (1,3,4),true,(59893/250000)⟩⟩, .regular ⟨.polynomial 4,[36, 25, 35, 27, 8],⟨areaIndex (3,7,9),true,(94677/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[49, 29, 47, 31, 6],⟨areaIndex (0,3,4),true,(128099/1000000)⟩⟩, .regular ⟨.polynomial 6,[4, 29, 44, 3, 10],⟨areaIndex (1,5,7),true,(15037/125000)⟩⟩,
   .regular ⟨.polynomial 7,[45, 22, 0, 29, 7],⟨areaIndex (1,5,8),true,(107547/1000000)⟩⟩, .regular ⟨.polynomial 8,[41, 23, 5, 30, 8],⟨areaIndex (2,5,8),true,(123589/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[32, 25, 4, 28, 8],⟨areaIndex (3,4,7),true,(118437/1000000)⟩⟩, .regular ⟨.polynomial 10,[49, 31, 44, 41, 17],⟨areaIndex (2,5,9),true,(61343/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(61343/500000)⟩, ⟨areaIndex (3,4,7),true,(118437/1000000)⟩, ⟨areaIndex (2,5,8),true,(123589/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(107547/1000000)⟩, ⟨areaIndex (1,5,7),true,(15037/125000)⟩, ⟨areaIndex (0,3,4),true,(128099/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(94677/1000000)⟩, ⟨areaIndex (1,3,4),true,(59893/250000)⟩, ⟨areaIndex (2,5,7),true,(140701/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(106453/1000000)⟩, ⟨areaIndex (5,7,9),false,(442107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[32, 59, 0, 5, 42, 55, 15],⟨areaIndex (0,4,9),true,(155149/500000)⟩⟩, .regular ⟨.polynomial 12,[52, 53, 45, 62, 10, 57, 20],⟨areaIndex (0,2,8),true,(20277/200000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 54, 39, 63, 51, 56, 19],⟨areaIndex (0,3,8),true,(99149/1000000)⟩⟩, .regular ⟨.polynomial 14,[35, 64, 48, 0, 50, 55, 22],⟨areaIndex (0,8,9),true,(114883/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[41, 0, 36, 58, 39, 56, 16],⟨areaIndex (0,3,8),true,(61541/500000)⟩⟩, .regular ⟨.polynomial 16,[35, 47, 32, 49, 33, 48, 21],⟨areaIndex (5,7,9),true,(87121/500000)⟩⟩,
   .regular ⟨.polynomial 17,[65, 39, 60, 50, 4, 43, 29],⟨areaIndex (2,4,8),true,(24571/200000)⟩⟩, .regular ⟨.polynomial 18,[61, 39, 3, 44, 6, 40, 30],⟨areaIndex (4,8,9),true,(59129/500000)⟩⟩,
   .regular ⟨.polynomial 19,[52, 35, 8, 9, 50, 38, 21],⟨areaIndex (2,4,7),true,(128999/1000000)⟩⟩, .regular ⟨.polynomial 20,[53, 36, 43, 48, 52, 37, 23],⟨areaIndex (2,5,7),true,(206231/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[61, 4, 53, 55, 58, 10, 23],⟨areaIndex (1,2,7),true,(50267/500000)⟩⟩, .regular ⟨.polynomial 22,[71, 38, 16, 49, 70, 17, 27],⟨areaIndex (0,7,9),true,(118739/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(118739/1000000)⟩, ⟨areaIndex (1,2,7),true,(50267/500000)⟩, ⟨areaIndex (2,5,7),true,(206231/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(128999/1000000)⟩, ⟨areaIndex (4,8,9),true,(59129/500000)⟩, ⟨areaIndex (2,4,8),true,(24571/200000)⟩,
   ⟨areaIndex (5,7,9),true,(87121/500000)⟩, ⟨areaIndex (0,3,8),true,(61541/500000)⟩, ⟨areaIndex (0,8,9),true,(114883/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(99149/1000000)⟩, ⟨areaIndex (0,2,8),true,(20277/200000)⟩, ⟨areaIndex (0,4,9),true,(155149/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[7, 64, 45],⟨areaIndex (0,3,5),true,(154541/500000)⟩⟩, .regular ⟨.polynomial 24,[2, 61, 56],⟨areaIndex (1,2,3),true,(143267/500000)⟩⟩,
   .regular ⟨.polynomial 25,[60, 17, 43],⟨areaIndex (1,4,5),true,(293547/1000000)⟩⟩, .regular ⟨.polynomial 26,[58, 6, 16],⟨areaIndex (2,3,4),true,(85109/250000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 18, 45],⟨areaIndex (2,4,5),true,(84861/250000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (1,2,5),true,(143267/500000)⟩⟩,
   .regular ⟨.polynomial 29,[73],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 30,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(164891/250000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(165139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[44, 28, 10, 79, 86, 8, 72],⟨areaIndex (1,2,7),true,(61097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[44, 52, 75, 77, 86, 30, 72],⟨areaIndex (1,3,8),true,(46327/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(46327/200000)⟩, ⟨areaIndex (1,2,7),true,(61097/500000)⟩, ⟨areaIndex (2,3,4),false,(165139/250000)⟩,
   ⟨areaIndex (2,4,5),false,(164891/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(143267/500000)⟩, ⟨areaIndex (2,4,5),true,(84861/250000)⟩, ⟨areaIndex (2,3,4),true,(85109/250000)⟩,
   ⟨areaIndex (1,4,5),true,(293547/1000000)⟩, ⟨areaIndex (1,2,3),true,(143267/500000)⟩, ⟨areaIndex (0,3,5),true,(154541/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[45, 53, 76, 78, 84, 8, 68],⟨areaIndex (2,3,8),true,(384157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[46, 54, 77, 79, 82, 26, 59],⟨areaIndex (3,7,8),true,(14797/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[46, 69, 74, 3, 72, 19, 62],⟨areaIndex (4,7,8),true,(97/1000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[46, 60, 30, 3, 77, 69, 27],⟨areaIndex (2,8,9),true,(12493/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 29, 19, 71, 9, 15, 83],⟨areaIndex (0,5,7),true,(142437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 30, 20, 72, 11, 78, 14],⟨areaIndex (1,5,7),true,(349921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[10, 64, 20, 73, 72, 62],⟨areaIndex (3,7,9),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[10, 60, 33, 24, 69, 58, 25],⟨areaIndex (7,8,9),true,(27033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[46, 59, 1, 33, 92, 91, 90],⟨areaIndex (0,2,7),true,(45999/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[47, 60, 2, 34, 77, 16, 33],⟨areaIndex (2,5,7),true,(31887/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[48, 61, 3, 35, 9, 27, 6],⟨areaIndex (2,7,8),true,(18851/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[49, 62, 4, 36, 72, 48],⟨areaIndex (3,5,7),false,(519713/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(519713/1000000)⟩, ⟨areaIndex (2,7,8),true,(18851/125000)⟩, ⟨areaIndex (2,5,7),true,(31887/125000)⟩,
   ⟨areaIndex (0,2,7),true,(45999/250000)⟩, ⟨areaIndex (7,8,9),true,(27033/250000)⟩, ⟨areaIndex (3,7,9),true,(99767/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(349921/1000000)⟩, ⟨areaIndex (0,5,7),true,(142437/500000)⟩, ⟨areaIndex (2,8,9),true,(12493/125000)⟩,
   ⟨areaIndex (4,7,8),true,(97/1000)⟩, ⟨areaIndex (3,7,8),true,(14797/125000)⟩, ⟨areaIndex (2,3,8),true,(384157/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[0, 62, 10, 69, 23, 7],⟨areaIndex (0,5,8),true,(21257/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 63, 11, 70, 86, 7],⟨areaIndex (1,5,8),true,(42767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[2, 64, 12, 71, 22, 17, 29],⟨areaIndex (2,4,8),false,(33951/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[3, 65, 13, 72, 71, 33],⟨areaIndex (5,8,9),true,(155367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[53, 34, 9, 74, 26, 22, 90],⟨areaIndex (1,2,7),true,(79069/500000)⟩⟩, .regular ⟨.polynomial 32,[6, 67],⟨areaIndex (2,3,5),true,(375329/500000)⟩⟩,
   .regular ⟨.polynomial 33,[68, 10],⟨areaIndex (3,5,9),true,(353991/500000)⟩⟩, .regular ⟨.polynomial 34,[10, 100, 86],⟨areaIndex (0,2,3),true,(92499/250000)⟩⟩,
   .regular ⟨.polynomial 35,[98, 7, 73],⟨areaIndex (0,4,5),true,(58457/200000)⟩⟩, .regular ⟨.polynomial 36,[4, 93, 88],⟨areaIndex (1,2,3),true,(172069/500000)⟩⟩,
   .regular ⟨.polynomial 37,[47, 15, 73],⟨areaIndex (3,4,9),true,(77801/250000)⟩⟩, .regular ⟨.polynomial 38,[80, 21, 73],⟨areaIndex (3,5,7),true,(38047/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(38047/125000)⟩, ⟨areaIndex (3,4,9),true,(77801/250000)⟩, ⟨areaIndex (1,2,3),true,(172069/500000)⟩,
   ⟨areaIndex (0,4,5),true,(58457/200000)⟩, ⟨areaIndex (0,2,3),true,(92499/250000)⟩, ⟨areaIndex (3,5,9),true,(353991/500000)⟩,
   ⟨areaIndex (2,3,5),true,(375329/500000)⟩, ⟨areaIndex (1,2,7),true,(79069/500000)⟩, ⟨areaIndex (5,8,9),true,(155367/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(33951/100000)⟩, ⟨areaIndex (1,5,8),true,(42767/250000)⟩, ⟨areaIndex (0,5,8),true,(21257/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[61, 0, 17],⟨areaIndex (5,7,9),false,(102491/250000)⟩⟩, .regular ⟨.polynomial 39,[78, 22, 75],⟨areaIndex (4,5,7),true,(283/1000)⟩⟩,
   .regular ⟨.polynomial 40,[79, 42, 10],⟨areaIndex (4,5,9),true,(2933/8000)⟩⟩, .regular ⟨.polynomial 41,[33, 93, 101, 9, 71],⟨areaIndex (2,5,9),true,(138989/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 9, 101, 94, 32],⟨areaIndex (1,3,9),true,(20673/62500)⟩⟩, .regular ⟨.polynomial 3,[102, 6, 0, 90, 66],⟨areaIndex (1,3,4),true,(13473/50000)⟩⟩,
   .regular ⟨.polynomial 4,[97, 11, 96, 6, 34],⟨areaIndex (3,7,9),true,(51901/500000)⟩⟩, .regular ⟨.polynomial 43,[114, 92, 10, 39, 34],⟨areaIndex (0,3,4),true,(101327/500000)⟩⟩,
   .regular ⟨.polynomial 44,[37, 93, 11, 14, 35],⟨areaIndex (0,3,5),true,(46499/125000)⟩⟩, .regular ⟨.polynomial 44,[80, 36, 38, 94, 15],⟨areaIndex (0,4,5),false,(147753/200000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 84, 29, 91, 22],⟨areaIndex (0,5,8),true,(58771/500000)⟩⟩, .regular ⟨.polynomial 8,[17, 85, 25, 92, 23],⟨areaIndex (2,5,8),true,(89987/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(89987/500000)⟩, ⟨areaIndex (0,5,8),true,(58771/500000)⟩, ⟨areaIndex (0,4,5),false,(147753/200000)⟩,
   ⟨areaIndex (0,3,5),true,(46499/125000)⟩, ⟨areaIndex (0,3,4),true,(101327/500000)⟩, ⟨areaIndex (3,7,9),true,(51901/500000)⟩,
   ⟨areaIndex (1,3,4),true,(13473/50000)⟩, ⟨areaIndex (1,3,9),true,(20673/62500)⟩, ⟨areaIndex (2,5,9),true,(138989/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(2933/8000)⟩, ⟨areaIndex (4,5,7),true,(283/1000)⟩, ⟨areaIndex (5,7,9),false,(102491/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[12, 87, 5, 10, 11],⟨areaIndex (3,4,7),true,(70351/500000)⟩⟩, .regular ⟨.polynomial 16,[11, 103, 88, 19, 10, 104, 39],⟨areaIndex (5,7,9),true,(98573/500000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 55, 88, 46, 95, 53, 41],⟨areaIndex (3,7,8),true,(61443/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 3, 99, 44, 117, 21, 42],⟨areaIndex (0,3,8),true,(200481/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[22, 91, 12, 3, 106, 14, 77],⟨areaIndex (2,4,7),true,(142101/1000000)⟩⟩, .regular ⟨.polynomial 48,[21, 94, 23, 119, 46, 101, 26],⟨areaIndex (0,3,5),true,(383399/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 95, 24, 120, 47, 102, 89],⟨areaIndex (2,4,8),true,(73947/500000)⟩⟩, .regular ⟨.polynomial 49,[24, 0, 15, 103, 109, 96, 47],⟨areaIndex (4,8,9),true,(139229/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[24, 6, 2, 106, 49, 13, 48],⟨areaIndex (0,7,9),true,(9479/62500)⟩⟩, .regular ⟨.polynomial 23,[5, 10, 102],⟨areaIndex (0,3,5),true,(411023/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[124, 11, 99],⟨areaIndex (0,4,5),true,(151771/500000)⟩⟩, .regular ⟨.polynomial 26,[114, 6, 10],⟨areaIndex (2,3,4),true,(375803/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(375803/1000000)⟩, ⟨areaIndex (0,4,5),true,(151771/500000)⟩, ⟨areaIndex (0,3,5),true,(411023/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(9479/62500)⟩, ⟨areaIndex (4,8,9),true,(139229/1000000)⟩, ⟨areaIndex (2,4,8),true,(73947/500000)⟩,
   ⟨areaIndex (0,3,5),true,(383399/1000000)⟩, ⟨areaIndex (2,4,7),true,(142101/1000000)⟩, ⟨areaIndex (0,3,8),true,(200481/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(61443/500000)⟩, ⟨areaIndex (5,7,9),true,(98573/500000)⟩, ⟨areaIndex (3,4,7),true,(70351/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[5, 12, 101],⟨areaIndex (2,4,5),true,(105217/250000)⟩⟩, .regular ⟨.polynomial 52,[106, 10, 99],⟨areaIndex (3,5,7),true,(154443/500000)⟩⟩,
   .regular ⟨.polynomial 28,[28],⟨areaIndex (1,2,5),true,(172069/500000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (0,2,5),true,(151771/500000)⟩⟩,
   .regular ⟨.polynomial 30,[34],⟨areaIndex (3,4,5),false,(124671/500000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (2,4,5),false,(624197/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (2,3,4),false,(144783/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[21, 108, 20, 133, 142, 25, 128],⟨areaIndex (1,3,8),true,(241613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[22, 109, 21, 134, 36, 8, 38],⟨areaIndex (2,3,8),true,(418839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[23, 110, 22, 135, 138, 20, 7],⟨areaIndex (3,7,8),true,(63883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[102, 125, 130, 41, 128, 15, 118],⟨areaIndex (4,7,8),true,(25089/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[102, 116, 45, 3, 133, 125, 31],⟨areaIndex (2,8,9),true,(104221/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(104221/1000000)⟩, ⟨areaIndex (4,7,8),true,(25089/250000)⟩, ⟨areaIndex (3,7,8),true,(63883/500000)⟩,
   ⟨areaIndex (2,3,8),true,(418839/1000000)⟩, ⟨areaIndex (1,3,8),true,(241613/1000000)⟩, ⟨areaIndex (2,3,4),false,(144783/250000)⟩,
   ⟨areaIndex (2,4,5),false,(624197/1000000)⟩, ⟨areaIndex (3,4,5),false,(124671/500000)⟩, ⟨areaIndex (0,2,5),true,(151771/500000)⟩,
   ⟨areaIndex (1,2,5),true,(172069/500000)⟩, ⟨areaIndex (3,5,7),true,(154443/500000)⟩, ⟨areaIndex (2,4,5),true,(105217/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 23, 19, 127, 8, 14, 13],⟨areaIndex (0,5,7),true,(164957/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 24, 20, 128, 7, 8],⟨areaIndex (4,5,7),false,(431983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[66, 12, 52, 129, 128, 43],⟨areaIndex (3,7,9),true,(20853/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 116, 27, 20, 125, 114, 25],⟨areaIndex (7,8,9),true,(4707/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[102, 115, 1, 27, 44, 147, 146],⟨areaIndex (0,2,7),true,(189283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[103, 116, 2, 28, 47, 16, 37],⟨areaIndex (2,5,7),true,(1459/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[104, 117, 3, 29, 9, 23, 6],⟨areaIndex (2,7,8),true,(16411/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[105, 118, 4, 30, 128, 104],⟨areaIndex (3,5,7),false,(512487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[0, 118, 10, 125, 20, 14, 27],⟨areaIndex (2,4,8),false,(303671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 119, 11, 126, 51, 3],⟨areaIndex (2,5,8),true,(47293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 120, 12, 127, 51, 32],⟨areaIndex (5,8,9),true,(164251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[108, 33, 8, 21, 49, 20, 145],⟨areaIndex (1,2,7),true,(9299/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(9299/50000)⟩, ⟨areaIndex (5,8,9),true,(164251/1000000)⟩, ⟨areaIndex (2,5,8),true,(47293/250000)⟩,
   ⟨areaIndex (2,4,8),false,(303671/1000000)⟩, ⟨areaIndex (3,5,7),false,(512487/1000000)⟩, ⟨areaIndex (2,7,8),true,(16411/100000)⟩,
   ⟨areaIndex (2,5,7),true,(1459/5000)⟩, ⟨areaIndex (0,2,7),true,(189283/1000000)⟩, ⟨areaIndex (7,8,9),true,(4707/40000)⟩,
   ⟨areaIndex (3,7,9),true,(20853/200000)⟩, ⟨areaIndex (4,5,7),false,(431983/1000000)⟩, ⟨areaIndex (0,5,7),true,(164957/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 122, 13, 125, 155, 20, 7],⟨areaIndex (0,2,8),true,(254151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[11, 123, 14, 126, 26, 12],⟨areaIndex (0,5,8),true,(68187/500000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 124],⟨areaIndex (2,3,5),true,(19099/25000)⟩⟩, .regular ⟨.polynomial 33,[125, 11],⟨areaIndex (3,5,9),true,(28701/40000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 157, 143],⟨areaIndex (0,2,3),true,(375283/1000000)⟩⟩, .regular ⟨.polynomial 53,[37, 3, 134],⟨areaIndex (0,3,5),true,(85971/200000)⟩⟩,
   .regular ⟨.polynomial 54,[159, 33, 15],⟨areaIndex (0,3,9),true,(348929/1000000)⟩⟩, .regular ⟨.polynomial 35,[157, 5, 132],⟨areaIndex (0,4,5),true,(161187/500000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 152, 147],⟨areaIndex (1,2,3),true,(18599/50000)⟩⟩, .regular ⟨.polynomial 38,[138, 23, 131],⟨areaIndex (3,5,7),true,(156883/500000)⟩⟩,
   .regular ⟨.polynomial 0,[119, 0, 19],⟨areaIndex (5,7,9),false,(99019/250000)⟩⟩, .regular ⟨.polynomial 39,[136, 24, 133],⟨areaIndex (4,5,7),true,(71589/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(71589/250000)⟩, ⟨areaIndex (5,7,9),false,(99019/250000)⟩, ⟨areaIndex (3,5,7),true,(156883/500000)⟩,
   ⟨areaIndex (1,2,3),true,(18599/50000)⟩, ⟨areaIndex (0,4,5),true,(161187/500000)⟩, ⟨areaIndex (0,3,9),true,(348929/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(85971/200000)⟩, ⟨areaIndex (0,2,3),true,(375283/1000000)⟩, ⟨areaIndex (3,5,9),true,(28701/40000)⟩,
   ⟨areaIndex (2,3,5),true,(19099/25000)⟩, ⟨areaIndex (0,5,8),true,(68187/500000)⟩, ⟨areaIndex (0,2,8),true,(254151/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[137, 40, 13],⟨areaIndex (4,5,9),true,(1239/3125)⟩⟩, .regular ⟨.polynomial 41,[34, 151, 159, 10, 129],⟨areaIndex (2,5,9),true,(148491/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[173, 4, 8, 158, 129],⟨areaIndex (0,3,7),true,(94639/1000000)⟩⟩, .regular ⟨.polynomial 4,[154, 11, 153, 5, 91],⟨areaIndex (3,7,9),true,(6609/62500)⟩⟩,
   .regular ⟨.polynomial 44,[36, 149, 8, 13, 34],⟨areaIndex (0,3,5),true,(439781/1000000)⟩⟩, .regular ⟨.polynomial 44,[136, 35, 37, 150, 14],⟨areaIndex (0,4,5),false,(682169/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[38, 14, 1, 4, 94],⟨areaIndex (0,5,9),true,(31213/100000)⟩⟩, .regular ⟨.polynomial 57,[39, 144, 11, 21, 37],⟨areaIndex (0,5,8),true,(5717/40000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 142, 26, 149, 24],⟨areaIndex (2,5,8),true,(95793/500000)⟩⟩, .regular ⟨.polynomial 9,[11, 144, 5, 9, 10],⟨areaIndex (3,4,7),true,(37531/250000)⟩⟩,
   .regular ⟨.polynomial 58,[46, 2, 155, 21, 19, 172, 40],⟨areaIndex (0,3,8),true,(118869/500000)⟩⟩, .regular ⟨.polynomial 16,[11, 161, 146, 20, 10, 162, 40],⟨areaIndex (5,7,9),true,(232333/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(232333/1000000)⟩, ⟨areaIndex (0,3,8),true,(118869/500000)⟩, ⟨areaIndex (3,4,7),true,(37531/250000)⟩,
   ⟨areaIndex (2,5,8),true,(95793/500000)⟩, ⟨areaIndex (0,5,8),true,(5717/40000)⟩, ⟨areaIndex (0,5,9),true,(31213/100000)⟩,
   ⟨areaIndex (0,4,5),false,(682169/1000000)⟩, ⟨areaIndex (0,3,5),true,(439781/1000000)⟩, ⟨areaIndex (3,7,9),true,(6609/62500)⟩,
   ⟨areaIndex (0,3,7),true,(94639/1000000)⟩, ⟨areaIndex (2,5,9),true,(148491/1000000)⟩, ⟨areaIndex (4,5,9),true,(1239/3125)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[14, 53, 146, 48, 153, 55, 42],⟨areaIndex (3,7,8),true,(30301/200000)⟩⟩, .regular ⟨.polynomial 19,[22, 148, 11, 3, 163, 13, 134],⟨areaIndex (2,4,7),true,(29473/200000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 151, 23, 176, 46, 158, 29],⟨areaIndex (0,3,5),true,(6904/15625)⟩⟩, .regular ⟨.polynomial 48,[22, 152, 24, 177, 47, 159, 146],⟨areaIndex (2,4,8),true,(38113/250000)⟩⟩,
   .regular ⟨.polynomial 59,[24, 178, 9, 160, 21, 153, 147],⟨areaIndex (4,8,9),true,(36417/250000)⟩⟩, .regular ⟨.polynomial 50,[24, 5, 2, 163, 49, 13, 105],⟨areaIndex (0,7,9),true,(7073/40000)⟩⟩,
   .regular ⟨.polynomial 60,[37, 15, 169],⟨areaIndex (0,2,3),true,(188461/500000)⟩⟩, .regular ⟨.polynomial 23,[8, 11, 160],⟨areaIndex (0,3,5),true,(473663/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 2, 16],⟨areaIndex (0,3,9),true,(47151/125000)⟩⟩, .regular ⟨.polynomial 51,[183, 13, 158],⟨areaIndex (0,4,5),true,(13157/40000)⟩⟩,
   .regular ⟨.polynomial 26,[173, 8, 12],⟨areaIndex (2,3,4),true,(390489/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 14, 160],⟨areaIndex (2,4,5),true,(218519/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(218519/500000)⟩, ⟨areaIndex (2,3,4),true,(390489/1000000)⟩, ⟨areaIndex (0,4,5),true,(13157/40000)⟩,
   ⟨areaIndex (0,3,9),true,(47151/125000)⟩, ⟨areaIndex (0,3,5),true,(473663/1000000)⟩, ⟨areaIndex (0,2,3),true,(188461/500000)⟩,
   ⟨areaIndex (0,7,9),true,(7073/40000)⟩, ⟨areaIndex (4,8,9),true,(36417/250000)⟩, ⟨areaIndex (2,4,8),true,(38113/250000)⟩,
   ⟨areaIndex (0,3,5),true,(6904/15625)⟩, ⟨areaIndex (2,4,7),true,(29473/200000)⟩, ⟨areaIndex (3,7,8),true,(30301/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 62,[14, 20, 159],⟨areaIndex (3,4,9),true,(87217/250000)⟩⟩, .regular ⟨.polynomial 52,[166, 12, 159],⟨areaIndex (3,5,7),true,(67501/200000)⟩⟩,
   .regular ⟨.polynomial 63,[147, 22, 14],⟨areaIndex (3,5,7),false,(47603/100000)⟩⟩, .regular ⟨.polynomial 28,[30],⟨areaIndex (1,2,5),true,(18599/50000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (0,2,5),true,(13157/40000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (2,4,5),false,(609511/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (2,3,4),false,(281481/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[25, 168, 23, 193, 50, 17, 49],⟨areaIndex (2,7,8),true,(17277/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[26, 169, 24, 194, 11, 7, 40],⟨areaIndex (3,8,9),true,(40299/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[161, 184, 189, 45, 187, 17, 177],⟨areaIndex (4,7,8),true,(50483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[3, 24, 20, 185, 5, 14, 12],⟨areaIndex (0,5,7),true,(91703/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[123, 9, 53, 186, 123],⟨areaIndex (2,5,7),false,(95299/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(95299/200000)⟩, ⟨areaIndex (0,5,7),true,(91703/250000)⟩, ⟨areaIndex (4,7,8),true,(50483/500000)⟩,
   ⟨areaIndex (3,8,9),true,(40299/100000)⟩, ⟨areaIndex (2,7,8),true,(17277/100000)⟩, ⟨areaIndex (2,3,4),false,(281481/500000)⟩,
   ⟨areaIndex (2,4,5),false,(609511/1000000)⟩, ⟨areaIndex (0,2,5),true,(13157/40000)⟩, ⟨areaIndex (1,2,5),true,(18599/50000)⟩,
   ⟨areaIndex (3,5,7),false,(47603/100000)⟩, ⟨areaIndex (3,5,7),true,(67501/200000)⟩, ⟨areaIndex (3,4,9),true,(87217/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[124, 10, 54, 187, 13, 181],⟨areaIndex (3,4,7),true,(154841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[125, 11, 55, 188, 187, 45],⟨areaIndex (3,7,9),true,(54089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 175, 29, 22, 184, 173, 26],⟨areaIndex (7,8,9),true,(2557/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[161, 174, 1, 2, 48, 15, 37],⟨areaIndex (2,5,7),true,(305159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[13, 174, 27, 181, 20, 5],⟨areaIndex (0,5,8),true,(821/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[14, 175, 28, 182, 18, 11, 27],⟨areaIndex (2,4,8),false,(133139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[15, 176, 29, 183, 51, 2],⟨areaIndex (2,5,8),true,(208869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[16, 177, 30, 184, 51, 31],⟨areaIndex (5,8,9),true,(185569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[165, 32, 6, 18, 25, 15, 210],⟨areaIndex (0,2,7),true,(3209/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[166, 33, 7, 19, 48, 17, 203],⟨areaIndex (1,2,7),true,(209687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, false⟩,[167, 34, 8, 20, 191, 21],⟨areaIndex (3,4,7),true,(39247/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[168, 35, 9, 21, 168],⟨areaIndex (3,5,7),false,(118399/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(118399/250000)⟩, ⟨areaIndex (3,4,7),true,(39247/250000)⟩, ⟨areaIndex (1,2,7),true,(209687/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(3209/15625)⟩, ⟨areaIndex (5,8,9),true,(185569/1000000)⟩, ⟨areaIndex (2,5,8),true,(208869/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(133139/500000)⟩, ⟨areaIndex (0,5,8),true,(821/5000)⟩, ⟨areaIndex (2,5,7),true,(305159/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(2557/20000)⟩, ⟨areaIndex (3,7,9),true,(54089/500000)⟩, ⟨areaIndex (3,4,7),true,(154841/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[169, 36, 10, 22, 169],⟨areaIndex (5,7,9),false,(46053/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[170, 5, 16, 190, 170],⟨areaIndex (3,8,9),false,(267769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 11, 12, 37, 59, 7, 48],⟨areaIndex (2,5,7),true,(307619/1000000)⟩⟩, .regular ⟨.polynomial 32,[19, 185],⟨areaIndex (2,3,5),true,(38631/50000)⟩⟩,
   .regular ⟨.polynomial 33,[186, 13],⟨areaIndex (3,5,9),true,(7277/10000)⟩⟩, .regular ⟨.polynomial 34,[8, 50, 204],⟨areaIndex (0,2,3),true,(78603/200000)⟩⟩,
   .regular ⟨.polynomial 53,[43, 13, 195],⟨areaIndex (0,3,5),true,(247469/500000)⟩⟩, .regular ⟨.polynomial 54,[52, 37, 17],⟨areaIndex (0,3,9),true,(189821/500000)⟩⟩,
   .regular ⟨.polynomial 35,[218, 15, 193],⟨areaIndex (0,4,5),true,(1751/5000)⟩⟩, .regular ⟨.polynomial 36,[11, 213, 208],⟨areaIndex (1,2,3),true,(395687/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[209, 44, 11],⟨areaIndex (2,3,4),true,(397353/1000000)⟩⟩, .regular ⟨.polynomial 39,[196, 25, 193],⟨areaIndex (4,5,7),true,(143483/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(143483/500000)⟩, ⟨areaIndex (2,3,4),true,(397353/1000000)⟩, ⟨areaIndex (1,2,3),true,(395687/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(1751/5000)⟩, ⟨areaIndex (0,3,9),true,(189821/500000)⟩, ⟨areaIndex (0,3,5),true,(247469/500000)⟩,
   ⟨areaIndex (0,2,3),true,(78603/200000)⟩, ⟨areaIndex (3,5,9),true,(7277/10000)⟩, ⟨areaIndex (2,3,5),true,(38631/50000)⟩,
   ⟨areaIndex (2,5,7),true,(307619/1000000)⟩, ⟨areaIndex (3,8,9),false,(267769/500000)⟩, ⟨areaIndex (5,7,9),false,(46053/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[197, 43, 16],⟨areaIndex (4,5,9),true,(424237/1000000)⟩⟩, .regular ⟨.polynomial 41,[33, 211, 219, 9, 189],⟨areaIndex (2,5,9),true,(76691/500000)⟩⟩,
   .regular ⟨.polynomial 55,[233, 36, 7, 218, 189],⟨areaIndex (0,3,7),true,(52429/500000)⟩⟩, .regular ⟨.polynomial 44,[194, 33, 34, 208, 11],⟨areaIndex (0,4,5),false,(327369/500000)⟩⟩,
   .regular ⟨.polynomial 56,[35, 11, 9, 2, 152],⟨areaIndex (0,5,9),true,(869/2500)⟩⟩, .regular ⟨.polynomial 57,[36, 202, 8, 22, 35],⟨areaIndex (0,5,8),true,(34039/200000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 200, 15, 207, 18],⟨areaIndex (2,5,8),true,(106063/500000)⟩⟩, .regular ⟨.polynomial 65,[218, 55, 213, 41, 31],⟨areaIndex (3,7,9),true,(55609/500000)⟩⟩,
   .regular ⟨.polynomial 66,[17, 203, 214, 8, 19],⟨areaIndex (2,4,7),true,(150089/1000000)⟩⟩, .regular ⟨.polynomial 9,[43, 204, 1, 9, 20],⟨areaIndex (3,4,7),true,(171823/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[8, 205, 216, 9, 21],⟨areaIndex (2,4,9),true,(72903/500000)⟩⟩, .regular ⟨.polynomial 16,[11, 221, 206, 19, 10, 222, 40],⟨areaIndex (5,7,9),true,(61281/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(61281/250000)⟩, ⟨areaIndex (2,4,9),true,(72903/500000)⟩, ⟨areaIndex (3,4,7),true,(171823/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(150089/1000000)⟩, ⟨areaIndex (3,7,9),true,(55609/500000)⟩, ⟨areaIndex (2,5,8),true,(106063/500000)⟩,
   ⟨areaIndex (0,5,8),true,(34039/200000)⟩, ⟨areaIndex (0,5,9),true,(869/2500)⟩, ⟨areaIndex (0,4,5),false,(327369/500000)⟩,
   ⟨areaIndex (0,3,7),true,(52429/500000)⟩, ⟨areaIndex (2,5,9),true,(76691/500000)⟩, ⟨areaIndex (4,5,9),true,(424237/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 46,[46, 56, 206, 13, 213, 3, 42],⟨areaIndex (3,7,8),true,(83973/500000)⟩⟩, .regular ⟨.polynomial 68,[208, 21, 219, 218, 2, 47, 194],⟨areaIndex (2,4,7),true,(159331/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 211, 22, 236, 45, 218, 32],⟨areaIndex (0,3,5),true,(130497/250000)⟩⟩, .regular ⟨.polynomial 48,[21, 212, 23, 237, 46, 219, 206],⟨areaIndex (2,4,8),true,(157923/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[23, 238, 11, 220, 20, 213, 207],⟨areaIndex (4,8,9),true,(19217/125000)⟩⟩, .regular ⟨.polynomial 50,[23, 5, 2, 223, 48, 9, 165],⟨areaIndex (0,7,9),true,(200071/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[33, 15, 229],⟨areaIndex (0,2,3),true,(201617/500000)⟩⟩, .regular ⟨.polynomial 61,[16, 1, 11],⟨areaIndex (0,3,9),true,(416147/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[242, 14, 217],⟨areaIndex (0,4,5),true,(71239/200000)⟩⟩, .regular ⟨.polynomial 26,[232, 7, 11],⟨areaIndex (2,3,4),true,(212077/500000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 15, 219],⟨areaIndex (2,4,5),true,(463049/1000000)⟩⟩, .regular ⟨.polynomial 62,[13, 15, 218],⟨areaIndex (3,4,9),true,(376041/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(376041/1000000)⟩, ⟨areaIndex (2,4,5),true,(463049/1000000)⟩, ⟨areaIndex (2,3,4),true,(212077/500000)⟩,
   ⟨areaIndex (0,4,5),true,(71239/200000)⟩, ⟨areaIndex (0,3,9),true,(416147/1000000)⟩, ⟨areaIndex (0,2,3),true,(201617/500000)⟩,
   ⟨areaIndex (0,7,9),true,(200071/1000000)⟩, ⟨areaIndex (4,8,9),true,(19217/125000)⟩, ⟨areaIndex (2,4,8),true,(157923/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(130497/250000)⟩, ⟨areaIndex (2,4,7),true,(159331/1000000)⟩, ⟨areaIndex (3,7,8),true,(83973/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 52,[225, 11, 218],⟨areaIndex (3,5,7),true,(176973/500000)⟩⟩, .regular ⟨.polynomial 63,[206, 17, 13],⟨areaIndex (3,5,7),false,(91553/200000)⟩⟩,
   .regular ⟨.polynomial 63,[1, 207, 18],⟨areaIndex (5,7,9),false,(348943/1000000)⟩⟩, .regular ⟨.polynomial 28,[29],⟨areaIndex (1,2,5),true,(395687/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (0,2,5),true,(71239/200000)⟩⟩, .regular ⟨.polynomial 31,[7],⟨areaIndex (2,4,5),false,(287923/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (2,3,4),false,(536951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[27, 228, 25, 253, 46, 17, 40],⟨areaIndex (2,7,8),true,(93467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[28, 229, 26, 254, 12, 8, 39],⟨areaIndex (3,8,9),true,(431687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 23, 19, 244, 41, 10],⟨areaIndex (2,5,7),true,(309461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[182, 9, 0, 245, 12, 239],⟨areaIndex (3,4,7),true,(10941/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[5, 232, 28, 19, 5],⟨areaIndex (2,5,8),false,(324923/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(324923/1000000)⟩, ⟨areaIndex (3,4,7),true,(10941/62500)⟩, ⟨areaIndex (2,5,7),true,(309461/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(431687/1000000)⟩, ⟨areaIndex (2,7,8),true,(93467/500000)⟩, ⟨areaIndex (2,3,4),false,(536951/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(287923/500000)⟩, ⟨areaIndex (0,2,5),true,(71239/200000)⟩, ⟨areaIndex (1,2,5),true,(395687/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(348943/1000000)⟩, ⟨areaIndex (3,5,7),false,(91553/200000)⟩, ⟨areaIndex (3,5,7),true,(176973/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,4,7, true⟩,[6, 233, 29, 20, 22, 36],⟨areaIndex (4,7,8),true,(104431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 234, 30, 21, 243, 232, 25],⟨areaIndex (7,8,9),true,(134719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[220, 233, 30, 3, 46, 15, 36],⟨areaIndex (2,5,7),true,(63277/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[13, 233, 26, 240, 47, 0],⟨areaIndex (2,5,8),true,(221243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[14, 234, 27, 241, 47, 28],⟨areaIndex (5,8,9),true,(197639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[222, 29, 33, 16, 22, 12, 267],⟨areaIndex (0,2,7),true,(111183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, false⟩,[223, 30, 34, 17, 247, 18],⟨areaIndex (3,4,7),true,(88097/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[224, 2, 10, 244, 224],⟨areaIndex (3,8,9),false,(130867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 6, 36, 31, 52, 4, 42],⟨areaIndex (2,5,7),true,(163583/500000)⟩⟩, .regular ⟨.polynomial 32,[13, 239],⟨areaIndex (2,3,5),true,(24587/31250)⟩⟩,
   .regular ⟨.polynomial 34,[4, 43, 257],⟨areaIndex (0,2,3),true,(6566/15625)⟩⟩, .regular ⟨.polynomial 64,[258, 33, 4],⟨areaIndex (2,3,4),true,(17141/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(17141/40000)⟩, ⟨areaIndex (0,2,3),true,(6566/15625)⟩, ⟨areaIndex (2,3,5),true,(24587/31250)⟩,
   ⟨areaIndex (2,5,7),true,(163583/500000)⟩, ⟨areaIndex (3,8,9),false,(130867/250000)⟩, ⟨areaIndex (3,4,7),true,(88097/500000)⟩,
   ⟨areaIndex (0,2,7),true,(111183/500000)⟩, ⟨areaIndex (5,8,9),true,(197639/1000000)⟩, ⟨areaIndex (2,5,8),true,(221243/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(63277/200000)⟩, ⟨areaIndex (7,8,9),true,(134719/1000000)⟩, ⟨areaIndex (4,7,8),true,(104431/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[245, 11, 242],⟨areaIndex (4,5,7),true,(290431/1000000)⟩⟩, .regular ⟨.polynomial 40,[246, 32, 8],⟨areaIndex (4,5,9),true,(711/1600)⟩⟩,
   .regular ⟨.polynomial 41,[22, 260, 268, 4, 238],⟨areaIndex (2,5,9),true,(158457/1000000)⟩⟩, .regular ⟨.polynomial 69,[3, 248, 35, 256, 21],⟨areaIndex (3,4,8),true,(11839/125000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 246, 7, 253, 26],⟨areaIndex (2,5,8),true,(226311/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 248, 259, 4, 26],⟨areaIndex (2,4,7),true,(164601/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[3, 249, 260, 4, 27],⟨areaIndex (2,4,9),true,(80333/500000)⟩⟩, .regular ⟨.polynomial 46,[30, 39, 249, 7, 256, 1, 25],⟨areaIndex (3,7,8),true,(96429/500000)⟩⟩,
   .regular ⟨.polynomial 68,[251, 10, 262, 261, 1, 31, 237],⟨areaIndex (2,4,7),true,(85177/500000)⟩⟩, .regular ⟨.polynomial 48,[10, 254, 11, 279, 28, 5, 248],⟨areaIndex (2,4,8),true,(165869/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[10, 252, 1, 259, 269, 255, 22],⟨areaIndex (3,4,7),true,(19803/100000)⟩⟩, .regular ⟨.polynomial 26,[270, 2, 0],⟨areaIndex (2,3,4),true,(57673/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(57673/125000)⟩, ⟨areaIndex (3,4,7),true,(19803/100000)⟩, ⟨areaIndex (2,4,8),true,(165869/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(85177/500000)⟩, ⟨areaIndex (3,7,8),true,(96429/500000)⟩, ⟨areaIndex (2,4,9),true,(80333/500000)⟩,
   ⟨areaIndex (2,4,7),true,(164601/1000000)⟩, ⟨areaIndex (2,5,8),true,(226311/1000000)⟩, ⟨areaIndex (3,4,8),true,(11839/125000)⟩,
   ⟨areaIndex (2,5,9),true,(158457/1000000)⟩, ⟨areaIndex (4,5,9),true,(711/1600)⟩, ⟨areaIndex (4,5,7),true,(290431/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 27,[2, 7, 257],⟨areaIndex (2,4,5),true,(24259/50000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,4,5),false,(67327/125000)⟩⟩,
   .regular ⟨.polynomial 31,[1],⟨areaIndex (2,3,4),false,(25741/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[0, 4, 6, 274, 211, 268],⟨areaIndex (3,5,7),false,(106557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[0, 258, 8, 265, 4, 2, 7],⟨areaIndex (2,4,8),false,(165731/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(165731/1000000)⟩, ⟨areaIndex (3,5,7),false,(106557/250000)⟩, ⟨areaIndex (2,3,4),false,(25741/50000)⟩,
   ⟨areaIndex (2,4,5),false,(67327/125000)⟩, ⟨areaIndex (2,4,5),true,(24259/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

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
  exact false_of_endpoints (l := 7) (u := 0)
    (index := areaIndex (2,4,8)) (low := (165869/1000000))
    (high := (165731/1000000)) hb21
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmmpmStage0
