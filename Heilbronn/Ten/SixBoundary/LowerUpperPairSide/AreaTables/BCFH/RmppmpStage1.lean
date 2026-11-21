module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(67847/125000)), ((21139/200000),(201211/500000)), ((586263/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((586263/1000000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((34337/100000),(148353/200000)), ((68529/500000),(135277/250000)), ((45971/200000),(328393/500000)), ((90967/200000),(220267/250000)), ((29739/40000),(1)), ((119863/1000000),(335757/500000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(128098445197/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(945477541/1000000000)⟩,
   ⟨areaIndex (1,5,8),false,(32210774113/50000000000)⟩, ⟨areaIndex (1,2,8),false,(85450600247/125000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(749785160603/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(13497929707/15625000000)⟩,
   ⟨areaIndex (0,1,4),false,(16562395857/25000000000)⟩, ⟨areaIndex (0,1,3),false,(5385529301/7812500000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(2127070293/15625000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(586263/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(202451449037/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(20412165273/125000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (128098445197/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (945477541/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (32210774113/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (85450600247/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (749785160603/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (13497929707/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (16562395857/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (5385529301/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (2127070293/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (586263/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (202451449037/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (20412165273/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 4 1 3 5 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 7 0 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 1 3 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 5 0 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 1 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 1 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 0 2 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,5,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 1 3 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 1 3 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 4 8 0 1 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,2,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,2,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,2,3,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 3 7 0 1 2 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 21, 15],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[49, 37, 46, 42, 13],⟨areaIndex (0,2,5),true,(15183/125000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 32, 47, 35, 15],⟨areaIndex (1,2,5),true,(119403/1000000)⟩⟩, .regular ⟨.polynomial 3,[27, 23, 26, 25, 3],⟨areaIndex (2,4,7),true,(114273/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 20, 34, 25, 6],⟨areaIndex (1,5,8),true,(95293/500000)⟩⟩, .regular ⟨.polynomial 5,[29, 21, 26, 24, 7],⟨areaIndex (4,5,8),true,(95707/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 0, 41, 27, 5],⟨areaIndex (0,5,8),true,(103319/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 42, 23, 53, 2, 45, 15],⟨areaIndex (1,3,8),true,(125653/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 0, 28, 38, 29, 37, 15],⟨areaIndex (5,7,8),true,(135441/1000000)⟩⟩, .regular ⟨.polynomial 9,[35, 53, 46, 41, 7, 38, 20],⟨areaIndex (1,5,7),true,(1841/15625)⟩⟩,
   .regular ⟨.polynomial 10,[57, 6, 39, 51, 54, 37, 16],⟨areaIndex (0,3,7),true,(13711/125000)⟩⟩, .regular ⟨.polynomial 11,[49, 32, 29, 9, 46, 37, 12],⟨areaIndex (0,3,8),true,(32277/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(32277/250000)⟩, ⟨areaIndex (0,3,7),true,(13711/125000)⟩, ⟨areaIndex (1,5,7),true,(1841/15625)⟩,
   ⟨areaIndex (5,7,8),true,(135441/1000000)⟩, ⟨areaIndex (1,3,8),true,(125653/1000000)⟩, ⟨areaIndex (0,5,8),true,(103319/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(95707/1000000)⟩, ⟨areaIndex (1,5,8),true,(95293/500000)⟩, ⟨areaIndex (2,4,7),true,(114273/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(119403/1000000)⟩, ⟨areaIndex (0,2,5),true,(15183/125000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 33, 30, 9, 40, 38, 13],⟨areaIndex (1,3,8),true,(137389/1000000)⟩⟩, .regular ⟨.polynomial 13,[43, 33, 29, 45, 0, 35, 16],⟨areaIndex (2,3,7),true,(120751/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 30, 49, 40, 53, 33, 23],⟨areaIndex (2,4,8),true,(4119/25000)⟩⟩, .regular ⟨.polynomial 15,[42, 6, 34, 35, 41, 29, 16],⟨areaIndex (3,7,8),true,(3163/31250)⟩⟩,
   .regular ⟨.polynomial 16,[4, 9, 32],⟨areaIndex (0,3,5),true,(325427/1000000)⟩⟩, .regular ⟨.polynomial 17,[52, 10, 11],⟨areaIndex (0,4,5),true,(146013/500000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 47, 4],⟨areaIndex (1,2,3),true,(306751/1000000)⟩⟩, .regular ⟨.polynomial 19,[41, 39, 10],⟨areaIndex (2,5,8),true,(321441/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[36, 4, 11],⟨areaIndex (3,5,7),true,(329657/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 35, 12],⟨areaIndex (4,5,7),true,(81037/250000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(306751/1000000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (0,2,5),true,(146013/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(146013/500000)⟩, ⟨areaIndex (1,2,5),true,(306751/1000000)⟩, ⟨areaIndex (4,5,7),true,(81037/250000)⟩,
   ⟨areaIndex (3,5,7),true,(329657/1000000)⟩, ⟨areaIndex (2,5,8),true,(321441/1000000)⟩, ⟨areaIndex (1,2,3),true,(306751/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(146013/500000)⟩, ⟨areaIndex (0,3,5),true,(325427/1000000)⟩, ⟨areaIndex (3,7,8),true,(3163/31250)⟩,
   ⟨areaIndex (2,4,8),true,(4119/25000)⟩, ⟨areaIndex (2,3,7),true,(120751/1000000)⟩, ⟨areaIndex (1,3,8),true,(137389/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[35, 45, 59, 65, 63, 52, 43],⟨areaIndex (3,4,7),true,(101503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[35, 42, 19, 14, 70, 55, 16],⟨areaIndex (1,7,8),true,(96641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[35, 21, 20, 62, 74, 58, 57],⟨areaIndex (1,3,8),true,(217111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[36, 22, 21, 63, 70, 55, 54],⟨areaIndex (2,3,8),true,(55687/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[37, 23, 22, 64, 18, 3, 8],⟨areaIndex (3,7,8),true,(129859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[37, 16, 59, 62, 73, 69, 18],⟨areaIndex (0,7,8),true,(122763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[38, 17, 60, 63, 59, 16, 49],⟨areaIndex (4,7,8),true,(12827/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[36, 52, 5, 64, 63, 59, 50],⟨areaIndex (3,4,7),true,(53057/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 12, 55, 19, 81, 80, 78],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 50, 14, 5, 82, 81, 79],⟨areaIndex (0,1,8),true,(30183/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[10, 51, 15, 6, 11, 18],⟨areaIndex (0,5,8),true,(72637/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(72637/500000)⟩, ⟨areaIndex (0,1,8),true,(30183/250000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(53057/500000)⟩, ⟨areaIndex (4,7,8),true,(12827/125000)⟩, ⟨areaIndex (0,7,8),true,(122763/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(129859/1000000)⟩, ⟨areaIndex (2,3,8),true,(55687/250000)⟩, ⟨areaIndex (1,3,8),true,(217111/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(96641/1000000)⟩, ⟨areaIndex (3,4,7),true,(101503/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[11, 52, 16, 7, 43, 41],⟨areaIndex (1,2,8),false,(166827/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[12, 53, 17, 8, 64, 38],⟨areaIndex (2,4,8),false,(27299/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[13, 54, 18, 9, 13],⟨areaIndex (2,5,8),false,(147813/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[40, 17, 61, 35, 80, 15],⟨areaIndex (0,2,7),true,(99699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 31, 60, 62, 64, 25],⟨areaIndex (2,4,7),true,(135077/1000000)⟩⟩, .regular ⟨.polynomial 25,[61, 11],⟨areaIndex (2,3,5),true,(729709/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[62, 10],⟨areaIndex (2,4,5),true,(351233/500000)⟩⟩, .regular ⟨.polynomial 27,[3, 12, 63],⟨areaIndex (0,2,8),true,(157731/500000)⟩⟩,
   .regular ⟨.polynomial 28,[32, 8, 60],⟨areaIndex (0,3,5),true,(183691/500000)⟩⟩, .regular ⟨.polynomial 29,[61, 15, 36],⟨areaIndex (3,5,7),true,(3583/10000)⟩⟩,
   .regular ⟨.polynomial 30,[87, 68, 22, 5, 47],⟨areaIndex (0,2,7),true,(106591/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 67, 18, 69, 8],⟨areaIndex (2,3,7),true,(29963/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(29963/200000)⟩, ⟨areaIndex (0,2,7),true,(106591/1000000)⟩, ⟨areaIndex (3,5,7),true,(3583/10000)⟩,
   ⟨areaIndex (0,3,5),true,(183691/500000)⟩, ⟨areaIndex (0,2,8),true,(157731/500000)⟩, ⟨areaIndex (2,4,5),true,(351233/500000)⟩,
   ⟨areaIndex (2,3,5),true,(729709/1000000)⟩, ⟨areaIndex (2,4,7),true,(135077/1000000)⟩, ⟨areaIndex (0,2,7),true,(99699/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(147813/250000)⟩, ⟨areaIndex (2,4,8),false,(27299/62500)⟩, ⟨areaIndex (1,2,8),false,(166827/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[5, 68, 33, 70, 9],⟨areaIndex (2,4,7),true,(17051/125000)⟩⟩, .regular ⟨.polynomial 32,[90, 67, 84, 76, 11],⟨areaIndex (0,3,4),true,(150041/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[26, 66, 5, 30, 25],⟨areaIndex (0,5,8),true,(160143/1000000)⟩⟩, .regular ⟨.polynomial 34,[28, 5, 81, 73, 26],⟨areaIndex (1,5,7),true,(183321/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 68, 32, 71, 27],⟨areaIndex (4,5,8),true,(104987/1000000)⟩⟩, .regular ⟨.polynomial 8,[75, 25, 73, 83, 33, 82, 60],⟨areaIndex (5,7,8),true,(19173/125000)⟩⟩,
   .regular ⟨.polynomial 10,[101, 5, 83, 95, 20, 81, 60],⟨areaIndex (0,3,7),true,(57899/500000)⟩⟩, .regular ⟨.polynomial 11,[5, 35, 73, 31, 90, 13, 56],⟨areaIndex (0,3,8),true,(162493/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[87, 78, 23, 33, 85, 13, 31],⟨areaIndex (1,4,7),true,(124627/1000000)⟩⟩, .regular ⟨.polynomial 36,[86, 37, 27, 34, 29, 79, 32],⟨areaIndex (1,7,8),true,(99139/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[99, 74, 93, 16, 14, 77, 67],⟨areaIndex (2,4,8),true,(86193/500000)⟩⟩, .regular ⟨.polynomial 37,[106, 6, 89, 94, 104, 77, 68],⟨areaIndex (1,4,8),true,(47147/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(47147/500000)⟩, ⟨areaIndex (2,4,8),true,(86193/500000)⟩, ⟨areaIndex (1,7,8),true,(99139/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(124627/1000000)⟩, ⟨areaIndex (0,3,8),true,(162493/1000000)⟩, ⟨areaIndex (0,3,7),true,(57899/500000)⟩,
   ⟨areaIndex (5,7,8),true,(19173/125000)⟩, ⟨areaIndex (4,5,8),true,(104987/1000000)⟩, ⟨areaIndex (1,5,7),true,(183321/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(160143/1000000)⟩, ⟨areaIndex (0,3,4),true,(150041/1000000)⟩, ⟨areaIndex (2,4,7),true,(17051/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[13, 29, 80],⟨areaIndex (0,2,8),true,(161177/500000)⟩⟩, .regular ⟨.polynomial 16,[5, 10, 77],⟨areaIndex (0,3,5),true,(103909/250000)⟩⟩,
   .regular ⟨.polynomial 17,[97, 11, 9],⟨areaIndex (0,4,5),true,(35813/100000)⟩⟩, .regular ⟨.polynomial 18,[95, 92, 15],⟨areaIndex (1,2,3),true,(67163/200000)⟩⟩,
   .regular ⟨.polynomial 39,[96, 6, 84],⟨areaIndex (1,2,8),true,(285139/1000000)⟩⟩, .regular ⟨.polynomial 19,[87, 85, 11],⟨areaIndex (2,5,8),true,(42423/125000)⟩⟩,
   .regular ⟨.polynomial 20,[82, 36, 12],⟨areaIndex (3,5,7),true,(376243/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 35, 13],⟨areaIndex (4,5,7),true,(360987/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(67163/200000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(35813/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[78, 17, 19, 105, 117, 101, 100],⟨areaIndex (1,3,8),true,(217209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[79, 18, 20, 106, 37, 14, 19],⟨areaIndex (1,7,8),true,(57879/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(57879/500000)⟩, ⟨areaIndex (1,3,8),true,(217209/1000000)⟩, ⟨areaIndex (0,2,5),true,(35813/100000)⟩,
   ⟨areaIndex (1,2,5),true,(67163/200000)⟩, ⟨areaIndex (4,5,7),true,(360987/1000000)⟩, ⟨areaIndex (3,5,7),true,(376243/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(42423/125000)⟩, ⟨areaIndex (1,2,8),true,(285139/1000000)⟩, ⟨areaIndex (1,2,3),true,(67163/200000)⟩,
   ⟨areaIndex (0,4,5),true,(35813/100000)⟩, ⟨areaIndex (0,3,5),true,(103909/250000)⟩, ⟨areaIndex (0,2,8),true,(161177/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[80, 19, 21, 107, 114, 99, 30],⟨areaIndex (2,3,8),true,(115227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[81, 20, 22, 108, 18, 40, 6],⟨areaIndex (3,7,8),true,(139801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[81, 26, 103, 106, 39, 13, 18],⟨areaIndex (0,7,8),true,(76673/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[82, 27, 104, 107, 15, 16, 93],⟨areaIndex (4,7,8),true,(103917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[39, 96, 4, 108, 107, 103, 94],⟨areaIndex (3,4,7),true,(107163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[52, 93, 11, 4, 125, 124, 122],⟨areaIndex (0,1,8),true,(3057/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[53, 94, 12, 5, 8, 16],⟨areaIndex (0,5,8),true,(38449/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[54, 95, 13, 6, 86, 84],⟨areaIndex (1,2,8),false,(83211/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[55, 96, 14, 7, 107, 81],⟨areaIndex (2,4,8),false,(417001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[56, 97, 15, 8, 56],⟨areaIndex (2,5,8),false,(291773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[83, 14, 104, 33, 123, 12],⟨areaIndex (0,2,7),true,(5863/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 29, 103, 105, 14, 18],⟨areaIndex (1,2,7),true,(98961/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(98961/1000000)⟩, ⟨areaIndex (0,2,7),true,(5863/50000)⟩, ⟨areaIndex (2,5,8),false,(291773/500000)⟩,
   ⟨areaIndex (2,4,8),false,(417001/1000000)⟩, ⟨areaIndex (1,2,8),false,(83211/125000)⟩, ⟨areaIndex (0,5,8),true,(38449/200000)⟩,
   ⟨areaIndex (0,1,8),true,(3057/25000)⟩, ⟨areaIndex (3,4,7),true,(107163/1000000)⟩, ⟨areaIndex (4,7,8),true,(103917/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(76673/500000)⟩, ⟨areaIndex (3,7,8),true,(139801/1000000)⟩, ⟨areaIndex (2,3,8),true,(115227/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 30, 104, 106, 41, 25],⟨areaIndex (2,4,7),true,(5577/40000)⟩⟩, .regular ⟨.polynomial 25,[105, 11],⟨areaIndex (2,3,5),true,(739651/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[106, 10],⟨areaIndex (2,4,5),true,(703767/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 12, 107],⟨areaIndex (0,2,8),true,(181803/500000)⟩⟩,
   .regular ⟨.polynomial 28,[32, 9, 104],⟨areaIndex (0,3,5),true,(223869/500000)⟩⟩, .regular ⟨.polynomial 40,[5, 17, 109],⟨areaIndex (1,2,8),true,(307719/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[106, 16, 36],⟨areaIndex (3,5,7),true,(77237/200000)⟩⟩, .regular ⟨.polynomial 30,[132, 113, 21, 6, 92],⟨areaIndex (0,2,7),true,(59243/500000)⟩⟩,
   .regular ⟨.polynomial 41,[23, 112, 2, 114, 10],⟨areaIndex (1,2,7),true,(641/6250)⟩⟩, .regular ⟨.polynomial 31,[7, 113, 20, 115, 11],⟨areaIndex (2,3,7),true,(77303/500000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 114, 35, 116, 12],⟨areaIndex (2,4,7),true,(8727/62500)⟩⟩, .regular ⟨.polynomial 32,[136, 113, 130, 122, 14],⟨areaIndex (0,3,4),true,(157159/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(157159/1000000)⟩, ⟨areaIndex (2,4,7),true,(8727/62500)⟩, ⟨areaIndex (2,3,7),true,(77303/500000)⟩,
   ⟨areaIndex (1,2,7),true,(641/6250)⟩, ⟨areaIndex (0,2,7),true,(59243/500000)⟩, ⟨areaIndex (3,5,7),true,(77237/200000)⟩,
   ⟨areaIndex (1,2,8),true,(307719/1000000)⟩, ⟨areaIndex (0,3,5),true,(223869/500000)⟩, ⟨areaIndex (0,2,8),true,(181803/500000)⟩,
   ⟨areaIndex (2,4,5),true,(703767/1000000)⟩, ⟨areaIndex (2,3,5),true,(739651/1000000)⟩, ⟨areaIndex (2,4,7),true,(5577/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[26, 112, 7, 30, 71],⟨areaIndex (0,5,8),true,(204257/1000000)⟩⟩, .regular ⟨.polynomial 34,[28, 6, 127, 119, 72],⟨areaIndex (1,5,7),true,(205127/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 114, 32, 117, 73],⟨areaIndex (4,5,8),true,(1337/12500)⟩⟩, .regular ⟨.polynomial 8,[121, 28, 119, 129, 33, 128, 106],⟨areaIndex (5,7,8),true,(77901/500000)⟩⟩,
   .regular ⟨.polynomial 10,[147, 5, 129, 141, 66, 127, 106],⟨areaIndex (0,3,7),true,(11651/100000)⟩⟩, .regular ⟨.polynomial 11,[5, 35, 119, 31, 136, 15, 102],⟨areaIndex (0,3,8),true,(17631/100000)⟩⟩,
   .regular ⟨.polynomial 35,[133, 124, 25, 33, 131, 15, 77],⟨areaIndex (1,4,7),true,(128549/1000000)⟩⟩, .regular ⟨.polynomial 14,[144, 119, 138, 17, 15, 122, 112],⟨areaIndex (2,4,8),true,(178523/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[151, 5, 134, 139, 149, 122, 113],⟨areaIndex (1,4,8),true,(47339/500000)⟩⟩, .regular ⟨.polynomial 38,[13, 30, 125],⟨areaIndex (0,2,8),true,(11401/31250)⟩⟩,
   .regular ⟨.polynomial 16,[4, 9, 122],⟨areaIndex (0,3,5),true,(473567/1000000)⟩⟩, .regular ⟨.polynomial 17,[142, 10, 8],⟨areaIndex (0,4,5),true,(404217/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(404217/1000000)⟩, ⟨areaIndex (0,3,5),true,(473567/1000000)⟩, ⟨areaIndex (0,2,8),true,(11401/31250)⟩,
   ⟨areaIndex (1,4,8),true,(47339/500000)⟩, ⟨areaIndex (2,4,8),true,(178523/1000000)⟩, ⟨areaIndex (1,4,7),true,(128549/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(17631/100000)⟩, ⟨areaIndex (0,3,7),true,(11651/100000)⟩, ⟨areaIndex (5,7,8),true,(77901/500000)⟩,
   ⟨areaIndex (4,5,8),true,(1337/12500)⟩, ⟨areaIndex (1,5,7),true,(205127/1000000)⟩, ⟨areaIndex (0,5,8),true,(204257/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 18,[15, 137, 14],⟨areaIndex (1,2,3),true,(175083/500000)⟩⟩, .regular ⟨.polynomial 39,[16, 37, 129],⟨areaIndex (1,2,8),true,(155659/500000)⟩⟩,
   .regular ⟨.polynomial 19,[132, 130, 10],⟨areaIndex (2,5,8),true,(170901/500000)⟩⟩, .regular ⟨.polynomial 20,[127, 37, 11],⟨areaIndex (3,5,7),true,(388603/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 36, 12],⟨areaIndex (4,5,7),true,(366679/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(175083/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(404217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[123, 16, 18, 150, 162, 146, 145],⟨areaIndex (1,3,8),true,(217231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[124, 17, 19, 151, 82, 13, 18],⟨areaIndex (1,7,8),true,(120747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[125, 18, 20, 152, 159, 144, 31],⟨areaIndex (2,3,8),true,(116187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[126, 19, 21, 153, 17, 41, 6],⟨areaIndex (3,7,8),true,(17773/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[126, 25, 148, 26, 41, 13, 17],⟨areaIndex (0,7,8),true,(162767/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(162767/1000000)⟩, ⟨areaIndex (3,7,8),true,(17773/125000)⟩, ⟨areaIndex (2,3,8),true,(116187/500000)⟩,
   ⟨areaIndex (1,7,8),true,(120747/1000000)⟩, ⟨areaIndex (1,3,8),true,(217231/1000000)⟩, ⟨areaIndex (0,2,5),true,(404217/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(175083/500000)⟩, ⟨areaIndex (4,5,7),true,(366679/1000000)⟩, ⟨areaIndex (3,5,7),true,(388603/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(170901/500000)⟩, ⟨areaIndex (1,2,8),true,(155659/500000)⟩, ⟨areaIndex (1,2,3),true,(175083/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[127, 26, 149, 27, 15, 16, 138],⟨areaIndex (4,7,8),true,(52417/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[41, 141, 4, 28, 152, 148, 139],⟨areaIndex (3,4,7),true,(26847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[97, 138, 11, 4, 170, 169, 167],⟨areaIndex (0,1,8),true,(122489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[98, 139, 12, 5, 8, 16],⟨areaIndex (0,5,8),true,(219909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[99, 140, 13, 6, 131, 129],⟨areaIndex (1,2,8),false,(66547/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[100, 141, 14, 7, 152, 126],⟨areaIndex (2,4,8),false,(82867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[101, 142, 15, 8, 101],⟨areaIndex (2,5,8),false,(290813/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[128, 14, 149, 32, 168, 12],⟨areaIndex (0,2,7),true,(125869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 28, 148, 150, 14, 18],⟨areaIndex (1,2,7),true,(105769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 29, 149, 151, 42, 25],⟨areaIndex (2,4,7),true,(5643/40000)⟩⟩,
   .regular ⟨.polynomial 25,[150, 11],⟨areaIndex (2,3,5),true,(371017/500000)⟩⟩, .regular ⟨.polynomial 26,[151, 10],⟨areaIndex (2,4,5),true,(176171/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(176171/250000)⟩, ⟨areaIndex (2,3,5),true,(371017/500000)⟩, ⟨areaIndex (2,4,7),true,(5643/40000)⟩,
   ⟨areaIndex (1,2,7),true,(105769/1000000)⟩, ⟨areaIndex (0,2,7),true,(125869/1000000)⟩, ⟨areaIndex (2,5,8),false,(290813/500000)⟩,
   ⟨areaIndex (2,4,8),false,(82867/200000)⟩, ⟨areaIndex (1,2,8),false,(66547/100000)⟩, ⟨areaIndex (0,5,8),true,(219909/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(122489/1000000)⟩, ⟨areaIndex (3,4,7),true,(26847/250000)⟩, ⟨areaIndex (4,7,8),true,(52417/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[4, 12, 152],⟨areaIndex (0,2,8),true,(95409/250000)⟩⟩, .regular ⟨.polynomial 28,[31, 9, 149],⟨areaIndex (0,3,5),true,(489219/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 17, 154],⟨areaIndex (1,2,8),true,(79879/250000)⟩⟩, .regular ⟨.polynomial 29,[151, 16, 35],⟨areaIndex (3,5,7),true,(195493/500000)⟩⟩,
   .regular ⟨.polynomial 30,[177, 158, 21, 6, 137],⟨areaIndex (0,2,7),true,(126531/1000000)⟩⟩, .regular ⟨.polynomial 41,[23, 157, 2, 159, 10],⟨areaIndex (1,2,7),true,(107079/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 158, 20, 160, 11],⟨areaIndex (2,3,7),true,(38951/250000)⟩⟩, .regular ⟨.polynomial 3,[7, 159, 35, 161, 12],⟨areaIndex (2,4,7),true,(141221/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[181, 158, 175, 167, 14],⟨areaIndex (0,3,4),true,(158171/1000000)⟩⟩, .regular ⟨.polynomial 33,[26, 157, 7, 30, 116],⟨areaIndex (0,5,8),true,(14113/62500)⟩⟩,
   .regular ⟨.polynomial 34,[28, 6, 172, 164, 117],⟨areaIndex (1,5,7),true,(213091/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 159, 32, 162, 118],⟨areaIndex (4,5,8),true,(53651/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(53651/500000)⟩, ⟨areaIndex (1,5,7),true,(213091/1000000)⟩, ⟨areaIndex (0,5,8),true,(14113/62500)⟩,
   ⟨areaIndex (0,3,4),true,(158171/1000000)⟩, ⟨areaIndex (2,4,7),true,(141221/1000000)⟩, ⟨areaIndex (2,3,7),true,(38951/250000)⟩,
   ⟨areaIndex (1,2,7),true,(107079/1000000)⟩, ⟨areaIndex (0,2,7),true,(126531/1000000)⟩, ⟨areaIndex (3,5,7),true,(195493/500000)⟩,
   ⟨areaIndex (1,2,8),true,(79879/250000)⟩, ⟨areaIndex (0,3,5),true,(489219/1000000)⟩, ⟨areaIndex (0,2,8),true,(95409/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 8,[166, 28, 164, 174, 33, 173, 151],⟨areaIndex (5,7,8),true,(156129/1000000)⟩⟩, .regular ⟨.polynomial 10,[192, 5, 174, 186, 111, 172, 151],⟨areaIndex (0,3,7),true,(5843/50000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 35, 164, 31, 181, 15, 147],⟨areaIndex (0,3,8),true,(91123/500000)⟩⟩, .regular ⟨.polynomial 35,[178, 169, 25, 33, 176, 15, 122],⟨areaIndex (1,4,7),true,(65213/500000)⟩⟩,
   .regular ⟨.polynomial 14,[189, 164, 183, 17, 15, 167, 157],⟨areaIndex (2,4,8),true,(4517/25000)⟩⟩, .regular ⟨.polynomial 37,[196, 5, 179, 184, 194, 167, 158],⟨areaIndex (1,4,8),true,(11843/125000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 30, 170],⟨areaIndex (0,2,8),true,(191149/500000)⟩⟩, .regular ⟨.polynomial 16,[4, 9, 167],⟨areaIndex (0,3,5),true,(250527/500000)⟩⟩,
   .regular ⟨.polynomial 17,[187, 10, 8],⟨areaIndex (0,4,5),true,(42611/100000)⟩⟩, .regular ⟨.polynomial 18,[15, 182, 14],⟨areaIndex (1,2,3),true,(355883/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 37, 174],⟨areaIndex (1,2,8),true,(160413/500000)⟩⟩, .regular ⟨.polynomial 19,[177, 175, 10],⟨areaIndex (2,5,8),true,(342129/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(342129/1000000)⟩, ⟨areaIndex (1,2,8),true,(160413/500000)⟩, ⟨areaIndex (1,2,3),true,(355883/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(42611/100000)⟩, ⟨areaIndex (0,3,5),true,(250527/500000)⟩, ⟨areaIndex (0,2,8),true,(191149/500000)⟩,
   ⟨areaIndex (1,4,8),true,(11843/125000)⟩, ⟨areaIndex (2,4,8),true,(4517/25000)⟩, ⟨areaIndex (1,4,7),true,(65213/500000)⟩,
   ⟨areaIndex (0,3,8),true,(91123/500000)⟩, ⟨areaIndex (0,3,7),true,(5843/50000)⟩, ⟨areaIndex (5,7,8),true,(156129/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[172, 37, 11],⟨areaIndex (3,5,7),true,(391313/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 36, 12],⟨areaIndex (4,5,7),true,(73653/200000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(355883/1000000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(42611/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[169, 176, 18, 13, 0, 135],⟨areaIndex (2,5,8),false,(578329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[169, 17, 19, 196, 208, 192, 191],⟨areaIndex (1,3,8),true,(108617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[170, 18, 20, 197, 128, 14, 19],⟨areaIndex (1,7,8),true,(30753/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[171, 19, 21, 198, 205, 190, 32],⟨areaIndex (2,3,8),true,(116393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[172, 20, 22, 199, 18, 42, 7],⟨areaIndex (3,7,8),true,(142729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[172, 26, 194, 27, 42, 14, 18],⟨areaIndex (0,7,8),true,(41631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[173, 27, 195, 28, 16, 17, 184],⟨areaIndex (4,7,8),true,(105141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[42, 187, 4, 29, 198, 194, 185],⟨areaIndex (3,4,7),true,(107479/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(107479/1000000)⟩, ⟨areaIndex (4,7,8),true,(105141/1000000)⟩, ⟨areaIndex (0,7,8),true,(41631/250000)⟩,
   ⟨areaIndex (3,7,8),true,(142729/1000000)⟩, ⟨areaIndex (2,3,8),true,(116393/500000)⟩, ⟨areaIndex (1,7,8),true,(30753/250000)⟩,
   ⟨areaIndex (1,3,8),true,(108617/500000)⟩, ⟨areaIndex (2,5,8),false,(578329/1000000)⟩, ⟨areaIndex (0,2,5),true,(42611/100000)⟩,
   ⟨areaIndex (1,2,5),true,(355883/1000000)⟩, ⟨areaIndex (4,5,7),true,(73653/200000)⟩, ⟨areaIndex (3,5,7),true,(391313/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[143, 184, 12, 4, 216, 215, 213],⟨areaIndex (0,1,8),true,(122517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[144, 185, 13, 5, 9, 17],⟨areaIndex (0,5,8),true,(232693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[145, 186, 14, 6, 177, 175],⟨areaIndex (1,2,8),false,(4159/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[146, 187, 15, 7, 198, 172],⟨areaIndex (2,4,8),false,(16559/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[173, 14, 194, 32, 213, 12],⟨areaIndex (0,2,7),true,(26021/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[12, 28, 193, 195, 14, 18],⟨areaIndex (1,2,7),true,(5441/50000)⟩⟩,
   .regular ⟨.polynomial 25,[194, 9],⟨areaIndex (2,3,5),true,(742579/1000000)⟩⟩, .regular ⟨.polynomial 26,[195, 8],⟨areaIndex (2,4,5),true,(704991/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 10, 196],⟨areaIndex (0,2,8),true,(389629/1000000)⟩⟩, .regular ⟨.polynomial 28,[30, 7, 193],⟨areaIndex (0,3,5),true,(507939/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 15, 198],⟨areaIndex (1,2,8),true,(10151/31250)⟩⟩, .regular ⟨.polynomial 29,[195, 14, 34],⟨areaIndex (3,5,7),true,(195929/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(195929/500000)⟩, ⟨areaIndex (1,2,8),true,(10151/31250)⟩, ⟨areaIndex (0,3,5),true,(507939/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(389629/1000000)⟩, ⟨areaIndex (2,4,5),true,(704991/1000000)⟩, ⟨areaIndex (2,3,5),true,(742579/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(5441/50000)⟩, ⟨areaIndex (0,2,7),true,(26021/200000)⟩, ⟨areaIndex (2,4,8),false,(16559/40000)⟩,
   ⟨areaIndex (1,2,8),false,(4159/6250)⟩, ⟨areaIndex (0,5,8),true,(232693/1000000)⟩, ⟨areaIndex (0,1,8),true,(122517/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[20, 200, 3, 202, 19],⟨areaIndex (0,2,7),true,(131177/1000000)⟩⟩, .regular ⟨.polynomial 41,[22, 201, 2, 203, 20],⟨areaIndex (1,2,7),true,(13683/125000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 202, 18, 204, 21],⟨areaIndex (2,3,7),true,(78423/500000)⟩⟩, .regular ⟨.polynomial 3,[7, 203, 34, 205, 22],⟨areaIndex (2,4,7),true,(142423/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[225, 202, 219, 211, 12],⟨areaIndex (0,3,4),true,(39577/250000)⟩⟩, .regular ⟨.polynomial 33,[25, 201, 7, 29, 160],⟨areaIndex (0,5,8),true,(23529/100000)⟩⟩,
   .regular ⟨.polynomial 34,[27, 6, 216, 208, 161],⟨areaIndex (1,5,7),true,(215897/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 203, 31, 206, 162],⟨areaIndex (4,5,8),true,(107367/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[210, 26, 208, 218, 32, 217, 195],⟨areaIndex (5,7,8),true,(156173/1000000)⟩⟩, .regular ⟨.polynomial 10,[236, 5, 218, 230, 155, 216, 195],⟨areaIndex (0,3,7),true,(58563/500000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 34, 208, 30, 225, 15, 191],⟨areaIndex (0,3,8),true,(7389/40000)⟩⟩, .regular ⟨.polynomial 35,[222, 213, 23, 32, 220, 15, 166],⟨areaIndex (1,4,7),true,(13117/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(13117/100000)⟩, ⟨areaIndex (0,3,8),true,(7389/40000)⟩, ⟨areaIndex (0,3,7),true,(58563/500000)⟩,
   ⟨areaIndex (5,7,8),true,(156173/1000000)⟩, ⟨areaIndex (4,5,8),true,(107367/1000000)⟩, ⟨areaIndex (1,5,7),true,(215897/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(23529/100000)⟩, ⟨areaIndex (0,3,4),true,(39577/250000)⟩, ⟨areaIndex (2,4,7),true,(142423/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(78423/500000)⟩, ⟨areaIndex (1,2,7),true,(13683/125000)⟩, ⟨areaIndex (0,2,7),true,(131177/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 14,[233, 208, 227, 17, 15, 211, 201],⟨areaIndex (2,4,8),true,(90791/500000)⟩⟩, .regular ⟨.polynomial 37,[240, 5, 223, 228, 238, 211, 202],⟨areaIndex (1,4,8),true,(94757/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 4, 11],⟨areaIndex (0,2,3),true,(405149/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 29, 215],⟨areaIndex (0,2,8),true,(390701/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 10, 212],⟨areaIndex (0,3,5),true,(102603/200000)⟩⟩, .regular ⟨.polynomial 17,[232, 11, 9],⟨areaIndex (0,4,5),true,(435657/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[16, 227, 15],⟨areaIndex (1,2,3),true,(35931/100000)⟩⟩, .regular ⟨.polynomial 39,[17, 36, 219],⟨areaIndex (1,2,8),true,(81369/250000)⟩⟩,
   .regular ⟨.polynomial 19,[222, 220, 11],⟨areaIndex (2,5,8),true,(342173/1000000)⟩⟩, .regular ⟨.polynomial 20,[217, 36, 12],⟨areaIndex (3,5,7),true,(195951/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(35931/100000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (0,2,5),true,(435657/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(435657/1000000)⟩, ⟨areaIndex (1,2,5),true,(35931/100000)⟩, ⟨areaIndex (3,5,7),true,(195951/500000)⟩,
   ⟨areaIndex (2,5,8),true,(342173/1000000)⟩, ⟨areaIndex (1,2,8),true,(81369/250000)⟩, ⟨areaIndex (1,2,3),true,(35931/100000)⟩,
   ⟨areaIndex (0,4,5),true,(435657/1000000)⟩, ⟨areaIndex (0,3,5),true,(102603/200000)⟩, ⟨areaIndex (0,2,8),true,(390701/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(405149/1000000)⟩, ⟨areaIndex (1,4,8),true,(94757/1000000)⟩, ⟨areaIndex (2,4,8),true,(90791/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[213, 220, 18, 13, 0, 179],⟨areaIndex (2,5,8),false,(114953/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[213, 17, 19, 240, 252, 236, 235],⟨areaIndex (1,3,8),true,(43447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[214, 18, 20, 241, 172, 14, 19],⟨areaIndex (1,7,8),true,(123933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[215, 19, 21, 242, 12, 234, 32],⟨areaIndex (2,3,8),true,(232909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[216, 20, 22, 243, 18, 40, 6],⟨areaIndex (3,7,8),true,(17863/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[216, 26, 238, 27, 40, 13, 18],⟨areaIndex (0,7,8),true,(168267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[217, 27, 239, 28, 16, 17, 228],⟨areaIndex (4,7,8),true,(105267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[40, 231, 4, 29, 242, 238, 229],⟨areaIndex (3,4,7),true,(21503/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[187, 228, 11, 4, 260, 259, 257],⟨areaIndex (0,1,8),true,(122521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[188, 229, 12, 5, 9, 16],⟨areaIndex (0,5,8),true,(238209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[189, 230, 13, 6, 221, 219],⟨areaIndex (1,2,8),false,(166359/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[190, 231, 14, 7, 242, 216],⟨areaIndex (2,4,8),false,(206963/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(206963/500000)⟩, ⟨areaIndex (1,2,8),false,(166359/250000)⟩, ⟨areaIndex (0,5,8),true,(238209/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(122521/1000000)⟩, ⟨areaIndex (3,4,7),true,(21503/200000)⟩, ⟨areaIndex (4,7,8),true,(105267/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(168267/1000000)⟩, ⟨areaIndex (3,7,8),true,(17863/125000)⟩, ⟨areaIndex (2,3,8),true,(232909/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(123933/1000000)⟩, ⟨areaIndex (1,3,8),true,(43447/200000)⟩, ⟨areaIndex (2,5,8),false,(114953/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[11, 27, 236, 238, 12, 20],⟨areaIndex (0,2,7),true,(133709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[12, 28, 237, 239, 14, 17],⟨areaIndex (1,2,7),true,(110801/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[238, 9],⟨areaIndex (2,3,5),true,(371377/500000)⟩⟩, .regular ⟨.polynomial 26,[239, 8],⟨areaIndex (2,4,5),true,(705117/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 10, 240],⟨areaIndex (0,2,8),true,(12343/31250)⟩⟩, .regular ⟨.polynomial 28,[30, 7, 237],⟨areaIndex (0,3,5),true,(257967/500000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 15, 242],⟨areaIndex (1,2,8),true,(163867/500000)⟩⟩, .regular ⟨.polynomial 29,[239, 14, 34],⟨areaIndex (3,5,7),true,(392077/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 244, 3, 246, 19],⟨areaIndex (0,2,7),true,(84/625)⟩⟩, .regular ⟨.polynomial 41,[22, 245, 2, 247, 20],⟨areaIndex (1,2,7),true,(111167/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 246, 18, 248, 21],⟨areaIndex (2,3,7),true,(157867/1000000)⟩⟩, .regular ⟨.polynomial 32,[268, 245, 262, 254, 11],⟨areaIndex (0,3,4),true,(158327/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(158327/1000000)⟩, ⟨areaIndex (2,3,7),true,(157867/1000000)⟩, ⟨areaIndex (1,2,7),true,(111167/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(84/625)⟩, ⟨areaIndex (3,5,7),true,(392077/1000000)⟩, ⟨areaIndex (1,2,8),true,(163867/500000)⟩,
   ⟨areaIndex (0,3,5),true,(257967/500000)⟩, ⟨areaIndex (0,2,8),true,(12343/31250)⟩, ⟨areaIndex (2,4,5),true,(705117/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(371377/500000)⟩, ⟨areaIndex (1,2,7),true,(110801/1000000)⟩, ⟨areaIndex (0,2,7),true,(133709/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 33,[24, 244, 6, 27, 203],⟨areaIndex (0,5,8),true,(23931/100000)⟩⟩, .regular ⟨.polynomial 34,[26, 5, 259, 251, 204],⟨areaIndex (1,5,7),true,(43493/200000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 246, 29, 249, 205],⟨areaIndex (4,5,8),true,(13423/125000)⟩⟩, .regular ⟨.polynomial 8,[253, 25, 251, 261, 30, 260, 238],⟨areaIndex (5,7,8),true,(156179/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 31, 250, 28, 267, 13, 233],⟨areaIndex (0,3,8),true,(92883/500000)⟩⟩, .regular ⟨.polynomial 35,[264, 255, 21, 30, 262, 13, 208],⟨areaIndex (1,4,7),true,(131603/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[275, 250, 269, 15, 13, 253, 243],⟨areaIndex (2,4,8),true,(91083/500000)⟩⟩, .regular ⟨.polynomial 44,[283, 11, 31, 264, 280, 8, 240],⟨areaIndex (0,3,7),true,(118137/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[283, 5, 266, 271, 281, 254, 245],⟨areaIndex (1,4,8),true,(2369/25000)⟩⟩, .regular ⟨.polynomial 43,[12, 1, 10],⟨areaIndex (0,2,3),true,(102601/250000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 28, 258],⟨areaIndex (0,2,8),true,(395667/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 10, 255],⟨areaIndex (0,3,5),true,(129519/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(129519/250000)⟩, ⟨areaIndex (0,2,8),true,(395667/1000000)⟩, ⟨areaIndex (0,2,3),true,(102601/250000)⟩,
   ⟨areaIndex (1,4,8),true,(2369/25000)⟩, ⟨areaIndex (0,3,7),true,(118137/1000000)⟩, ⟨areaIndex (2,4,8),true,(91083/500000)⟩,
   ⟨areaIndex (1,4,7),true,(131603/1000000)⟩, ⟨areaIndex (0,3,8),true,(92883/500000)⟩, ⟨areaIndex (5,7,8),true,(156179/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(13423/125000)⟩, ⟨areaIndex (1,5,7),true,(43493/200000)⟩, ⟨areaIndex (0,5,8),true,(23931/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 17,[275, 11, 9],⟨areaIndex (0,4,5),true,(219847/500000)⟩⟩, .regular ⟨.polynomial 18,[15, 270, 14],⟨areaIndex (1,2,3),true,(181017/500000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 35, 262],⟨areaIndex (1,2,8),true,(3281/10000)⟩⟩, .regular ⟨.polynomial 19,[265, 263, 11],⟨areaIndex (2,5,8),true,(342179/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[260, 35, 12],⟨areaIndex (3,5,7),true,(392083/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(181017/500000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (0,2,5),true,(219847/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[256, 263, 18, 14, 0, 222],⟨areaIndex (2,5,8),false,(286633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[256, 17, 19, 283, 214, 14, 18],⟨areaIndex (1,7,8),true,(124411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[257, 18, 20, 284, 11, 276, 30],⟨areaIndex (2,3,8),true,(3651/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[258, 19, 21, 285, 14, 38, 5],⟨areaIndex (3,7,8),true,(143093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[258, 24, 280, 25, 38, 12, 18],⟨areaIndex (0,7,8),true,(84627/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(84627/500000)⟩, ⟨areaIndex (3,7,8),true,(143093/1000000)⟩, ⟨areaIndex (2,3,8),true,(3651/15625)⟩,
   ⟨areaIndex (1,7,8),true,(124411/1000000)⟩, ⟨areaIndex (2,5,8),false,(286633/500000)⟩, ⟨areaIndex (0,2,5),true,(219847/500000)⟩,
   ⟨areaIndex (1,2,5),true,(181017/500000)⟩, ⟨areaIndex (3,5,7),true,(392083/1000000)⟩, ⟨areaIndex (2,5,8),true,(342179/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(3281/10000)⟩, ⟨areaIndex (1,2,3),true,(181017/500000)⟩, ⟨areaIndex (0,4,5),true,(219847/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[259, 25, 281, 26, 15, 17, 270],⟨areaIndex (4,7,8),true,(105349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[38, 273, 4, 27, 284, 280, 271],⟨areaIndex (3,4,7),true,(53767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[229, 270, 10, 4, 7, 14],⟨areaIndex (0,5,8),true,(30067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[230, 271, 11, 5, 282, 256],⟨areaIndex (2,4,8),false,(2587/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 24, 276, 278, 9, 17],⟨areaIndex (0,2,7),true,(135519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 25, 277, 279, 11, 14],⟨areaIndex (1,2,7),true,(111959/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[278, 7],⟨areaIndex (2,3,5),true,(742943/1000000)⟩⟩, .regular ⟨.polynomial 26,[279, 6],⟨areaIndex (2,4,5),true,(705199/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 8, 280],⟨areaIndex (0,2,8),true,(397773/1000000)⟩⟩, .regular ⟨.polynomial 28,[28, 6, 277],⟨areaIndex (0,3,5),true,(259651/500000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 13, 282],⟨areaIndex (1,2,8),true,(32937/100000)⟩⟩, .regular ⟨.polynomial 29,[279, 12, 31],⟨areaIndex (3,5,7),true,(24517/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(24517/62500)⟩, ⟨areaIndex (1,2,8),true,(32937/100000)⟩, ⟨areaIndex (0,3,5),true,(259651/500000)⟩,
   ⟨areaIndex (0,2,8),true,(397773/1000000)⟩, ⟨areaIndex (2,4,5),true,(705199/1000000)⟩, ⟨areaIndex (2,3,5),true,(742943/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(111959/1000000)⟩, ⟨areaIndex (0,2,7),true,(135519/1000000)⟩, ⟨areaIndex (2,4,8),false,(2587/6250)⟩,
   ⟨areaIndex (0,5,8),true,(30067/125000)⟩, ⟨areaIndex (3,4,7),true,(53767/500000)⟩, ⟨areaIndex (4,7,8),true,(105349/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[17, 284, 3, 286, 16],⟨areaIndex (0,2,7),true,(6793/50000)⟩⟩, .regular ⟨.polynomial 41,[19, 285, 2, 287, 17],⟨areaIndex (1,2,7),true,(22433/200000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 286, 16, 288, 18],⟨areaIndex (2,3,7),true,(158433/1000000)⟩⟩, .regular ⟨.polynomial 32,[308, 285, 302, 294, 11],⟨areaIndex (0,3,4),true,(158329/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 284, 6, 24, 243],⟨areaIndex (0,5,8),true,(120499/500000)⟩⟩, .regular ⟨.polynomial 34,[23, 5, 299, 291, 244],⟨areaIndex (1,5,7),true,(1367/6250)⟩⟩,
   .regular ⟨.polynomial 5,[10, 286, 26, 289, 245],⟨areaIndex (4,5,8),true,(107393/1000000)⟩⟩, .regular ⟨.polynomial 8,[293, 65, 291, 301, 27, 300, 278],⟨areaIndex (5,7,8),true,(7809/50000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 28, 290, 25, 307, 13, 273],⟨areaIndex (0,3,8),true,(93107/500000)⟩⟩, .regular ⟨.polynomial 35,[304, 295, 19, 27, 302, 13, 248],⟨areaIndex (1,4,7),true,(65971/500000)⟩⟩,
   .regular ⟨.polynomial 14,[315, 290, 309, 15, 13, 293, 283],⟨areaIndex (2,4,8),true,(182481/1000000)⟩⟩, .regular ⟨.polynomial 44,[323, 11, 28, 304, 320, 8, 280],⟨areaIndex (0,3,7),true,(14839/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(14839/125000)⟩, ⟨areaIndex (2,4,8),true,(182481/1000000)⟩, ⟨areaIndex (1,4,7),true,(65971/500000)⟩,
   ⟨areaIndex (0,3,8),true,(93107/500000)⟩, ⟨areaIndex (5,7,8),true,(7809/50000)⟩, ⟨areaIndex (4,5,8),true,(107393/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(1367/6250)⟩, ⟨areaIndex (0,5,8),true,(120499/500000)⟩, ⟨areaIndex (0,3,4),true,(158329/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(158433/1000000)⟩, ⟨areaIndex (1,2,7),true,(22433/200000)⟩, ⟨areaIndex (0,2,7),true,(6793/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[323, 5, 306, 311, 321, 294, 285],⟨areaIndex (1,4,8),true,(47381/500000)⟩⟩, .regular ⟨.polynomial 43,[12, 1, 10],⟨areaIndex (0,2,3),true,(82601/200000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 26, 298],⟨areaIndex (0,2,8),true,(199057/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 10, 295],⟨areaIndex (0,3,5),true,(130053/250000)⟩⟩,
   .regular ⟨.polynomial 17,[315, 11, 9],⟨areaIndex (0,4,5),true,(441391/1000000)⟩⟩, .regular ⟨.polynomial 18,[15, 310, 14],⟨areaIndex (1,2,3),true,(181799/500000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 33, 302],⟨areaIndex (1,2,8),true,(41197/125000)⟩⟩, .regular ⟨.polynomial 19,[305, 303, 11],⟨areaIndex (2,5,8),true,(17109/50000)⟩⟩,
   .regular ⟨.polynomial 20,[300, 33, 12],⟨areaIndex (3,5,7),true,(392273/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(181799/500000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (0,2,5),true,(441391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[296, 303, 18, 14, 0, 262],⟨areaIndex (2,5,8),false,(4581/8000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(4581/8000)⟩, ⟨areaIndex (0,2,5),true,(441391/1000000)⟩, ⟨areaIndex (1,2,5),true,(181799/500000)⟩,
   ⟨areaIndex (3,5,7),true,(392273/1000000)⟩, ⟨areaIndex (2,5,8),true,(17109/50000)⟩, ⟨areaIndex (1,2,8),true,(41197/125000)⟩,
   ⟨areaIndex (1,2,3),true,(181799/500000)⟩, ⟨areaIndex (0,4,5),true,(441391/1000000)⟩, ⟨areaIndex (0,3,5),true,(130053/250000)⟩,
   ⟨areaIndex (0,2,8),true,(199057/500000)⟩, ⟨areaIndex (0,2,3),true,(82601/200000)⟩, ⟨areaIndex (1,4,8),true,(47381/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[296, 17, 19, 323, 254, 14, 18],⟨areaIndex (1,7,8),true,(124733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[297, 18, 20, 324, 11, 316, 30],⟨areaIndex (2,3,8),true,(4681/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[298, 19, 21, 325, 14, 36, 5],⟨areaIndex (3,7,8),true,(143209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[298, 24, 320, 25, 78, 12, 18],⟨areaIndex (0,7,8),true,(84873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[299, 25, 321, 26, 15, 17, 310],⟨areaIndex (4,7,8),true,(105393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[78, 313, 4, 27, 324, 320, 311],⟨areaIndex (3,4,7),true,(53773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[269, 310, 10, 4, 7, 14],⟨areaIndex (0,5,8),true,(60379/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[270, 311, 11, 5, 322, 296],⟨areaIndex (2,4,8),false,(413919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 24, 316, 318, 9, 17],⟨areaIndex (0,2,7),true,(136343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 25, 317, 319, 11, 14],⟨areaIndex (1,2,7),true,(56289/500000)⟩⟩,
   .regular ⟨.polynomial 25,[318, 7],⟨areaIndex (2,3,5),true,(743059/1000000)⟩⟩, .regular ⟨.polynomial 26,[319, 6],⟨areaIndex (2,4,5),true,(705243/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(705243/1000000)⟩, ⟨areaIndex (2,3,5),true,(743059/1000000)⟩, ⟨areaIndex (1,2,7),true,(56289/500000)⟩,
   ⟨areaIndex (0,2,7),true,(136343/1000000)⟩, ⟨areaIndex (2,4,8),false,(413919/1000000)⟩, ⟨areaIndex (0,5,8),true,(60379/250000)⟩,
   ⟨areaIndex (3,4,7),true,(53773/500000)⟩, ⟨areaIndex (4,7,8),true,(105393/1000000)⟩, ⟨areaIndex (0,7,8),true,(84873/500000)⟩,
   ⟨areaIndex (3,7,8),true,(143209/1000000)⟩, ⟨areaIndex (2,3,8),true,(4681/20000)⟩, ⟨areaIndex (1,7,8),true,(124733/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 27,[3, 8, 320],⟨areaIndex (0,2,8),true,(399089/1000000)⟩⟩, .regular ⟨.polynomial 28,[28, 6, 317],⟨areaIndex (0,3,5),true,(52073/100000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 13, 322],⟨areaIndex (1,2,8),true,(330311/1000000)⟩⟩, .regular ⟨.polynomial 29,[319, 12, 31],⟨areaIndex (3,5,7),true,(392389/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 324, 3, 326, 16],⟨areaIndex (0,2,7),true,(68251/500000)⟩⟩, .regular ⟨.polynomial 41,[19, 325, 2, 327, 17],⟨areaIndex (1,2,7),true,(112697/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 326, 16, 328, 18],⟨areaIndex (2,3,7),true,(39673/250000)⟩⟩, .regular ⟨.polynomial 32,[348, 325, 342, 334, 11],⟨areaIndex (0,3,4),true,(15833/100000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 324, 6, 24, 283],⟨areaIndex (0,5,8),true,(241711/1000000)⟩⟩, .regular ⟨.polynomial 34,[23, 5, 339, 331, 284],⟨areaIndex (1,5,7),true,(219443/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 326, 26, 329, 285],⟨areaIndex (4,5,8),true,(53699/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 27, 329, 24, 346, 12, 312],⟨areaIndex (0,3,8),true,(37281/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(37281/200000)⟩, ⟨areaIndex (4,5,8),true,(53699/500000)⟩, ⟨areaIndex (1,5,7),true,(219443/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(241711/1000000)⟩, ⟨areaIndex (0,3,4),true,(15833/100000)⟩, ⟨areaIndex (2,3,7),true,(39673/250000)⟩,
   ⟨areaIndex (1,2,7),true,(112697/1000000)⟩, ⟨areaIndex (0,2,7),true,(68251/500000)⟩, ⟨areaIndex (3,5,7),true,(392389/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(330311/1000000)⟩, ⟨areaIndex (0,3,5),true,(52073/100000)⟩, ⟨areaIndex (0,2,8),true,(399089/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 35,[343, 334, 18, 26, 341, 12, 287],⟨areaIndex (1,4,7),true,(132137/1000000)⟩⟩, .regular ⟨.polynomial 14,[354, 329, 348, 14, 12, 332, 322],⟨areaIndex (2,4,8),true,(182633/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[362, 10, 27, 343, 359, 7, 319],⟨areaIndex (0,3,7),true,(118961/1000000)⟩⟩, .regular ⟨.polynomial 37,[362, 4, 345, 350, 360, 333, 324],⟨areaIndex (1,4,8),true,(94763/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 1, 9],⟨areaIndex (0,2,3),true,(82831/200000)⟩⟩, .regular ⟨.polynomial 38,[12, 25, 337],⟨areaIndex (0,2,8),true,(24953/62500)⟩⟩,
   .regular ⟨.polynomial 16,[6, 9, 334],⟨areaIndex (0,3,5),true,(130279/250000)⟩⟩, .regular ⟨.polynomial 17,[354, 10, 8],⟨areaIndex (0,4,5),true,(442109/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 349, 13],⟨areaIndex (1,2,3),true,(364389/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 32, 341],⟨areaIndex (1,2,8),true,(33043/100000)⟩⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (1,2,5),true,(364389/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(442109/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(442109/1000000)⟩, ⟨areaIndex (1,2,5),true,(364389/1000000)⟩, ⟨areaIndex (1,2,8),true,(33043/100000)⟩,
   ⟨areaIndex (1,2,3),true,(364389/1000000)⟩, ⟨areaIndex (0,4,5),true,(442109/1000000)⟩, ⟨areaIndex (0,3,5),true,(130279/250000)⟩,
   ⟨areaIndex (0,2,8),true,(24953/62500)⟩, ⟨areaIndex (0,2,3),true,(82831/200000)⟩, ⟨areaIndex (1,4,8),true,(94763/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(118961/1000000)⟩, ⟨areaIndex (2,4,8),true,(182633/1000000)⟩, ⟨areaIndex (1,4,7),true,(132137/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[333, 340, 15, 12, 0, 299],⟨areaIndex (2,5,8),false,(8943/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[333, 14, 16, 360, 291, 12, 15],⟨areaIndex (1,7,8),true,(124909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[334, 15, 17, 361, 9, 353, 27],⟨areaIndex (2,3,8),true,(9369/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[335, 16, 18, 362, 12, 33, 23],⟨areaIndex (3,7,8),true,(143267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[335, 21, 357, 22, 115, 10, 16],⟨areaIndex (0,7,8),true,(169977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[336, 22, 358, 23, 13, 15, 347],⟨areaIndex (4,7,8),true,(52707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[115, 350, 4, 24, 361, 357, 348],⟨areaIndex (3,4,7),true,(107553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[306, 347, 47, 4, 7, 12],⟨areaIndex (0,5,8),true,(241931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 60, 352, 354, 8, 14],⟨areaIndex (0,2,7),true,(136709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[8, 61, 353, 355, 10, 11],⟨areaIndex (1,2,7),true,(112899/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[354, 6],⟨areaIndex (2,3,5),true,(743117/1000000)⟩⟩, .regular ⟨.polynomial 26,[355, 5],⟨areaIndex (2,4,5),true,(44079/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(44079/62500)⟩, ⟨areaIndex (2,3,5),true,(743117/1000000)⟩, ⟨areaIndex (1,2,7),true,(112899/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(136709/1000000)⟩, ⟨areaIndex (0,5,8),true,(241931/1000000)⟩, ⟨areaIndex (3,4,7),true,(107553/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(52707/500000)⟩, ⟨areaIndex (0,7,8),true,(169977/1000000)⟩, ⟨areaIndex (3,7,8),true,(143267/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(9369/40000)⟩, ⟨areaIndex (1,7,8),true,(124909/1000000)⟩, ⟨areaIndex (2,5,8),false,(8943/15625)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 27,[3, 7, 356],⟨areaIndex (0,2,8),true,(199843/500000)⟩⟩, .regular ⟨.polynomial 28,[25, 5, 353],⟨areaIndex (0,3,5),true,(65167/125000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 12, 358],⟨areaIndex (1,2,8),true,(41351/125000)⟩⟩, .regular ⟨.polynomial 29,[355, 11, 67],⟨areaIndex (3,5,7),true,(392447/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 360, 3, 362, 15],⟨areaIndex (0,2,7),true,(136781/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 361, 2, 363, 16],⟨areaIndex (1,2,7),true,(353/3125)⟩⟩,
   .regular ⟨.polynomial 31,[7, 362, 15, 364, 17],⟨areaIndex (2,3,7),true,(31761/200000)⟩⟩, .regular ⟨.polynomial 33,[19, 359, 5, 59, 318],⟨areaIndex (0,5,8),true,(121007/500000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 4, 374, 366, 319],⟨areaIndex (1,5,7),true,(219809/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 361, 61, 364, 320],⟨areaIndex (4,5,8),true,(537/5000)⟩⟩,
   .regular ⟨.polynomial 11,[38, 62, 364, 22, 381, 11, 347],⟨areaIndex (0,3,8),true,(186487/1000000)⟩⟩, .regular ⟨.polynomial 35,[378, 369, 16, 24, 376, 11, 322],⟨areaIndex (1,4,7),true,(33059/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(33059/250000)⟩, ⟨areaIndex (0,3,8),true,(186487/1000000)⟩, ⟨areaIndex (4,5,8),true,(537/5000)⟩,
   ⟨areaIndex (1,5,7),true,(219809/1000000)⟩, ⟨areaIndex (0,5,8),true,(121007/500000)⟩, ⟨areaIndex (2,3,7),true,(31761/200000)⟩,
   ⟨areaIndex (1,2,7),true,(353/3125)⟩, ⟨areaIndex (0,2,7),true,(136781/1000000)⟩, ⟨areaIndex (3,5,7),true,(392447/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(41351/125000)⟩, ⟨areaIndex (0,3,5),true,(65167/125000)⟩, ⟨areaIndex (0,2,8),true,(199843/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 14,[389, 364, 383, 13, 11, 367, 357],⟨areaIndex (2,4,8),true,(91351/500000)⟩⟩, .regular ⟨.polynomial 44,[397, 9, 25, 378, 394, 6, 354],⟨areaIndex (0,3,7),true,(119067/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 0, 7],⟨areaIndex (0,2,3),true,(414653/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 22, 371],⟨areaIndex (0,2,8),true,(199879/500000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 8, 368],⟨areaIndex (0,3,5),true,(521501/1000000)⟩⟩, .regular ⟨.polynomial 17,[388, 9, 7],⟨areaIndex (0,4,5),true,(221207/500000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 383, 11],⟨areaIndex (1,2,3),true,(72953/200000)⟩⟩, .regular ⟨.polynomial 39,[13, 29, 375],⟨areaIndex (1,2,8),true,(330869/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (1,2,5),true,(72953/200000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(221207/500000)⟩⟩,
   .regular ⟨.polynomial 45,[22],⟨areaIndex (2,3,4),false,(18421/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[368, 375, 15, 12, 1, 334],⟨areaIndex (2,5,8),false,(114447/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(114447/200000)⟩, ⟨areaIndex (2,3,4),false,(18421/62500)⟩, ⟨areaIndex (0,2,5),true,(221207/500000)⟩,
   ⟨areaIndex (1,2,5),true,(72953/200000)⟩, ⟨areaIndex (1,2,8),true,(330869/1000000)⟩, ⟨areaIndex (1,2,3),true,(72953/200000)⟩,
   ⟨areaIndex (0,4,5),true,(221207/500000)⟩, ⟨areaIndex (0,3,5),true,(521501/1000000)⟩, ⟨areaIndex (0,2,8),true,(199879/500000)⟩,
   ⟨areaIndex (0,2,3),true,(414653/1000000)⟩, ⟨areaIndex (0,3,7),true,(119067/1000000)⟩, ⟨areaIndex (2,4,8),true,(91351/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[368, 14, 16, 395, 326, 12, 15],⟨areaIndex (1,7,8),true,(31249/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[369, 15, 17, 396, 10, 388, 26],⟨areaIndex (2,3,8),true,(117151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[370, 16, 18, 397, 12, 31, 22],⟨areaIndex (3,7,8),true,(143293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[370, 20, 392, 21, 150, 11, 16],⟨areaIndex (0,7,8),true,(170083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[371, 21, 393, 22, 48, 15, 382],⟨areaIndex (4,7,8),true,(6589/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[340, 381, 81, 3, 7, 12],⟨areaIndex (0,5,8),true,(242107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[6, 94, 386, 388, 8, 14],⟨areaIndex (0,2,7),true,(13687/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 95, 387, 389, 10, 11],⟨areaIndex (1,2,7),true,(56527/500000)⟩⟩,
   .regular ⟨.polynomial 25,[388, 5],⟨areaIndex (2,3,5),true,(743143/1000000)⟩⟩, .regular ⟨.polynomial 26,[389, 4],⟨areaIndex (2,4,5),true,(352637/500000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 6, 390],⟨areaIndex (0,2,8),true,(399953/1000000)⟩⟩, .regular ⟨.polynomial 28,[24, 5, 387],⟨areaIndex (0,3,5),true,(260797/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(260797/500000)⟩, ⟨areaIndex (0,2,8),true,(399953/1000000)⟩, ⟨areaIndex (2,4,5),true,(352637/500000)⟩,
   ⟨areaIndex (2,3,5),true,(743143/1000000)⟩, ⟨areaIndex (1,2,7),true,(56527/500000)⟩, ⟨areaIndex (0,2,7),true,(13687/100000)⟩,
   ⟨areaIndex (0,5,8),true,(242107/1000000)⟩, ⟨areaIndex (4,7,8),true,(6589/62500)⟩, ⟨areaIndex (0,7,8),true,(170083/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(143293/1000000)⟩, ⟨areaIndex (2,3,8),true,(117151/500000)⟩, ⟨areaIndex (1,7,8),true,(31249/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 40,[4, 11, 392],⟨areaIndex (1,2,8),true,(6621/20000)⟩⟩, .regular ⟨.polynomial 29,[389, 10, 101],⟨areaIndex (3,5,7),true,(392473/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 394, 3, 396, 14],⟨areaIndex (0,2,7),true,(68451/500000)⟩⟩, .regular ⟨.polynomial 41,[18, 395, 2, 397, 15],⟨areaIndex (1,2,7),true,(28271/250000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 396, 14, 398, 16],⟨areaIndex (2,3,7),true,(79427/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 394, 402, 396, 18],⟨areaIndex (3,5,9),true,(263833/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[20, 394, 6, 94, 353],⟨areaIndex (0,5,8),true,(121071/500000)⟩⟩, .regular ⟨.polynomial 5,[9, 395, 95, 398, 354],⟨areaIndex (4,5,8),true,(107401/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[72, 96, 398, 22, 415, 11, 381],⟨areaIndex (0,3,8),true,(93261/500000)⟩⟩, .regular ⟨.polynomial 14,[422, 397, 416, 12, 10, 400, 390],⟨areaIndex (2,4,8),true,(182733/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[430, 8, 24, 411, 427, 5, 387],⟨areaIndex (0,3,7),true,(119113/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 0, 6],⟨areaIndex (0,2,3),true,(414869/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(414869/1000000)⟩, ⟨areaIndex (0,3,7),true,(119113/1000000)⟩, ⟨areaIndex (2,4,8),true,(182733/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93261/500000)⟩, ⟨areaIndex (4,5,8),true,(107401/1000000)⟩, ⟨areaIndex (0,5,8),true,(121071/500000)⟩,
   ⟨areaIndex (3,5,9),true,(263833/1000000)⟩, ⟨areaIndex (2,3,7),true,(79427/500000)⟩, ⟨areaIndex (1,2,7),true,(28271/250000)⟩,
   ⟨areaIndex (0,2,7),true,(68451/500000)⟩, ⟨areaIndex (3,5,7),true,(392473/1000000)⟩, ⟨areaIndex (1,2,8),true,(6621/20000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 38,[9, 20, 404],⟨areaIndex (0,2,8),true,(79997/200000)⟩⟩, .regular ⟨.polynomial 16,[4, 6, 401],⟨areaIndex (0,3,5),true,(8151/15625)⟩⟩,
   .regular ⟨.polynomial 17,[421, 7, 6],⟨areaIndex (0,4,5),true,(442543/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 416, 10],⟨areaIndex (1,2,3),true,(182469/500000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 27, 408],⟨areaIndex (1,2,8),true,(8277/25000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (1,2,5),true,(182469/500000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(442543/1000000)⟩⟩, .regular ⟨.polynomial 45,[21],⟨areaIndex (2,3,4),false,(147363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[401, 408, 13, 11, 1, 367],⟨areaIndex (2,5,8),false,(286093/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[401, 13, 14, 428, 9, 420, 24],⟨areaIndex (2,3,8),true,(46867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[369, 410, 110, 0, 3, 8],⟨areaIndex (0,5,8),true,(121091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[2, 123, 415, 417, 5, 6],⟨areaIndex (1,2,7),true,(56563/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(56563/500000)⟩, ⟨areaIndex (0,5,8),true,(121091/500000)⟩, ⟨areaIndex (2,3,8),true,(46867/200000)⟩,
   ⟨areaIndex (2,5,8),false,(286093/500000)⟩, ⟨areaIndex (2,3,4),false,(147363/500000)⟩, ⟨areaIndex (0,2,5),true,(442543/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(182469/500000)⟩, ⟨areaIndex (1,2,8),true,(8277/25000)⟩, ⟨areaIndex (1,2,3),true,(182469/500000)⟩,
   ⟨areaIndex (0,4,5),true,(442543/1000000)⟩, ⟨areaIndex (0,3,5),true,(8151/15625)⟩, ⟨areaIndex (0,2,8),true,(79997/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 124, 416, 418, 26, 14],⟨areaIndex (2,4,7),true,(144331/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(144331/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(442543/1000000)⟩, ⟨areaIndex (0,2,8),true,(79997/200000)⟩, ⟨areaIndex (0,3,5),true,(8151/15625)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(121091/500000)⟩, ⟨areaIndex (1,2,7),true,(56563/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(147363/500000)⟩, ⟨areaIndex (2,4,5),true,(352637/500000)⟩,
   ⟨areaIndex (2,4,7),true,(144331/1000000)⟩, ⟨areaIndex (2,5,8),true,(17109/50000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(263833/1000000)⟩, ⟨areaIndex (4,5,8),true,(107401/1000000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpStage1
