module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppmmmpL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmplStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120281/1000000),(118641/200000)), ((105707/1000000),(525081/1000000)), ((107559/200000),(219709/250000)), ((83193/200000),(887667/1000000)), ((107559/200000),(219709/250000)), ((131769/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((290863/1000000),(45603/62500)), ((213281/1000000),(154569/250000)), ((97499/500000),(437631/1000000)), ((544491/1000000),(907/1000)), ((71/100),(1)), ((120281/1000000),(287917/500000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(142643086699/250000000000)⟩, ⟨areaIndex (2,5,8),false,(28227784271/50000000000)⟩, ⟨areaIndex (2,4,5),false,(219709/250000)⟩,
   ⟨areaIndex (2,3,5),false,(187917574853/200000000000)⟩, ⟨areaIndex (1,5,9),false,(477581342319/500000000000)⟩, ⟨areaIndex (1,4,5),false,(219709/250000)⟩,
   ⟨areaIndex (1,3,5),false,(988125615569/1000000000000)⟩, ⟨areaIndex (0,5,8),false,(384992305689/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(879719/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(193282181771/250000000000)⟩, ⟨areaIndex (0,2,8),false,(148807134679/200000000000)⟩, ⟨areaIndex (0,2,4),false,(219709/250000)⟩,
   ⟨areaIndex (0,2,3),false,(106498600779/125000000000)⟩, ⟨areaIndex (0,1,4),false,(29397209391/40000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(25041/250000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(249498545349/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(107356913301/250000000000)⟩,
   ⟨areaIndex (2,3,4),true,(30291/250000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(107559/200000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (142643086699/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (28227784271/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (219709/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (187917574853/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (477581342319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (219709/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (988125615569/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (384992305689/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (879719/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (193282181771/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (148807134679/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (219709/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (106498600779/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (29397209391/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (25041/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (249498545349/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (107356913301/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (30291/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (107559/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 7 2 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 0 2 4 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 9 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,4,7)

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

def terms18 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,1,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,3,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (0,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,3,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,8) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,5,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 1 7 2 3 4 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 0 3 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 7 2 3 4 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 26, 16],⟨areaIndex (2,4,8),false,(126709/250000)⟩⟩, .regular ⟨.polynomial 1,[53, 44, 51, 49, 14],⟨areaIndex (0,2,5),true,(103359/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 31, 0, 40, 13],⟨areaIndex (1,2,5),true,(106253/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 28, 33, 32, 6],⟨areaIndex (2,4,9),true,(10467/100000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 28, 35, 31, 5],⟨areaIndex (2,3,7),true,(699/6250)⟩⟩, .regular ⟨.polynomial 5,[34, 29, 33, 32, 6],⟨areaIndex (2,4,7),true,(130823/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 22, 48, 35, 15],⟨areaIndex (2,4,8),true,(148173/1000000)⟩⟩, .regular ⟨.polynomial 7,[57, 36, 50, 4, 12],⟨areaIndex (0,2,5),true,(107171/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 24, 50, 34, 7],⟨areaIndex (0,5,8),true,(25597/250000)⟩⟩, .regular ⟨.polynomial 9,[42, 50, 31, 56, 38, 54, 12],⟨areaIndex (0,4,7),true,(108299/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 59, 53, 47, 2, 44, 21],⟨areaIndex (1,5,7),true,(22861/200000)⟩⟩, .regular ⟨.polynomial 11,[44, 25, 33, 34, 40, 29, 14],⟨areaIndex (4,7,9),true,(108299/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(108299/1000000)⟩, ⟨areaIndex (1,5,7),true,(22861/200000)⟩, ⟨areaIndex (0,4,7),true,(108299/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(25597/250000)⟩, ⟨areaIndex (0,2,5),true,(107171/1000000)⟩, ⟨areaIndex (2,4,8),true,(148173/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(130823/1000000)⟩, ⟨areaIndex (2,3,7),true,(699/6250)⟩, ⟨areaIndex (2,4,9),true,(10467/100000)⟩,
   ⟨areaIndex (1,2,5),true,(106253/1000000)⟩, ⟨areaIndex (0,2,5),true,(103359/1000000)⟩, ⟨areaIndex (2,4,8),false,(126709/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[59, 57, 7],⟨areaIndex (0,2,3),true,(3723/12500)⟩⟩, .regular ⟨.polynomial 13,[55, 4, 29],⟨areaIndex (0,4,5),true,(72097/250000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 53, 2],⟨areaIndex (0,4,9),true,(154799/500000)⟩⟩, .regular ⟨.polynomial 15,[52, 49, 9],⟨areaIndex (1,2,4),true,(316823/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[45],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 17,[42],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩,
   .support 18 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [35, 18] ⟨areaIndex (3,5,7),true,(123389/1000000)⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (0,2,5),true,(72097/250000)⟩⟩,
   .regular ⟨.polynomial 20,[42],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 21,[50],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[34, 17, 67, 69, 8, 51, 44],⟨areaIndex (4,5,7),true,(81383/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[35, 18, 68, 70, 65, 16, 44],⟨areaIndex (4,7,8),true,(49511/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49511/500000)⟩, ⟨areaIndex (4,5,7),true,(81383/250000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(72097/250000)⟩, ⟨areaIndex (3,5,7),true,(123389/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,2,4),true,(316823/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(154799/500000)⟩, ⟨areaIndex (0,4,5),true,(72097/250000)⟩, ⟨areaIndex (0,2,3),true,(3723/12500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[36, 19, 69, 71, 15, 50, 43],⟨areaIndex (5,7,8),true,(22907/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[36, 19, 15, 72, 69, 55, 45],⟨areaIndex (3,7,9),true,(120687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[36, 50, 66, 73, 11, 22, 41],⟨areaIndex (4,7,9),true,(30383/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[35, 0, 66, 17, 79, 11, 63],⟨areaIndex (1,2,7),true,(116661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[34, 9, 17, 63, 64, 58, 53],⟨areaIndex (2,7,9),true,(22101/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 10, 56, 24, 81, 80, 79],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[32, 46, 56, 23, 10, 16],⟨areaIndex (0,5,8),true,(12207/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[32, 6, 55, 58, 60, 24],⟨areaIndex (2,4,7),true,(34683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[33, 7, 56, 59, 65, 54, 53],⟨areaIndex (3,4,7),true,(129353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[33, 49, 52, 54, 20, 81, 13],⟨areaIndex (0,2,8),true,(16529/50000)⟩⟩,
   .regular ⟨.polynomial 22,[58, 10],⟨areaIndex (2,4,5),true,(87359/125000)⟩⟩, .regular ⟨.polynomial 23,[5, 80, 70],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(302991/1000000)⟩, ⟨areaIndex (2,4,5),true,(87359/125000)⟩, ⟨areaIndex (0,2,8),true,(16529/50000)⟩,
   ⟨areaIndex (3,4,7),true,(129353/1000000)⟩, ⟨areaIndex (2,4,7),true,(34683/250000)⟩, ⟨areaIndex (0,5,8),true,(12207/100000)⟩,
   ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (2,7,9),true,(22101/200000)⟩, ⟨areaIndex (1,2,7),true,(116661/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(30383/250000)⟩, ⟨areaIndex (3,7,9),true,(120687/1000000)⟩, ⟨areaIndex (5,7,8),true,(22907/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[81, 75, 10],⟨areaIndex (0,3,9),true,(306687/1000000)⟩⟩, .regular ⟨.polynomial 25,[79, 6, 53],⟨areaIndex (0,4,5),true,(30807/100000)⟩⟩,
   .regular ⟨.polynomial 26,[73, 72, 5],⟨areaIndex (1,3,4),true,(315353/1000000)⟩⟩, .regular ⟨.polynomial 27,[66, 63, 14],⟨areaIndex (2,5,8),true,(60107/200000)⟩⟩,
   .regular ⟨.polynomial 28,[67, 11, 54],⟨areaIndex (2,5,9),true,(59301/200000)⟩⟩, .regular ⟨.polynomial 29,[89, 68, 21, 9, 43],⟨areaIndex (0,2,7),true,(20487/200000)⟩⟩,
   .regular ⟨.polynomial 3,[75, 1, 72, 7, 21],⟨areaIndex (2,4,9),true,(139973/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 67, 36, 70, 44],⟨areaIndex (2,4,7),true,(69767/500000)⟩⟩,
   .regular ⟨.polynomial 30,[92, 66, 6, 77, 46],⟨areaIndex (0,3,4),true,(53301/250000)⟩⟩, .regular ⟨.polynomial 31,[10, 65, 2, 67, 27],⟨areaIndex (2,3,4),true,(14431/100000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 62, 8, 6, 48],⟨areaIndex (0,5,8),true,(33967/250000)⟩⟩, .regular ⟨.polynomial 8,[13, 63, 89, 7, 54],⟨areaIndex (2,4,8),true,(76227/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(76227/500000)⟩, ⟨areaIndex (0,5,8),true,(33967/250000)⟩, ⟨areaIndex (2,3,4),true,(14431/100000)⟩,
   ⟨areaIndex (0,3,4),true,(53301/250000)⟩, ⟨areaIndex (2,4,7),true,(69767/500000)⟩, ⟨areaIndex (2,4,9),true,(139973/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(20487/200000)⟩, ⟨areaIndex (2,5,9),true,(59301/200000)⟩, ⟨areaIndex (2,5,8),true,(60107/200000)⟩,
   ⟨areaIndex (1,3,4),true,(315353/1000000)⟩, ⟨areaIndex (0,4,5),true,(30807/100000)⟩, ⟨areaIndex (0,3,9),true,(306687/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 10,[13, 18, 10, 20, 28, 82, 59],⟨areaIndex (1,5,7),true,(82223/500000)⟩⟩, .regular ⟨.polynomial 33,[69, 21, 6, 84, 79, 83, 27],⟨areaIndex (1,7,9),true,(106261/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 77, 17, 30, 95, 15, 29],⟨areaIndex (0,4,7),true,(33877/200000)⟩⟩, .regular ⟨.polynomial 35,[5, 65, 71, 78, 81, 28, 34],⟨areaIndex (3,5,7),true,(171059/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 66, 74, 23, 17, 26, 31],⟨areaIndex (4,7,9),true,(89179/500000)⟩⟩, .regular ⟨.polynomial 12,[11, 98, 48],⟨areaIndex (0,2,3),true,(12291/40000)⟩⟩,
   .regular ⟨.polynomial 13,[96, 7, 70],⟨areaIndex (0,4,5),true,(80467/250000)⟩⟩, .regular ⟨.polynomial 15,[27, 89, 11],⟨areaIndex (1,2,4),true,(69839/200000)⟩⟩,
   .regular ⟨.polynomial 16,[21],⟨areaIndex (2,4,9),false,(37641/125000)⟩⟩, .regular ⟨.polynomial 17,[16],⟨areaIndex (4,5,9),false,(140699/200000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (0,2,5),true,(80467/250000)⟩⟩, .regular ⟨.polynomial 21,[13],⟨areaIndex (2,4,5),false,(85569/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(85569/100000)⟩, ⟨areaIndex (0,2,5),true,(80467/250000)⟩, ⟨areaIndex (4,5,9),false,(140699/200000)⟩,
   ⟨areaIndex (2,4,9),false,(37641/125000)⟩, ⟨areaIndex (1,2,4),true,(69839/200000)⟩, ⟨areaIndex (0,4,5),true,(80467/250000)⟩,
   ⟨areaIndex (0,2,3),true,(12291/40000)⟩, ⟨areaIndex (4,7,9),true,(89179/500000)⟩, ⟨areaIndex (3,5,7),true,(171059/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(33877/200000)⟩, ⟨areaIndex (1,7,9),true,(106261/1000000)⟩, ⟨areaIndex (1,5,7),true,(82223/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[25],⟨areaIndex (2,3,4),false,(37641/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[73, 56, 106, 19, 6, 26, 83],⟨areaIndex (4,5,7),true,(165229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[74, 57, 107, 20, 104, 14, 83],⟨areaIndex (4,7,8),true,(99489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[75, 58, 108, 21, 16, 23, 82],⟨areaIndex (5,7,8),true,(121281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[75, 20, 13, 22, 27, 94, 84],⟨areaIndex (3,7,9),true,(126927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[73, 12, 104, 14, 117, 9, 101],⟨areaIndex (1,2,7),true,(120083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[72, 14, 17, 101, 102, 96, 25],⟨areaIndex (2,7,9),true,(112153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[71, 81, 17, 18, 28, 89, 87],⟨areaIndex (3,4,7),true,(135341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[47, 16, 95, 63, 120, 32, 118],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 85, 29, 21, 10, 14],⟨areaIndex (0,5,8),true,(37007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[71, 6, 94, 97, 35, 22],⟨areaIndex (2,4,7),true,(1753/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[71, 87, 90, 92, 17, 119, 12],⟨areaIndex (0,2,8),true,(347227/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(347227/1000000)⟩, ⟨areaIndex (2,4,7),true,(1753/12500)⟩, ⟨areaIndex (0,5,8),true,(37007/250000)⟩,
   ⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (3,4,7),true,(135341/1000000)⟩, ⟨areaIndex (2,7,9),true,(112153/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(120083/1000000)⟩, ⟨areaIndex (3,7,9),true,(126927/1000000)⟩, ⟨areaIndex (5,7,8),true,(121281/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(99489/1000000)⟩, ⟨areaIndex (4,5,7),true,(165229/500000)⟩, ⟨areaIndex (2,3,4),false,(37641/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[96, 9],⟨areaIndex (2,4,5),true,(699339/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 118, 108],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 24,[119, 113, 9],⟨areaIndex (0,3,9),true,(312927/1000000)⟩⟩, .regular ⟨.polynomial 25,[117, 5, 91],⟨areaIndex (0,4,5),true,(83507/250000)⟩⟩,
   .regular ⟨.polynomial 26,[111, 110, 8],⟨areaIndex (1,3,4),true,(321341/1000000)⟩⟩, .regular ⟨.polynomial 27,[104, 101, 13],⟨areaIndex (2,5,8),true,(307281/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[105, 11, 92],⟨areaIndex (2,5,9),true,(298153/1000000)⟩⟩, .regular ⟨.polynomial 36,[90, 58, 20, 33, 6],⟨areaIndex (0,2,3),false,(839639/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[128, 107, 21, 9, 20],⟨areaIndex (0,2,7),true,(111201/1000000)⟩⟩, .regular ⟨.polynomial 3,[35, 2, 111, 8, 60],⟨areaIndex (2,4,9),true,(74941/500000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 106, 34, 109, 83],⟨areaIndex (2,4,7),true,(35079/250000)⟩⟩, .regular ⟨.polynomial 30,[131, 105, 7, 37, 23],⟨areaIndex (0,3,4),true,(115841/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(115841/500000)⟩, ⟨areaIndex (2,4,7),true,(35079/250000)⟩, ⟨areaIndex (2,4,9),true,(74941/500000)⟩,
   ⟨areaIndex (0,2,7),true,(111201/1000000)⟩, ⟨areaIndex (0,2,3),false,(839639/1000000)⟩, ⟨areaIndex (2,5,9),true,(298153/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(307281/1000000)⟩, ⟨areaIndex (1,3,4),true,(321341/1000000)⟩, ⟨areaIndex (0,4,5),true,(83507/250000)⟩,
   ⟨areaIndex (0,3,9),true,(312927/1000000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (2,4,5),true,(699339/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 31,[11, 104, 2, 106, 26],⟨areaIndex (2,3,4),true,(37973/250000)⟩⟩, .regular ⟨.polynomial 32,[26, 101, 9, 7, 25],⟨areaIndex (0,5,8),true,(38733/250000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 102, 128, 8, 93],⟨areaIndex (2,4,8),true,(31621/200000)⟩⟩, .regular ⟨.polynomial 10,[14, 18, 11, 21, 28, 121, 98],⟨areaIndex (1,5,7),true,(8763/50000)⟩⟩,
   .regular ⟨.polynomial 33,[108, 22, 6, 123, 118, 122, 27],⟨areaIndex (1,7,9),true,(112097/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 116, 21, 30, 134, 16, 68],⟨areaIndex (0,4,7),true,(45127/250000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 104, 110, 117, 120, 28, 33],⟨areaIndex (3,5,7),true,(17769/100000)⟩⟩, .regular ⟨.polynomial 11,[6, 105, 113, 24, 18, 26, 70],⟨areaIndex (4,7,9),true,(23263/125000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 137, 87],⟨areaIndex (0,2,3),true,(316041/1000000)⟩⟩, .regular ⟨.polynomial 13,[135, 7, 109],⟨areaIndex (0,4,5),true,(85233/250000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 128, 11],⟨areaIndex (1,2,4),true,(353399/1000000)⟩⟩, .regular ⟨.polynomial 16,[22],⟨areaIndex (2,4,9),false,(300661/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(300661/1000000)⟩, ⟨areaIndex (1,2,4),true,(353399/1000000)⟩, ⟨areaIndex (0,4,5),true,(85233/250000)⟩,
   ⟨areaIndex (0,2,3),true,(316041/1000000)⟩, ⟨areaIndex (4,7,9),true,(23263/125000)⟩, ⟨areaIndex (3,5,7),true,(17769/100000)⟩,
   ⟨areaIndex (0,4,7),true,(45127/250000)⟩, ⟨areaIndex (1,7,9),true,(112097/1000000)⟩, ⟨areaIndex (1,5,7),true,(8763/50000)⟩,
   ⟨areaIndex (2,4,8),true,(31621/200000)⟩, ⟨areaIndex (0,5,8),true,(38733/250000)⟩, ⟨areaIndex (2,3,4),true,(37973/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 17,[17],⟨areaIndex (4,5,9),false,(701847/1000000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (0,2,5),true,(85233/250000)⟩⟩,
   .regular ⟨.polynomial 21,[13],⟨areaIndex (2,4,5),false,(212027/250000)⟩⟩, .regular ⟨.polynomial 21,[26],⟨areaIndex (2,3,4),false,(300661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[20, 95, 145, 19, 6, 27, 122],⟨areaIndex (4,5,7),true,(166903/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[21, 96, 146, 20, 143, 14, 122],⟨areaIndex (4,7,8),true,(100211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[22, 97, 147, 21, 16, 24, 121],⟨areaIndex (5,7,8),true,(124983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[114, 20, 13, 22, 28, 133, 123],⟨areaIndex (3,7,9),true,(128113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[112, 12, 143, 14, 156, 9, 140],⟨areaIndex (1,2,7),true,(7533/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[111, 14, 17, 140, 141, 135, 26],⟨areaIndex (2,7,9),true,(28077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[110, 120, 17, 18, 29, 128, 126],⟨areaIndex (3,4,7),true,(137061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[86, 16, 134, 102, 159, 33, 157],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(24097/200000)⟩, ⟨areaIndex (3,4,7),true,(137061/1000000)⟩, ⟨areaIndex (2,7,9),true,(28077/250000)⟩,
   ⟨areaIndex (1,2,7),true,(7533/62500)⟩, ⟨areaIndex (3,7,9),true,(128113/1000000)⟩, ⟨areaIndex (5,7,8),true,(124983/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(100211/1000000)⟩, ⟨areaIndex (4,5,7),true,(166903/500000)⟩, ⟨areaIndex (2,3,4),false,(300661/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(212027/250000)⟩, ⟨areaIndex (0,2,5),true,(85233/250000)⟩, ⟨areaIndex (4,5,9),false,(701847/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 124, 30, 21, 10, 14],⟨areaIndex (0,5,8),true,(160909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[110, 6, 133, 136, 36, 22],⟨areaIndex (2,4,7),true,(141247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[110, 126, 129, 131, 17, 158, 12],⟨areaIndex (0,2,8),true,(178121/500000)⟩⟩, .regular ⟨.polynomial 22,[135, 9],⟨areaIndex (2,4,5),true,(700061/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 157, 147],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩, .regular ⟨.polynomial 24,[158, 152, 9],⟨areaIndex (0,3,9),true,(314113/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[156, 5, 130],⟨areaIndex (0,4,5),true,(346909/1000000)⟩⟩, .regular ⟨.polynomial 26,[150, 149, 8],⟨areaIndex (1,3,4),true,(323061/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[143, 140, 13],⟨areaIndex (2,5,8),true,(310983/1000000)⟩⟩, .regular ⟨.polynomial 28,[144, 11, 131],⟨areaIndex (2,5,9),true,(74577/250000)⟩⟩,
   .regular ⟨.polynomial 36,[129, 97, 20, 33, 6],⟨areaIndex (0,2,3),false,(831151/1000000)⟩⟩, .regular ⟨.polynomial 29,[167, 146, 21, 9, 20],⟨areaIndex (0,2,7),true,(14469/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(14469/125000)⟩, ⟨areaIndex (0,2,3),false,(831151/1000000)⟩, ⟨areaIndex (2,5,9),true,(74577/250000)⟩,
   ⟨areaIndex (2,5,8),true,(310983/1000000)⟩, ⟨areaIndex (1,3,4),true,(323061/1000000)⟩, ⟨areaIndex (0,4,5),true,(346909/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(314113/1000000)⟩, ⟨areaIndex (0,1,3),true,(61297/200000)⟩, ⟨areaIndex (2,4,5),true,(700061/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(178121/500000)⟩, ⟨areaIndex (2,4,7),true,(141247/1000000)⟩, ⟨areaIndex (0,5,8),true,(160909/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 3,[35, 2, 150, 8, 99],⟨areaIndex (2,4,9),true,(153143/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 145, 34, 148, 122],⟨areaIndex (2,4,7),true,(70683/500000)⟩⟩,
   .regular ⟨.polynomial 30,[170, 144, 7, 37, 23],⟨areaIndex (0,3,4),true,(119523/500000)⟩⟩, .regular ⟨.polynomial 31,[11, 143, 2, 145, 26],⟨areaIndex (2,3,4),true,(153641/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 140, 9, 7, 25],⟨areaIndex (0,5,8),true,(164589/1000000)⟩⟩, .regular ⟨.polynomial 8,[14, 141, 167, 8, 132],⟨areaIndex (2,4,8),true,(161177/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 18, 11, 21, 28, 160, 137],⟨areaIndex (1,5,7),true,(17963/100000)⟩⟩, .regular ⟨.polynomial 33,[147, 22, 6, 162, 157, 161, 27],⟨areaIndex (1,7,9),true,(56709/500000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 155, 21, 30, 173, 16, 107],⟨areaIndex (0,4,7),true,(185943/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 143, 149, 156, 159, 28, 33],⟨areaIndex (3,5,7),true,(89771/500000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 144, 152, 24, 18, 26, 109],⟨areaIndex (4,7,9),true,(187669/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 176, 126],⟨areaIndex (0,2,3),true,(20037/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(20037/62500)⟩, ⟨areaIndex (4,7,9),true,(187669/1000000)⟩, ⟨areaIndex (3,5,7),true,(89771/500000)⟩,
   ⟨areaIndex (0,4,7),true,(185943/1000000)⟩, ⟨areaIndex (1,7,9),true,(56709/500000)⟩, ⟨areaIndex (1,5,7),true,(17963/100000)⟩,
   ⟨areaIndex (2,4,8),true,(161177/1000000)⟩, ⟨areaIndex (0,5,8),true,(164589/1000000)⟩, ⟨areaIndex (2,3,4),true,(153641/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(119523/500000)⟩, ⟨areaIndex (2,4,7),true,(70683/500000)⟩, ⟨areaIndex (2,4,9),true,(153143/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 13,[174, 7, 148],⟨areaIndex (0,4,5),true,(350589/1000000)⟩⟩, .regular ⟨.polynomial 15,[28, 167, 11],⟨areaIndex (1,2,4),true,(177447/500000)⟩⟩,
   .regular ⟨.polynomial 16,[22],⟨areaIndex (2,4,9),false,(299939/1000000)⟩⟩, .regular ⟨.polynomial 17,[17],⟨areaIndex (4,5,9),false,(175423/250000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (0,2,5),true,(350589/1000000)⟩⟩, .regular ⟨.polynomial 21,[13],⟨areaIndex (2,4,5),false,(846359/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[26],⟨areaIndex (2,3,4),false,(299939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[20, 134, 184, 19, 6, 27, 161],⟨areaIndex (4,5,7),true,(167873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[21, 135, 185, 20, 182, 14, 161],⟨areaIndex (4,7,8),true,(25157/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[22, 136, 186, 21, 16, 24, 160],⟨areaIndex (5,7,8),true,(127023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[153, 20, 13, 22, 28, 172, 162],⟨areaIndex (3,7,9),true,(128567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[151, 12, 182, 14, 195, 9, 179],⟨areaIndex (1,2,7),true,(60343/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(60343/500000)⟩, ⟨areaIndex (3,7,9),true,(128567/1000000)⟩, ⟨areaIndex (5,7,8),true,(127023/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(25157/250000)⟩, ⟨areaIndex (4,5,7),true,(167873/500000)⟩, ⟨areaIndex (2,3,4),false,(299939/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(846359/1000000)⟩, ⟨areaIndex (0,2,5),true,(350589/1000000)⟩, ⟨areaIndex (4,5,9),false,(175423/250000)⟩,
   ⟨areaIndex (2,4,9),false,(299939/1000000)⟩, ⟨areaIndex (1,2,4),true,(177447/500000)⟩, ⟨areaIndex (0,4,5),true,(350589/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[150, 14, 17, 179, 180, 174, 26],⟨areaIndex (2,7,9),true,(112323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[149, 159, 17, 18, 29, 167, 165],⟨areaIndex (3,4,7),true,(68743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[125, 16, 173, 141, 198, 33, 196],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 163, 30, 21, 10, 14],⟨areaIndex (0,5,8),true,(83671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[149, 6, 172, 175, 36, 22],⟨areaIndex (2,4,7),true,(8867/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[149, 165, 168, 170, 17, 197, 12],⟨areaIndex (0,2,8),true,(90221/250000)⟩⟩,
   .regular ⟨.polynomial 22,[174, 9],⟨areaIndex (2,4,5),true,(350239/500000)⟩⟩, .regular ⟨.polynomial 23,[4, 196, 186],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩,
   .regular ⟨.polynomial 24,[197, 191, 9],⟨areaIndex (0,3,9),true,(314567/1000000)⟩⟩, .regular ⟨.polynomial 25,[195, 5, 169],⟨areaIndex (0,4,5),true,(176671/500000)⟩⟩,
   .regular ⟨.polynomial 26,[189, 188, 8],⟨areaIndex (1,3,4),true,(161743/500000)⟩⟩, .regular ⟨.polynomial 27,[182, 179, 13],⟨areaIndex (2,5,8),true,(313023/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(313023/1000000)⟩, ⟨areaIndex (1,3,4),true,(161743/500000)⟩, ⟨areaIndex (0,4,5),true,(176671/500000)⟩,
   ⟨areaIndex (0,3,9),true,(314567/1000000)⟩, ⟨areaIndex (0,1,3),true,(38317/125000)⟩, ⟨areaIndex (2,4,5),true,(350239/500000)⟩,
   ⟨areaIndex (0,2,8),true,(90221/250000)⟩, ⟨areaIndex (2,4,7),true,(8867/62500)⟩, ⟨areaIndex (0,5,8),true,(83671/500000)⟩,
   ⟨areaIndex (0,1,7),true,(15067/125000)⟩, ⟨areaIndex (3,4,7),true,(68743/500000)⟩, ⟨areaIndex (2,7,9),true,(112323/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 28,[183, 11, 170],⟨areaIndex (2,5,9),true,(298323/1000000)⟩⟩, .regular ⟨.polynomial 36,[168, 136, 20, 33, 6],⟨areaIndex (0,2,3),false,(827687/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[206, 185, 21, 9, 20],⟨areaIndex (0,2,7),true,(58931/500000)⟩⟩, .regular ⟨.polynomial 3,[35, 2, 189, 8, 138],⟨areaIndex (2,4,9),true,(153923/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 184, 34, 187, 161],⟨areaIndex (2,4,7),true,(141941/1000000)⟩⟩, .regular ⟨.polynomial 30,[209, 183, 7, 37, 23],⟨areaIndex (0,3,4),true,(9657/40000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 182, 2, 184, 26],⟨areaIndex (2,3,4),true,(3851/25000)⟩⟩, .regular ⟨.polynomial 32,[26, 179, 9, 7, 25],⟨areaIndex (0,5,8),true,(33841/200000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 180, 206, 8, 171],⟨areaIndex (2,4,8),true,(162791/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 18, 11, 21, 28, 199, 176],⟨areaIndex (1,5,7),true,(2839/15625)⟩⟩,
   .regular ⟨.polynomial 33,[186, 22, 6, 201, 196, 200, 27],⟨areaIndex (1,7,9),true,(113981/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 194, 21, 30, 212, 16, 146],⟨areaIndex (0,4,7),true,(94173/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(94173/500000)⟩, ⟨areaIndex (1,7,9),true,(113981/1000000)⟩, ⟨areaIndex (1,5,7),true,(2839/15625)⟩,
   ⟨areaIndex (2,4,8),true,(162791/1000000)⟩, ⟨areaIndex (0,5,8),true,(33841/200000)⟩, ⟨areaIndex (2,3,4),true,(3851/25000)⟩,
   ⟨areaIndex (0,3,4),true,(9657/40000)⟩, ⟨areaIndex (2,4,7),true,(141941/1000000)⟩, ⟨areaIndex (2,4,9),true,(153923/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(58931/500000)⟩, ⟨areaIndex (0,2,3),false,(827687/1000000)⟩, ⟨areaIndex (2,5,9),true,(298323/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[5, 182, 188, 195, 198, 28, 33],⟨areaIndex (3,5,7),true,(1807/10000)⟩⟩, .regular ⟨.polynomial 11,[6, 183, 191, 24, 18, 26, 148],⟨areaIndex (4,7,9),true,(188241/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 215, 165],⟨areaIndex (0,2,3),true,(161351/500000)⟩⟩, .regular ⟨.polynomial 13,[213, 7, 187],⟨areaIndex (0,4,5),true,(71041/200000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 206, 11],⟨areaIndex (1,2,4),true,(355627/1000000)⟩⟩, .regular ⟨.polynomial 16,[22],⟨areaIndex (2,4,9),false,(149761/500000)⟩⟩,
   .regular ⟨.polynomial 17,[17],⟨areaIndex (4,5,9),false,(701677/1000000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (0,2,5),true,(71041/200000)⟩⟩,
   .regular ⟨.polynomial 21,[13],⟨areaIndex (2,4,5),false,(21149/25000)⟩⟩, .regular ⟨.polynomial 21,[26],⟨areaIndex (2,3,4),false,(149761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[20, 173, 223, 19, 6, 27, 200],⟨areaIndex (4,5,7),true,(168327/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[21, 174, 224, 20, 221, 14, 200],⟨areaIndex (4,7,8),true,(100841/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(100841/1000000)⟩, ⟨areaIndex (4,5,7),true,(168327/500000)⟩, ⟨areaIndex (2,3,4),false,(149761/500000)⟩,
   ⟨areaIndex (2,4,5),false,(21149/25000)⟩, ⟨areaIndex (0,2,5),true,(71041/200000)⟩, ⟨areaIndex (4,5,9),false,(701677/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(149761/500000)⟩, ⟨areaIndex (1,2,4),true,(355627/1000000)⟩, ⟨areaIndex (0,4,5),true,(71041/200000)⟩,
   ⟨areaIndex (0,2,3),true,(161351/500000)⟩, ⟨areaIndex (4,7,9),true,(188241/1000000)⟩, ⟨areaIndex (3,5,7),true,(1807/10000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[22, 175, 225, 21, 16, 24, 199],⟨areaIndex (5,7,8),true,(128019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[192, 20, 13, 22, 28, 211, 201],⟨areaIndex (3,7,9),true,(25757/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[190, 12, 221, 14, 234, 9, 218],⟨areaIndex (1,2,7),true,(120763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[189, 14, 17, 218, 219, 213, 26],⟨areaIndex (2,7,9),true,(28081/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[188, 198, 17, 18, 29, 206, 204],⟨areaIndex (3,4,7),true,(137637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[164, 16, 212, 180, 237, 33, 235],⟨areaIndex (0,1,7),true,(120543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 202, 30, 21, 10, 14],⟨areaIndex (0,5,8),true,(85241/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[188, 6, 211, 214, 36, 22],⟨areaIndex (2,4,7),true,(142207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[188, 204, 207, 209, 17, 236, 12],⟨areaIndex (0,2,8),true,(181529/500000)⟩⟩, .regular ⟨.polynomial 22,[213, 9],⟨areaIndex (2,4,5),true,(700691/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 235, 225],⟨areaIndex (0,1,3),true,(306543/1000000)⟩⟩, .regular ⟨.polynomial 24,[236, 230, 9],⟨areaIndex (0,3,9),true,(62957/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(62957/200000)⟩, ⟨areaIndex (0,1,3),true,(306543/1000000)⟩, ⟨areaIndex (2,4,5),true,(700691/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(181529/500000)⟩, ⟨areaIndex (2,4,7),true,(142207/1000000)⟩, ⟨areaIndex (0,5,8),true,(85241/500000)⟩,
   ⟨areaIndex (0,1,7),true,(120543/1000000)⟩, ⟨areaIndex (3,4,7),true,(137637/1000000)⟩, ⟨areaIndex (2,7,9),true,(28081/250000)⟩,
   ⟨areaIndex (1,2,7),true,(120763/1000000)⟩, ⟨areaIndex (3,7,9),true,(25757/200000)⟩, ⟨areaIndex (5,7,8),true,(128019/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 25,[234, 5, 208],⟨areaIndex (0,4,5),true,(178241/500000)⟩⟩, .regular ⟨.polynomial 26,[228, 227, 8],⟨areaIndex (1,3,4),true,(323637/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[221, 218, 13],⟨areaIndex (2,5,8),true,(314019/1000000)⟩⟩, .regular ⟨.polynomial 28,[222, 11, 209],⟨areaIndex (2,5,9),true,(74581/250000)⟩⟩,
   .regular ⟨.polynomial 36,[207, 175, 20, 33, 6],⟨areaIndex (0,2,3),false,(826221/1000000)⟩⟩, .regular ⟨.polynomial 29,[245, 224, 21, 9, 20],⟨areaIndex (0,2,7),true,(7427/62500)⟩⟩,
   .regular ⟨.polynomial 3,[35, 2, 228, 8, 177],⟨areaIndex (2,4,9),true,(38529/250000)⟩⟩, .regular ⟨.polynomial 5,[9, 223, 34, 226, 200],⟨areaIndex (2,4,7),true,(71121/500000)⟩⟩,
   .regular ⟨.polynomial 30,[248, 222, 7, 37, 23],⟨areaIndex (0,3,4),true,(242277/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 221, 2, 223, 26],⟨areaIndex (2,3,4),true,(38537/250000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 218, 9, 7, 25],⟨areaIndex (0,5,8),true,(85687/500000)⟩⟩, .regular ⟨.polynomial 8,[14, 219, 245, 8, 210],⟨areaIndex (2,4,8),true,(40889/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(40889/250000)⟩, ⟨areaIndex (0,5,8),true,(85687/500000)⟩, ⟨areaIndex (2,3,4),true,(38537/250000)⟩,
   ⟨areaIndex (0,3,4),true,(242277/1000000)⟩, ⟨areaIndex (2,4,7),true,(71121/500000)⟩, ⟨areaIndex (2,4,9),true,(38529/250000)⟩,
   ⟨areaIndex (0,2,7),true,(7427/62500)⟩, ⟨areaIndex (0,2,3),false,(826221/1000000)⟩, ⟨areaIndex (2,5,9),true,(74581/250000)⟩,
   ⟨areaIndex (2,5,8),true,(314019/1000000)⟩, ⟨areaIndex (1,3,4),true,(323637/1000000)⟩, ⟨areaIndex (0,4,5),true,(178241/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 10,[14, 18, 11, 21, 28, 238, 215],⟨areaIndex (1,5,7),true,(182681/1000000)⟩⟩, .regular ⟨.polynomial 33,[225, 22, 6, 240, 235, 239, 27],⟨areaIndex (1,7,9),true,(7139/62500)⟩⟩,
   .regular ⟨.polynomial 34,[5, 233, 21, 30, 251, 16, 185],⟨areaIndex (0,4,7),true,(94719/500000)⟩⟩, .regular ⟨.polynomial 35,[5, 221, 227, 234, 237, 28, 33],⟨areaIndex (3,5,7),true,(181267/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 222, 230, 24, 18, 26, 187],⟨areaIndex (4,7,9),true,(37701/200000)⟩⟩, .regular ⟨.polynomial 12,[11, 254, 204],⟨areaIndex (0,2,3),true,(40459/125000)⟩⟩,
   .regular ⟨.polynomial 13,[252, 7, 226],⟨areaIndex (0,4,5),true,(178687/500000)⟩⟩, .regular ⟨.polynomial 15,[28, 245, 11],⟨areaIndex (1,2,4),true,(71201/200000)⟩⟩,
   .regular ⟨.polynomial 17,[16],⟨areaIndex (4,5,9),false,(175419/250000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (0,2,5),true,(178687/500000)⟩⟩,
   .regular ⟨.polynomial 21,[12],⟨areaIndex (2,4,5),false,(211463/250000)⟩⟩, .regular ⟨.polynomial 21,[25],⟨areaIndex (2,3,4),false,(299309/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(299309/1000000)⟩, ⟨areaIndex (2,4,5),false,(211463/250000)⟩, ⟨areaIndex (0,2,5),true,(178687/500000)⟩,
   ⟨areaIndex (4,5,9),false,(175419/250000)⟩, ⟨areaIndex (1,2,4),true,(71201/200000)⟩, ⟨areaIndex (0,4,5),true,(178687/500000)⟩,
   ⟨areaIndex (0,2,3),true,(40459/125000)⟩, ⟨areaIndex (4,7,9),true,(37701/200000)⟩, ⟨areaIndex (3,5,7),true,(181267/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(94719/500000)⟩, ⟨areaIndex (1,7,9),true,(7139/62500)⟩, ⟨areaIndex (1,5,7),true,(182681/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[19, 211, 261, 18, 258, 12, 237],⟨areaIndex (4,7,8),true,(100941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 212, 262, 19, 14, 22, 236],⟨areaIndex (5,7,8),true,(128487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[229, 18, 11, 20, 26, 248, 238],⟨areaIndex (3,7,9),true,(2014/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[227, 10, 258, 12, 271, 7, 255],⟨areaIndex (1,2,7),true,(120803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[224, 234, 14, 15, 26, 242, 240],⟨areaIndex (3,4,7),true,(137699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[200, 13, 248, 216, 273, 30, 271],⟨areaIndex (0,1,7),true,(3767/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 238, 27, 18, 8, 11],⟨areaIndex (0,5,8),true,(85983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[224, 5, 247, 250, 33, 19],⟨areaIndex (2,4,7),true,(4449/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[224, 240, 243, 245, 14, 272, 10],⟨areaIndex (0,2,8),true,(182033/500000)⟩⟩, .regular ⟨.polynomial 22,[249, 8],⟨areaIndex (2,4,5),true,(700791/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[271, 265, 7],⟨areaIndex (0,3,9),true,(19681/62500)⟩⟩, .regular ⟨.polynomial 25,[269, 4, 243],⟨areaIndex (0,4,5),true,(178983/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(178983/500000)⟩, ⟨areaIndex (0,3,9),true,(19681/62500)⟩, ⟨areaIndex (2,4,5),true,(700791/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(182033/500000)⟩, ⟨areaIndex (2,4,7),true,(4449/31250)⟩, ⟨areaIndex (0,5,8),true,(85983/500000)⟩,
   ⟨areaIndex (0,1,7),true,(3767/31250)⟩, ⟨areaIndex (3,4,7),true,(137699/1000000)⟩, ⟨areaIndex (1,2,7),true,(120803/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(2014/15625)⟩, ⟨areaIndex (5,7,8),true,(128487/1000000)⟩, ⟨areaIndex (4,7,8),true,(100941/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 26,[263, 262, 7],⟨areaIndex (1,3,4),true,(323699/1000000)⟩⟩, .regular ⟨.polynomial 27,[256, 253, 11],⟨areaIndex (2,5,8),true,(314487/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[241, 209, 16, 28, 4],⟨areaIndex (0,2,3),false,(825571/1000000)⟩⟩, .regular ⟨.polynomial 29,[279, 258, 17, 7, 16],⟨areaIndex (0,2,7),true,(1491/12500)⟩⟩,
   .regular ⟨.polynomial 3,[30, 36, 262, 6, 211],⟨areaIndex (2,4,9),true,(77087/500000)⟩⟩, .regular ⟨.polynomial 5,[7, 257, 29, 260, 234],⟨areaIndex (2,4,7),true,(28477/200000)⟩⟩,
   .regular ⟨.polynomial 30,[282, 256, 6, 32, 19],⟨areaIndex (0,3,4),true,(3791/15625)⟩⟩, .regular ⟨.polynomial 31,[9, 255, 2, 257, 22],⟨areaIndex (2,3,4),true,(30837/200000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 252, 8, 6, 21],⟨areaIndex (0,5,8),true,(5387/31250)⟩⟩, .regular ⟨.polynomial 8,[12, 253, 279, 7, 244],⟨areaIndex (2,4,8),true,(163913/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 16, 10, 18, 24, 272, 249],⟨areaIndex (1,5,7),true,(91573/500000)⟩⟩, .regular ⟨.polynomial 33,[259, 19, 6, 274, 269, 273, 23],⟨areaIndex (1,7,9),true,(3573/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(3573/31250)⟩, ⟨areaIndex (1,5,7),true,(91573/500000)⟩, ⟨areaIndex (2,4,8),true,(163913/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(5387/31250)⟩, ⟨areaIndex (2,3,4),true,(30837/200000)⟩, ⟨areaIndex (0,3,4),true,(3791/15625)⟩,
   ⟨areaIndex (2,4,7),true,(28477/200000)⟩, ⟨areaIndex (2,4,9),true,(77087/500000)⟩, ⟨areaIndex (0,2,7),true,(1491/12500)⟩,
   ⟨areaIndex (0,2,3),false,(825571/1000000)⟩, ⟨areaIndex (2,5,8),true,(314487/1000000)⟩, ⟨areaIndex (1,3,4),true,(323699/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[5, 267, 19, 26, 285, 14, 219],⟨areaIndex (0,4,7),true,(189941/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 255, 263, 57, 15, 22, 220],⟨areaIndex (4,7,9),true,(47159/250000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 287, 237],⟨areaIndex (0,2,3),true,(8103/25000)⟩⟩, .regular ⟨.polynomial 13,[285, 6, 259],⟨areaIndex (0,4,5),true,(22399/62500)⟩⟩,
   .regular ⟨.polynomial 15,[24, 278, 10],⟨areaIndex (1,2,4),true,(89047/250000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (0,2,5),true,(22399/62500)⟩⟩,
   .regular ⟨.polynomial 21,[10],⟨areaIndex (2,4,5),false,(169163/200000)⟩⟩, .regular ⟨.polynomial 21,[21],⟨areaIndex (2,3,4),false,(299209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[17, 243, 293, 16, 290, 10, 269],⟨areaIndex (4,7,8),true,(25247/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[18, 244, 294, 17, 12, 19, 268],⟨areaIndex (5,7,8),true,(2011/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[261, 16, 9, 18, 23, 280, 270],⟨areaIndex (3,7,9),true,(2579/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[259, 9, 290, 10, 303, 6, 287],⟨areaIndex (1,2,7),true,(120823/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(120823/1000000)⟩, ⟨areaIndex (3,7,9),true,(2579/20000)⟩, ⟨areaIndex (5,7,8),true,(2011/15625)⟩,
   ⟨areaIndex (4,7,8),true,(25247/250000)⟩, ⟨areaIndex (2,3,4),false,(299209/1000000)⟩, ⟨areaIndex (2,4,5),false,(169163/200000)⟩,
   ⟨areaIndex (0,2,5),true,(22399/62500)⟩, ⟨areaIndex (1,2,4),true,(89047/250000)⟩, ⟨areaIndex (0,4,5),true,(22399/62500)⟩,
   ⟨areaIndex (0,2,3),true,(8103/25000)⟩, ⟨areaIndex (4,7,9),true,(47159/250000)⟩, ⟨areaIndex (0,4,7),true,(189941/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[256, 266, 12, 13, 23, 274, 272],⟨areaIndex (3,4,7),true,(68863/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[6, 269, 23, 15, 7, 9],⟨areaIndex (0,5,8),true,(86329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[255, 4, 278, 281, 28, 16],⟨areaIndex (2,4,7),true,(142443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[255, 271, 274, 276, 12, 303, 9],⟨areaIndex (0,2,8),true,(91133/250000)⟩⟩,
   .regular ⟨.polynomial 22,[280, 7],⟨areaIndex (2,4,5),true,(350419/500000)⟩⟩, .regular ⟨.polynomial 24,[302, 296, 6],⟨areaIndex (0,3,9),true,(6299/20000)⟩⟩,
   .regular ⟨.polynomial 25,[300, 4, 274],⟨areaIndex (0,4,5),true,(179329/500000)⟩⟩, .regular ⟨.polynomial 26,[294, 293, 6],⟨areaIndex (1,3,4),true,(161863/500000)⟩⟩,
   .regular ⟨.polynomial 27,[287, 284, 10],⟨areaIndex (2,5,8),true,(19669/62500)⟩⟩, .regular ⟨.polynomial 36,[272, 240, 15, 25, 4],⟨areaIndex (0,2,3),false,(412637/500000)⟩⟩,
   .regular ⟨.polynomial 29,[310, 289, 16, 7, 15],⟨areaIndex (0,2,7),true,(119487/1000000)⟩⟩, .regular ⟨.polynomial 3,[27, 67, 293, 6, 242],⟨areaIndex (2,4,9),true,(30839/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(30839/200000)⟩, ⟨areaIndex (0,2,7),true,(119487/1000000)⟩, ⟨areaIndex (0,2,3),false,(412637/500000)⟩,
   ⟨areaIndex (2,5,8),true,(19669/62500)⟩, ⟨areaIndex (1,3,4),true,(161863/500000)⟩, ⟨areaIndex (0,4,5),true,(179329/500000)⟩,
   ⟨areaIndex (0,3,9),true,(6299/20000)⟩, ⟨areaIndex (2,4,5),true,(350419/500000)⟩, ⟨areaIndex (0,2,8),true,(91133/250000)⟩,
   ⟨areaIndex (2,4,7),true,(142443/1000000)⟩, ⟨areaIndex (0,5,8),true,(86329/500000)⟩, ⟨areaIndex (3,4,7),true,(68863/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 5,[7, 288, 26, 291, 265],⟨areaIndex (2,4,7),true,(142451/1000000)⟩⟩, .regular ⟨.polynomial 30,[313, 287, 6, 29, 18],⟨areaIndex (0,3,4),true,(242777/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 286, 2, 288, 53],⟨areaIndex (2,3,4),true,(154199/1000000)⟩⟩, .regular ⟨.polynomial 32,[21, 283, 8, 6, 20],⟨areaIndex (0,5,8),true,(43213/250000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 284, 310, 7, 275],⟨areaIndex (2,4,8),true,(82039/500000)⟩⟩, .regular ⟨.polynomial 10,[12, 47, 10, 17, 23, 303, 280],⟨areaIndex (1,5,7),true,(91681/500000)⟩⟩,
   .regular ⟨.polynomial 33,[290, 18, 6, 305, 300, 304, 22],⟨areaIndex (1,7,9),true,(114387/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 298, 18, 25, 316, 14, 250],⟨areaIndex (0,4,7),true,(190173/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 286, 294, 88, 15, 21, 251],⟨areaIndex (4,7,9),true,(94349/500000)⟩⟩, .regular ⟨.polynomial 12,[10, 318, 268],⟨areaIndex (0,2,3),true,(324327/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[316, 6, 290],⟨areaIndex (0,4,5),true,(89713/250000)⟩⟩, .regular ⟨.polynomial 15,[23, 309, 10],⟨areaIndex (1,2,4),true,(178137/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(178137/500000)⟩, ⟨areaIndex (0,4,5),true,(89713/250000)⟩, ⟨areaIndex (0,2,3),true,(324327/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(94349/500000)⟩, ⟨areaIndex (0,4,7),true,(190173/1000000)⟩, ⟨areaIndex (1,7,9),true,(114387/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(91681/500000)⟩, ⟨areaIndex (2,4,8),true,(82039/500000)⟩, ⟨areaIndex (0,5,8),true,(43213/250000)⟩,
   ⟨areaIndex (2,3,4),true,(154199/1000000)⟩, ⟨areaIndex (0,3,4),true,(242777/1000000)⟩, ⟨areaIndex (2,4,7),true,(142451/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 19,[1],⟨areaIndex (0,2,5),true,(89713/250000)⟩⟩, .regular ⟨.polynomial 21,[10],⟨areaIndex (2,4,5),false,(845801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[16, 273, 323, 15, 320, 9, 299],⟨areaIndex (4,7,8),true,(101009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[17, 274, 324, 16, 11, 18, 298],⟨areaIndex (5,7,8),true,(25761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[291, 15, 8, 17, 22, 310, 300],⟨areaIndex (3,7,9),true,(5159/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[289, 8, 320, 9, 333, 5, 317],⟨areaIndex (1,2,7),true,(1888/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[286, 296, 11, 12, 22, 304, 302],⟨areaIndex (3,4,7),true,(137739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[5, 299, 22, 14, 6, 8],⟨areaIndex (0,5,8),true,(86489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[285, 4, 308, 311, 27, 15],⟨areaIndex (2,4,7),true,(71239/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[285, 301, 304, 306, 11, 333, 8],⟨areaIndex (0,2,8),true,(91187/250000)⟩⟩,
   .regular ⟨.polynomial 22,[310, 7],⟨areaIndex (2,4,5),true,(700859/1000000)⟩⟩, .regular ⟨.polynomial 24,[332, 326, 6],⟨areaIndex (0,3,9),true,(12599/40000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(12599/40000)⟩, ⟨areaIndex (2,4,5),true,(700859/1000000)⟩, ⟨areaIndex (0,2,8),true,(91187/250000)⟩,
   ⟨areaIndex (2,4,7),true,(71239/500000)⟩, ⟨areaIndex (0,5,8),true,(86489/500000)⟩, ⟨areaIndex (3,4,7),true,(137739/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(1888/15625)⟩, ⟨areaIndex (3,7,9),true,(5159/40000)⟩, ⟨areaIndex (5,7,8),true,(25761/200000)⟩,
   ⟨areaIndex (4,7,8),true,(101009/1000000)⟩, ⟨areaIndex (2,4,5),false,(845801/1000000)⟩, ⟨areaIndex (0,2,5),true,(89713/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 25,[330, 4, 304],⟨areaIndex (0,4,5),true,(179489/500000)⟩⟩, .regular ⟨.polynomial 27,[316, 313, 9],⟨areaIndex (2,5,8),true,(62961/200000)⟩⟩,
   .regular ⟨.polynomial 36,[301, 269, 13, 23, 3],⟨areaIndex (0,2,3),false,(41257/50000)⟩⟩, .regular ⟨.polynomial 29,[339, 318, 14, 6, 13],⟨areaIndex (0,2,7),true,(119583/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[25, 96, 322, 5, 271],⟨areaIndex (2,4,9),true,(38551/250000)⟩⟩, .regular ⟨.polynomial 5,[6, 317, 24, 320, 294],⟨areaIndex (2,4,7),true,(71241/500000)⟩⟩,
   .regular ⟨.polynomial 30,[342, 316, 5, 27, 16],⟨areaIndex (0,3,4),true,(48569/200000)⟩⟩, .regular ⟨.polynomial 31,[8, 315, 2, 317, 82],⟨areaIndex (2,3,4),true,(77103/500000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 312, 7, 6, 18],⟨areaIndex (0,5,8),true,(43267/250000)⟩⟩, .regular ⟨.polynomial 8,[11, 313, 339, 7, 304],⟨areaIndex (2,4,8),true,(32831/200000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 76, 9, 16, 21, 332, 309],⟨areaIndex (1,5,7),true,(91731/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 326, 16, 22, 344, 12, 278],⟨areaIndex (0,4,7),true,(4757/25000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(4757/25000)⟩, ⟨areaIndex (1,5,7),true,(91731/500000)⟩, ⟨areaIndex (2,4,8),true,(32831/200000)⟩,
   ⟨areaIndex (0,5,8),true,(43267/250000)⟩, ⟨areaIndex (2,3,4),true,(77103/500000)⟩, ⟨areaIndex (0,3,4),true,(48569/200000)⟩,
   ⟨areaIndex (2,4,7),true,(71241/500000)⟩, ⟨areaIndex (2,4,9),true,(38551/250000)⟩, ⟨areaIndex (0,2,7),true,(119583/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(41257/50000)⟩, ⟨areaIndex (2,5,8),true,(62961/200000)⟩, ⟨areaIndex (0,4,5),true,(179489/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 11,[4, 314, 322, 116, 13, 19, 279],⟨areaIndex (4,7,9),true,(188727/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 346, 296],⟨areaIndex (0,2,3),true,(324423/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[344, 5, 318],⟨areaIndex (0,4,5),true,(89767/250000)⟩⟩, .regular ⟨.polynomial 15,[21, 337, 9],⟨areaIndex (1,2,4),true,(178157/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (0,2,5),true,(89767/250000)⟩⟩, .regular ⟨.polynomial 21,[9],⟨areaIndex (2,4,5),false,(422897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[15, 301, 351, 14, 348, 8, 327],⟨areaIndex (4,7,8),true,(101019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[16, 302, 352, 15, 10, 17, 326],⟨areaIndex (5,7,8),true,(128851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[319, 14, 8, 16, 20, 338, 328],⟨areaIndex (3,7,9),true,(128987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[318, 325, 12, 351, 87, 343, 10],⟨areaIndex (1,7,8),true,(53597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[318, 9, 349, 10, 362, 6, 346],⟨areaIndex (1,2,7),true,(30209/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[5, 327, 21, 13, 6, 8],⟨areaIndex (0,5,8),true,(86563/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(86563/500000)⟩, ⟨areaIndex (1,2,7),true,(30209/250000)⟩, ⟨areaIndex (1,7,8),true,(53597/500000)⟩,
   ⟨areaIndex (3,7,9),true,(128987/1000000)⟩, ⟨areaIndex (5,7,8),true,(128851/1000000)⟩, ⟨areaIndex (4,7,8),true,(101019/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(422897/500000)⟩, ⟨areaIndex (0,2,5),true,(89767/250000)⟩, ⟨areaIndex (1,2,4),true,(178157/500000)⟩,
   ⟨areaIndex (0,4,5),true,(89767/250000)⟩, ⟨areaIndex (0,2,3),true,(324423/1000000)⟩, ⟨areaIndex (4,7,9),true,(188727/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[313, 4, 336, 339, 25, 14],⟨areaIndex (2,4,7),true,(71247/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[313, 329, 332, 334, 11, 361, 8],⟨areaIndex (0,2,8),true,(22803/62500)⟩⟩,
   .regular ⟨.polynomial 22,[338, 7],⟨areaIndex (2,4,5),true,(700869/1000000)⟩⟩, .regular ⟨.polynomial 24,[360, 354, 6],⟨areaIndex (0,3,9),true,(314987/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[358, 4, 332],⟨areaIndex (0,4,5),true,(179563/500000)⟩⟩, .regular ⟨.polynomial 37,[6, 7, 341],⟨areaIndex (1,2,8),true,(32103/100000)⟩⟩,
   .regular ⟨.polynomial 27,[345, 342, 10],⟨areaIndex (2,5,8),true,(314851/1000000)⟩⟩, .regular ⟨.polynomial 36,[330, 298, 14, 23, 4],⟨areaIndex (0,2,3),false,(825077/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[368, 347, 15, 7, 14],⟨areaIndex (0,2,7),true,(119627/1000000)⟩⟩, .regular ⟨.polynomial 3,[25, 125, 351, 6, 300],⟨areaIndex (2,4,9),true,(4819/31250)⟩⟩,
   .regular ⟨.polynomial 5,[7, 346, 24, 349, 323],⟨areaIndex (2,4,7),true,(4453/31250)⟩⟩, .regular ⟨.polynomial 31,[8, 343, 1, 345, 110],⟨areaIndex (2,3,4),true,(154209/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(154209/1000000)⟩, ⟨areaIndex (2,4,7),true,(4453/31250)⟩, ⟨areaIndex (2,4,9),true,(4819/31250)⟩,
   ⟨areaIndex (0,2,7),true,(119627/1000000)⟩, ⟨areaIndex (0,2,3),false,(825077/1000000)⟩, ⟨areaIndex (2,5,8),true,(314851/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(32103/100000)⟩, ⟨areaIndex (0,4,5),true,(179563/500000)⟩, ⟨areaIndex (0,3,9),true,(314987/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(700869/1000000)⟩, ⟨areaIndex (0,2,8),true,(22803/62500)⟩, ⟨areaIndex (2,4,7),true,(71247/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 32,[19, 340, 7, 5, 18],⟨areaIndex (0,5,8),true,(10823/62500)⟩⟩, .regular ⟨.polynomial 8,[11, 341, 367, 6, 332],⟨areaIndex (2,4,8),true,(16419/100000)⟩⟩,
   .regular ⟨.polynomial 13,[368, 1, 342],⟨areaIndex (0,4,5),true,(5612/15625)⟩⟩, .regular ⟨.polynomial 15,[16, 361, 4],⟨areaIndex (1,2,4),true,(89083/250000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (0,2,5),true,(5612/15625)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(845791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[10, 325, 375, 9, 3, 15, 352],⟨areaIndex (4,5,7),true,(168709/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[1, 347, 12, 5, 2, 4],⟨areaIndex (0,5,8),true,(34639/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(34639/200000)⟩, ⟨areaIndex (4,5,7),true,(168709/500000)⟩, ⟨areaIndex (2,4,5),false,(845791/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(5612/15625)⟩, ⟨areaIndex (1,2,4),true,(89083/250000)⟩, ⟨areaIndex (0,4,5),true,(5612/15625)⟩,
   ⟨areaIndex (2,4,8),true,(16419/100000)⟩, ⟨areaIndex (0,5,8),true,(10823/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(5612/15625)⟩,
   ⟨areaIndex (0,3,9),true,(314987/1000000)⟩, ⟨areaIndex (0,5,8),true,(34639/200000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(89083/250000)⟩, ⟨areaIndex (1,2,8),true,(32103/100000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(700869/1000000)⟩, ⟨areaIndex (2,5,8),true,(314851/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(168709/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmplStage0
