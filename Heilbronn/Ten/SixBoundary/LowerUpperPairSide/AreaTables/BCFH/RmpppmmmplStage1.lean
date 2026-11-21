module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppmmmpL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmplStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120411/1000000),(147739/250000)), ((105731/1000000),(10379/20000)), ((543471/1000000),(219493/250000)), ((16639/40000),(881903/1000000)), ((543471/1000000),(219493/250000)), ((105891/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((292149/1000000),(668907/1000000)), ((213411/1000000),(307863/500000)), ((24613/125000),(437631/1000000)), ((156039/250000),(447043/500000)), ((355407/500000),(1)), ((60207/500000),(567547/1000000))]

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
  [⟨areaIndex (3,4,5),false,(3563607891/6250000000)⟩, ⟨areaIndex (2,5,8),false,(551841729437/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(219493/250000)⟩,
   ⟨areaIndex (2,3,5),false,(935817705313/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(219493/250000)⟩, ⟨areaIndex (1,3,5),false,(987513486093/1000000000000)⟩,
   ⟨areaIndex (0,5,8),false,(384935413659/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(879587369587/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(193063628377/250000000000)⟩,
   ⟨areaIndex (0,2,8),false,(731960573441/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(219493/250000)⟩, ⟨areaIndex (0,2,3),false,(211599829871/250000000000)⟩,
   ⟨areaIndex (0,1,4),false,(91389525629/125000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(1323/12500)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(259335355843/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(2686392109/6250000000)⟩, ⟨areaIndex (2,3,4),true,(30507/250000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(543471/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (3563607891/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (551841729437/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (219493/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (935817705313/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (219493/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (987513486093/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (384935413659/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (879587369587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (193063628377/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (731960573441/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (219493/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (211599829871/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (91389525629/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (1323/12500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (259335355843/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (2686392109/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (30507/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (543471/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,1,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (0,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,5,8) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,5,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 5 0 3 4 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 7 2 3 4 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34]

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
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 25, 15],⟨areaIndex (2,4,8),false,(126493/250000)⟩⟩, .regular ⟨.polynomial 1,[52, 43, 50, 48, 13],⟨areaIndex (0,2,5),true,(5231/50000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 30, 0, 39, 12],⟨areaIndex (1,2,5),true,(53379/500000)⟩⟩, .regular ⟨.polynomial 3,[35, 27, 32, 31, 6],⟨areaIndex (2,4,9),true,(105349/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 27, 34, 30, 5],⟨areaIndex (2,3,7),true,(116141/1000000)⟩⟩, .regular ⟨.polynomial 5,[33, 28, 32, 31, 6],⟨areaIndex (2,4,7),true,(67397/500000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 21, 47, 34, 14],⟨areaIndex (2,4,8),true,(4657/31250)⟩⟩, .regular ⟨.polynomial 7,[56, 35, 49, 4, 11],⟨areaIndex (0,2,5),true,(107437/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 23, 49, 33, 7],⟨areaIndex (0,5,8),true,(51281/500000)⟩⟩, .regular ⟨.polynomial 9,[41, 49, 30, 55, 37, 53, 12],⟨areaIndex (0,4,7),true,(54411/500000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 58, 52, 46, 2, 43, 20],⟨areaIndex (1,5,7),true,(57223/500000)⟩⟩, .regular ⟨.polynomial 11,[43, 24, 32, 33, 39, 28, 14],⟨areaIndex (4,7,9),true,(54411/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(54411/500000)⟩, ⟨areaIndex (1,5,7),true,(57223/500000)⟩, ⟨areaIndex (0,4,7),true,(54411/500000)⟩,
   ⟨areaIndex (0,5,8),true,(51281/500000)⟩, ⟨areaIndex (0,2,5),true,(107437/1000000)⟩, ⟨areaIndex (2,4,8),true,(4657/31250)⟩,
   ⟨areaIndex (2,4,7),true,(67397/500000)⟩, ⟨areaIndex (2,3,7),true,(116141/1000000)⟩, ⟨areaIndex (2,4,9),true,(105349/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(53379/500000)⟩, ⟨areaIndex (0,2,5),true,(5231/50000)⟩, ⟨areaIndex (2,4,8),false,(126493/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 56, 7],⟨areaIndex (0,2,3),true,(302141/1000000)⟩⟩, .regular ⟨.polynomial 13,[54, 4, 28],⟨areaIndex (0,4,5),true,(144281/500000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 52, 2],⟨areaIndex (0,4,9),true,(77661/250000)⟩⟩, .regular ⟨.polynomial 15,[51, 48, 9],⟨areaIndex (1,2,4),true,(160397/500000)⟩⟩,
   .regular ⟨.polynomial 16,[44],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 17,[41],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩,
   .support 18 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [34, 18] ⟨areaIndex (3,5,7),true,(123497/1000000)⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (0,2,5),true,(144281/500000)⟩⟩,
   .regular ⟨.polynomial 20,[41],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[32, 16, 65, 67, 7, 49, 42],⟨areaIndex (4,5,7),true,(325911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[33, 17, 66, 68, 63, 15, 42],⟨areaIndex (4,7,8),true,(19831/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[34, 18, 67, 69, 14, 48, 41],⟨areaIndex (5,7,8),true,(114749/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(114749/1000000)⟩, ⟨areaIndex (4,7,8),true,(19831/200000)⟩, ⟨areaIndex (4,5,7),true,(325911/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(144281/500000)⟩, ⟨areaIndex (3,5,7),true,(123497/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,2,4),true,(160397/500000)⟩,
   ⟨areaIndex (0,4,9),true,(77661/250000)⟩, ⟨areaIndex (0,4,5),true,(144281/500000)⟩, ⟨areaIndex (0,2,3),true,(302141/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[34, 18, 14, 70, 67, 53, 43],⟨areaIndex (3,7,9),true,(30389/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[34, 48, 64, 71, 10, 21, 39],⟨areaIndex (4,7,9),true,(122221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[33, 0, 64, 16, 77, 10, 61],⟨areaIndex (1,2,7),true,(29271/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[32, 8, 16, 61, 62, 56, 51],⟨areaIndex (2,7,9),true,(27629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 9, 54, 23, 79, 78, 77],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[31, 44, 54, 22, 9, 15],⟨areaIndex (0,5,8),true,(15283/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[31, 6, 53, 56, 62, 51, 50],⟨areaIndex (3,4,7),true,(130381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[31, 46, 49, 51, 18, 78, 11],⟨areaIndex (0,2,8),true,(166177/500000)⟩⟩,
   .regular ⟨.polynomial 21,[55, 9],⟨areaIndex (2,4,5),true,(139801/200000)⟩⟩, .regular ⟨.polynomial 22,[4, 77, 67],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[78, 72, 9],⟨areaIndex (0,3,9),true,(76889/250000)⟩⟩, .regular ⟨.polynomial 24,[76, 5, 50],⟨areaIndex (0,4,5),true,(38533/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(38533/125000)⟩, ⟨areaIndex (0,3,9),true,(76889/250000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(139801/200000)⟩, ⟨areaIndex (0,2,8),true,(166177/500000)⟩, ⟨areaIndex (3,4,7),true,(130381/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(15283/125000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (2,7,9),true,(27629/250000)⟩,
   ⟨areaIndex (1,2,7),true,(29271/250000)⟩, ⟨areaIndex (4,7,9),true,(122221/1000000)⟩, ⟨areaIndex (3,7,9),true,(30389/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 25,[62, 59, 12],⟨areaIndex (2,5,8),true,(300749/1000000)⟩⟩, .regular ⟨.polynomial 26,[63, 9, 50],⟨areaIndex (2,5,9),true,(74129/250000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 61, 6, 64, 39],⟨areaIndex (0,2,7),true,(327/3125)⟩⟩, .regular ⟨.polynomial 3,[71, 1, 68, 6, 18],⟨areaIndex (2,4,9),true,(140347/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 63, 33, 66, 41],⟨areaIndex (2,4,7),true,(28583/200000)⟩⟩, .regular ⟨.polynomial 28,[88, 62, 5, 73, 43],⟨areaIndex (0,3,4),true,(53887/250000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 61, 2, 63, 24],⟨areaIndex (2,3,4),true,(144471/1000000)⟩⟩, .regular ⟨.polynomial 30,[23, 58, 7, 6, 45],⟨areaIndex (0,5,8),true,(136161/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 59, 85, 7, 50],⟨areaIndex (2,4,8),true,(152957/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 16, 9, 18, 25, 78, 55],⟨areaIndex (1,5,7),true,(82409/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 72, 15, 26, 90, 13, 25],⟨areaIndex (0,4,7),true,(170147/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 60, 66, 73, 76, 25, 30],⟨areaIndex (3,5,7),true,(171223/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(171223/1000000)⟩, ⟨areaIndex (0,4,7),true,(170147/1000000)⟩, ⟨areaIndex (1,5,7),true,(82409/500000)⟩,
   ⟨areaIndex (2,4,8),true,(152957/1000000)⟩, ⟨areaIndex (0,5,8),true,(136161/1000000)⟩, ⟨areaIndex (2,3,4),true,(144471/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(53887/250000)⟩, ⟨areaIndex (2,4,7),true,(28583/200000)⟩, ⟨areaIndex (2,4,9),true,(140347/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(327/3125)⟩, ⟨areaIndex (2,5,9),true,(74129/250000)⟩, ⟨areaIndex (2,5,8),true,(300749/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[5, 61, 69, 20, 15, 23, 27],⟨areaIndex (4,7,9),true,(11203/62500)⟩⟩, .regular ⟨.polynomial 12,[10, 93, 44],⟨areaIndex (0,2,3),true,(313781/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[91, 6, 65],⟨areaIndex (0,4,5),true,(322161/1000000)⟩⟩, .regular ⟨.polynomial 15,[24, 84, 10],⟨areaIndex (1,2,4),true,(352999/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[19],⟨areaIndex (2,4,9),false,(60199/200000)⟩⟩, .regular ⟨.polynomial 17,[15],⟨areaIndex (4,5,9),false,(175871/250000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (0,2,5),true,(322161/1000000)⟩⟩, .regular ⟨.polynomial 33,[12],⟨areaIndex (2,4,5),false,(855529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[67, 51, 100, 17, 5, 23, 77],⟨areaIndex (4,5,7),true,(331071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[68, 52, 101, 18, 98, 12, 77],⟨areaIndex (4,7,8),true,(99587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[69, 53, 102, 19, 14, 21, 76],⟨areaIndex (5,7,8),true,(121749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[69, 18, 12, 20, 24, 88, 78],⟨areaIndex (3,7,9),true,(5117/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(5117/40000)⟩, ⟨areaIndex (5,7,8),true,(121749/1000000)⟩, ⟨areaIndex (4,7,8),true,(99587/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(331071/1000000)⟩, ⟨areaIndex (2,4,5),false,(855529/1000000)⟩, ⟨areaIndex (0,2,5),true,(322161/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(175871/250000)⟩, ⟨areaIndex (2,4,9),false,(60199/200000)⟩, ⟨areaIndex (1,2,4),true,(352999/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(322161/1000000)⟩, ⟨areaIndex (0,2,3),true,(313781/1000000)⟩, ⟨areaIndex (4,7,9),true,(11203/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[67, 11, 98, 13, 111, 8, 95],⟨areaIndex (1,2,7),true,(12049/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[66, 13, 15, 95, 96, 90, 23],⟨areaIndex (2,7,9),true,(56083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[41, 14, 88, 57, 113, 28, 111],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 78, 26, 18, 8, 12],⟨areaIndex (0,5,8),true,(148271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[65, 5, 87, 90, 21, 85, 84],⟨areaIndex (3,4,7),true,(135701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[65, 80, 83, 85, 15, 112, 10],⟨areaIndex (0,2,8),true,(352611/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[89, 8],⟨areaIndex (2,4,5),true,(699437/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 111, 101],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 23,[112, 106, 8],⟨areaIndex (0,3,9),true,(12557/40000)⟩⟩, .regular ⟨.polynomial 24,[110, 5, 84],⟨areaIndex (0,4,5),true,(334271/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[96, 93, 11],⟨areaIndex (2,5,8),true,(307749/1000000)⟩⟩, .regular ⟨.polynomial 26,[97, 9, 84],⟨areaIndex (2,5,9),true,(149083/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(149083/500000)⟩, ⟨areaIndex (2,5,8),true,(307749/1000000)⟩, ⟨areaIndex (0,4,5),true,(334271/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(12557/40000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (2,4,5),true,(699437/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(352611/1000000)⟩, ⟨areaIndex (3,4,7),true,(135701/1000000)⟩, ⟨areaIndex (0,5,8),true,(148271/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (2,7,9),true,(56083/500000)⟩, ⟨areaIndex (1,2,7),true,(12049/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 34,[82, 51, 17, 29, 5],⟨areaIndex (0,2,3),false,(26203/31250)⟩⟩, .regular ⟨.polynomial 27,[18, 96, 7, 99, 74],⟨areaIndex (0,2,7),true,(113717/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[31, 2, 103, 7, 53],⟨areaIndex (2,4,9),true,(149963/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 98, 30, 101, 76],⟨areaIndex (2,4,7),true,(143651/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[123, 97, 6, 33, 20],⟨areaIndex (0,3,4),true,(233681/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 96, 2, 98, 23],⟨areaIndex (2,3,4),true,(151939/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 93, 8, 7, 22],⟨areaIndex (0,5,8),true,(155263/1000000)⟩⟩, .regular ⟨.polynomial 8,[13, 94, 120, 8, 85],⟨areaIndex (2,4,8),true,(79771/500000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 17, 10, 19, 25, 113, 90],⟨areaIndex (1,5,7),true,(87833/500000)⟩⟩, .regular ⟨.polynomial 31,[4, 107, 16, 26, 125, 14, 60],⟨areaIndex (0,4,7),true,(36199/200000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 95, 101, 108, 111, 25, 29],⟨areaIndex (3,5,7),true,(44493/250000)⟩⟩, .regular ⟨.polynomial 11,[5, 96, 104, 21, 16, 23, 62],⟨areaIndex (4,7,9),true,(187101/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(187101/1000000)⟩, ⟨areaIndex (3,5,7),true,(44493/250000)⟩, ⟨areaIndex (0,4,7),true,(36199/200000)⟩,
   ⟨areaIndex (1,5,7),true,(87833/500000)⟩, ⟨areaIndex (2,4,8),true,(79771/500000)⟩, ⟨areaIndex (0,5,8),true,(155263/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(151939/1000000)⟩, ⟨areaIndex (0,3,4),true,(233681/1000000)⟩, ⟨areaIndex (2,4,7),true,(143651/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(149963/1000000)⟩, ⟨areaIndex (0,2,7),true,(113717/1000000)⟩, ⟨areaIndex (0,2,3),false,(26203/31250)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[10, 128, 79],⟨areaIndex (0,2,3),true,(161429/500000)⟩⟩, .regular ⟨.polynomial 13,[126, 6, 100],⟨areaIndex (0,4,5),true,(341263/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 119, 10],⟨areaIndex (1,2,4),true,(357141/1000000)⟩⟩, .regular ⟨.polynomial 16,[20],⟨areaIndex (2,4,9),false,(300563/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[16],⟨areaIndex (4,5,9),false,(350917/500000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (0,2,5),true,(341263/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[12],⟨areaIndex (2,4,5),false,(848061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[18, 86, 135, 17, 5, 24, 112],⟨areaIndex (4,5,7),true,(66851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[19, 87, 136, 18, 133, 12, 112],⟨areaIndex (4,7,8),true,(5019/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 88, 137, 19, 14, 22, 111],⟨areaIndex (5,7,8),true,(62721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[104, 18, 12, 20, 25, 123, 113],⟨areaIndex (3,7,9),true,(129147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[102, 11, 133, 13, 146, 8, 130],⟨areaIndex (1,2,7),true,(120927/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(120927/1000000)⟩, ⟨areaIndex (3,7,9),true,(129147/1000000)⟩, ⟨areaIndex (5,7,8),true,(62721/500000)⟩,
   ⟨areaIndex (4,7,8),true,(5019/50000)⟩, ⟨areaIndex (4,5,7),true,(66851/200000)⟩, ⟨areaIndex (2,4,5),false,(848061/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(341263/1000000)⟩, ⟨areaIndex (4,5,9),false,(350917/500000)⟩, ⟨areaIndex (2,4,9),false,(300563/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(357141/1000000)⟩, ⟨areaIndex (0,4,5),true,(341263/1000000)⟩, ⟨areaIndex (0,2,3),true,(161429/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[101, 13, 15, 130, 131, 125, 24],⟨areaIndex (2,7,9),true,(112321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[76, 14, 123, 92, 148, 29, 146],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 113, 27, 18, 8, 12],⟨areaIndex (0,5,8),true,(80631/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[100, 5, 122, 125, 21, 120, 119],⟨areaIndex (3,4,7),true,(137743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[100, 115, 118, 120, 15, 147, 10],⟨areaIndex (0,2,8),true,(361843/1000000)⟩⟩, .regular ⟨.polynomial 21,[124, 8],⟨areaIndex (2,4,5),true,(70023/100000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 146, 136],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩, .regular ⟨.polynomial 23,[147, 141, 8],⟨areaIndex (0,3,9),true,(315147/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[145, 5, 119],⟨areaIndex (0,4,5),true,(173631/500000)⟩⟩, .regular ⟨.polynomial 25,[131, 128, 11],⟨areaIndex (2,5,8),true,(155721/500000)⟩⟩,
   .regular ⟨.polynomial 26,[132, 9, 119],⟨areaIndex (2,5,9),true,(298321/1000000)⟩⟩, .regular ⟨.polynomial 34,[117, 86, 17, 29, 5],⟨areaIndex (0,2,3),false,(414983/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(414983/500000)⟩, ⟨areaIndex (2,5,9),true,(298321/1000000)⟩, ⟨areaIndex (2,5,8),true,(155721/500000)⟩,
   ⟨areaIndex (0,4,5),true,(173631/500000)⟩, ⟨areaIndex (0,3,9),true,(315147/1000000)⟩, ⟨areaIndex (0,1,3),true,(61297/200000)⟩,
   ⟨areaIndex (2,4,5),true,(70023/100000)⟩, ⟨areaIndex (0,2,8),true,(361843/1000000)⟩, ⟨areaIndex (3,4,7),true,(137743/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(80631/500000)⟩, ⟨areaIndex (0,1,7),true,(24097/200000)⟩, ⟨areaIndex (2,7,9),true,(112321/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[18, 131, 7, 134, 109],⟨areaIndex (0,2,7),true,(29623/250000)⟩⟩, .regular ⟨.polynomial 3,[31, 2, 138, 7, 88],⟨areaIndex (2,4,9),true,(153187/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 133, 30, 136, 111],⟨areaIndex (2,4,7),true,(72447/500000)⟩⟩, .regular ⟨.polynomial 28,[158, 132, 6, 33, 20],⟨areaIndex (0,3,4),true,(241009/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 131, 2, 133, 23],⟨areaIndex (2,3,4),true,(153683/1000000)⟩⟩, .regular ⟨.polynomial 30,[23, 128, 8, 7, 22],⟨areaIndex (0,5,8),true,(20619/125000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 129, 155, 8, 120],⟨areaIndex (2,4,8),true,(20333/125000)⟩⟩, .regular ⟨.polynomial 10,[13, 17, 10, 19, 25, 148, 125],⟨areaIndex (1,5,7),true,(180071/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 142, 16, 26, 160, 14, 95],⟨areaIndex (0,4,7),true,(46651/250000)⟩⟩, .regular ⟨.polynomial 32,[4, 130, 136, 143, 146, 25, 29],⟨areaIndex (3,5,7),true,(179753/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 131, 139, 21, 16, 23, 97],⟨areaIndex (4,7,9),true,(188713/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 163, 114],⟨areaIndex (0,2,3),true,(327633/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(327633/1000000)⟩, ⟨areaIndex (4,7,9),true,(188713/1000000)⟩, ⟨areaIndex (3,5,7),true,(179753/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(46651/250000)⟩, ⟨areaIndex (1,5,7),true,(180071/1000000)⟩, ⟨areaIndex (2,4,8),true,(20333/125000)⟩,
   ⟨areaIndex (0,5,8),true,(20619/125000)⟩, ⟨areaIndex (2,3,4),true,(153683/1000000)⟩, ⟨areaIndex (0,3,4),true,(241009/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(72447/500000)⟩, ⟨areaIndex (2,4,9),true,(153187/1000000)⟩, ⟨areaIndex (0,2,7),true,(29623/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[161, 6, 135],⟨areaIndex (0,4,5),true,(43869/125000)⟩⟩, .regular ⟨.polynomial 15,[25, 154, 10],⟨areaIndex (1,2,4),true,(358821/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20],⟨areaIndex (2,4,9),false,(29977/100000)⟩⟩, .regular ⟨.polynomial 17,[16],⟨areaIndex (4,5,9),false,(701679/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (0,2,5),true,(43869/125000)⟩⟩, .regular ⟨.polynomial 33,[12],⟨areaIndex (2,4,5),false,(846317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[18, 121, 170, 17, 5, 24, 147],⟨areaIndex (4,5,7),true,(84067/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[19, 122, 171, 18, 168, 12, 147],⟨areaIndex (4,7,8),true,(50403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 123, 172, 19, 14, 22, 146],⟨areaIndex (5,7,8),true,(25509/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[139, 18, 12, 20, 25, 158, 148],⟨areaIndex (3,7,9),true,(129661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[137, 11, 168, 13, 181, 8, 165],⟨areaIndex (1,2,7),true,(24221/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[136, 13, 15, 165, 166, 160, 24],⟨areaIndex (2,7,9),true,(7021/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(7021/62500)⟩, ⟨areaIndex (1,2,7),true,(24221/200000)⟩, ⟨areaIndex (3,7,9),true,(129661/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(25509/200000)⟩, ⟨areaIndex (4,7,8),true,(50403/500000)⟩, ⟨areaIndex (4,5,7),true,(84067/250000)⟩,
   ⟨areaIndex (2,4,5),false,(846317/1000000)⟩, ⟨areaIndex (0,2,5),true,(43869/125000)⟩, ⟨areaIndex (4,5,9),false,(701679/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(29977/100000)⟩, ⟨areaIndex (1,2,4),true,(358821/1000000)⟩, ⟨areaIndex (0,4,5),true,(43869/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[111, 14, 158, 127, 183, 29, 181],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 148, 27, 18, 8, 12],⟨areaIndex (0,5,8),true,(83857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[135, 5, 157, 160, 21, 155, 154],⟨areaIndex (3,4,7),true,(138371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[135, 150, 153, 155, 15, 182, 10],⟨areaIndex (0,2,8),true,(366641/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[159, 8],⟨areaIndex (2,4,5),true,(43791/62500)⟩⟩, .regular ⟨.polynomial 23,[181, 175, 7],⟨areaIndex (0,3,9),true,(315661/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[179, 4, 153],⟨areaIndex (0,4,5),true,(176857/500000)⟩⟩, .regular ⟨.polynomial 25,[165, 162, 10],⟨areaIndex (2,5,8),true,(62709/200000)⟩⟩,
   .regular ⟨.polynomial 26,[166, 8, 153],⟨areaIndex (2,5,9),true,(9323/31250)⟩⟩, .regular ⟨.polynomial 34,[151, 120, 16, 28, 4],⟨areaIndex (0,2,3),false,(826487/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 165, 6, 168, 143],⟨areaIndex (0,2,7),true,(120933/1000000)⟩⟩, .regular ⟨.polynomial 3,[30, 2, 172, 6, 122],⟨areaIndex (2,4,9),true,(76983/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(76983/500000)⟩, ⟨areaIndex (0,2,7),true,(120933/1000000)⟩, ⟨areaIndex (0,2,3),false,(826487/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(9323/31250)⟩, ⟨areaIndex (2,5,8),true,(62709/200000)⟩, ⟨areaIndex (0,4,5),true,(176857/500000)⟩,
   ⟨areaIndex (0,3,9),true,(315661/1000000)⟩, ⟨areaIndex (2,4,5),true,(43791/62500)⟩, ⟨areaIndex (0,2,8),true,(366641/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(138371/1000000)⟩, ⟨areaIndex (0,5,8),true,(83857/500000)⟩, ⟨areaIndex (0,1,7),true,(15067/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 5,[7, 167, 29, 170, 145],⟨areaIndex (2,4,7),true,(36373/250000)⟩⟩, .regular ⟨.polynomial 28,[192, 166, 6, 32, 19],⟨areaIndex (0,3,4),true,(243393/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 165, 2, 167, 22],⟨areaIndex (2,3,4),true,(38521/250000)⟩⟩, .regular ⟨.polynomial 30,[22, 162, 8, 7, 21],⟨areaIndex (0,5,8),true,(169609/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 163, 189, 8, 154],⟨areaIndex (2,4,8),true,(41083/250000)⟩⟩, .regular ⟨.polynomial 10,[12, 16, 10, 18, 24, 182, 159],⟨areaIndex (1,5,7),true,(182157/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 176, 15, 25, 194, 13, 129],⟨areaIndex (0,4,7),true,(189123/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 164, 170, 177, 180, 24, 28],⟨areaIndex (3,5,7),true,(180977/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 165, 173, 20, 15, 22, 131],⟨areaIndex (4,7,9),true,(189347/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 197, 148],⟨areaIndex (0,2,3),true,(165037/500000)⟩⟩,
   .regular ⟨.polynomial 13,[195, 6, 169],⟨areaIndex (0,4,5),true,(355609/1000000)⟩⟩, .regular ⟨.polynomial 15,[24, 188, 10],⟨areaIndex (1,2,4),true,(359597/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(359597/1000000)⟩, ⟨areaIndex (0,4,5),true,(355609/1000000)⟩, ⟨areaIndex (0,2,3),true,(165037/500000)⟩,
   ⟨areaIndex (4,7,9),true,(189347/1000000)⟩, ⟨areaIndex (3,5,7),true,(180977/1000000)⟩, ⟨areaIndex (0,4,7),true,(189123/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(182157/1000000)⟩, ⟨areaIndex (2,4,8),true,(41083/250000)⟩, ⟨areaIndex (0,5,8),true,(169609/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(38521/250000)⟩, ⟨areaIndex (0,3,4),true,(243393/1000000)⟩, ⟨areaIndex (2,4,7),true,(36373/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 17,[15],⟨areaIndex (4,5,9),false,(21927/31250)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (0,2,5),true,(355609/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11],⟨areaIndex (2,4,5),false,(211479/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[17, 154, 203, 16, 200, 10, 179],⟨areaIndex (4,7,8),true,(50513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[18, 155, 204, 17, 12, 20, 178],⟨areaIndex (5,7,8),true,(64291/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[171, 16, 10, 18, 23, 190, 180],⟨areaIndex (3,7,9),true,(129897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[169, 9, 200, 11, 213, 6, 197],⟨areaIndex (1,2,7),true,(121187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[168, 11, 13, 197, 198, 192, 22],⟨areaIndex (2,7,9),true,(112337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[5, 179, 24, 15, 6, 9],⟨areaIndex (0,5,8),true,(21363/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[166, 4, 188, 191, 18, 186, 185],⟨areaIndex (3,4,7),true,(69289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[166, 181, 184, 186, 12, 213, 8],⟨areaIndex (0,2,8),true,(73809/200000)⟩⟩, .regular ⟨.polynomial 21,[190, 7],⟨areaIndex (2,4,5),true,(175219/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(175219/250000)⟩, ⟨areaIndex (0,2,8),true,(73809/200000)⟩, ⟨areaIndex (3,4,7),true,(69289/500000)⟩,
   ⟨areaIndex (0,5,8),true,(21363/125000)⟩, ⟨areaIndex (2,7,9),true,(112337/1000000)⟩, ⟨areaIndex (1,2,7),true,(121187/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(129897/1000000)⟩, ⟨areaIndex (5,7,8),true,(64291/500000)⟩, ⟨areaIndex (4,7,8),true,(50513/500000)⟩,
   ⟨areaIndex (2,4,5),false,(211479/250000)⟩, ⟨areaIndex (0,2,5),true,(355609/1000000)⟩, ⟨areaIndex (4,5,9),false,(21927/31250)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[212, 206, 6],⟨areaIndex (0,3,9),true,(315897/1000000)⟩⟩, .regular ⟨.polynomial 24,[210, 4, 184],⟨areaIndex (0,4,5),true,(44613/125000)⟩⟩,
   .regular ⟨.polynomial 25,[196, 193, 9],⟨areaIndex (2,5,8),true,(157291/500000)⟩⟩, .regular ⟨.polynomial 26,[197, 7, 184],⟨areaIndex (2,5,9),true,(298337/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[182, 151, 14, 25, 4],⟨areaIndex (0,2,3),false,(825003/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 196, 6, 199, 174],⟨areaIndex (0,2,7),true,(122123/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[27, 2, 203, 6, 153],⟨areaIndex (2,4,9),true,(154161/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 198, 26, 201, 176],⟨areaIndex (2,4,7),true,(14581/100000)⟩⟩,
   .regular ⟨.polynomial 28,[223, 197, 6, 29, 17],⟨areaIndex (0,3,4),true,(244257/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 196, 2, 198, 20],⟨areaIndex (2,3,4),true,(77097/500000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 193, 8, 7, 19],⟨areaIndex (0,5,8),true,(85911/500000)⟩⟩, .regular ⟨.polynomial 8,[12, 194, 220, 8, 185],⟨areaIndex (2,4,8),true,(165163/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(165163/1000000)⟩, ⟨areaIndex (0,5,8),true,(85911/500000)⟩, ⟨areaIndex (2,3,4),true,(77097/500000)⟩,
   ⟨areaIndex (0,3,4),true,(244257/1000000)⟩, ⟨areaIndex (2,4,7),true,(14581/100000)⟩, ⟨areaIndex (2,4,9),true,(154161/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(122123/1000000)⟩, ⟨areaIndex (0,2,3),false,(825003/1000000)⟩, ⟨areaIndex (2,5,9),true,(298337/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(157291/500000)⟩, ⟨areaIndex (0,4,5),true,(44613/125000)⟩, ⟨areaIndex (0,3,9),true,(315897/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[3, 206, 14, 22, 224, 12, 159],⟨areaIndex (0,4,7),true,(190259/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 194, 202, 17, 13, 19, 160],⟨areaIndex (4,7,9),true,(18963/100000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 226, 177],⟨areaIndex (0,2,3),true,(5176/15625)⟩⟩, .regular ⟨.polynomial 13,[224, 4, 198],⟨areaIndex (0,4,5),true,(178911/500000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 217, 8],⟨areaIndex (1,2,4),true,(359997/1000000)⟩⟩, .regular ⟨.polynomial 17,[13],⟨areaIndex (4,5,9),false,(701663/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (0,2,5),true,(178911/500000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (2,4,5),false,(422903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[15, 183, 232, 14, 229, 8, 208],⟨areaIndex (4,7,8),true,(50567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[16, 184, 233, 15, 10, 18, 207],⟨areaIndex (5,7,8),true,(64537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[200, 14, 9, 16, 21, 219, 209],⟨areaIndex (3,7,9),true,(130017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[198, 9, 229, 10, 242, 6, 226],⟨areaIndex (1,2,7),true,(121229/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(121229/1000000)⟩, ⟨areaIndex (3,7,9),true,(130017/1000000)⟩, ⟨areaIndex (5,7,8),true,(64537/500000)⟩,
   ⟨areaIndex (4,7,8),true,(50567/500000)⟩, ⟨areaIndex (2,4,5),false,(422903/500000)⟩, ⟨areaIndex (0,2,5),true,(178911/500000)⟩,
   ⟨areaIndex (4,5,9),false,(701663/1000000)⟩, ⟨areaIndex (1,2,4),true,(359997/1000000)⟩, ⟨areaIndex (0,4,5),true,(178911/500000)⟩,
   ⟨areaIndex (0,2,3),true,(5176/15625)⟩, ⟨areaIndex (4,7,9),true,(18963/100000)⟩, ⟨areaIndex (0,4,7),true,(190259/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[4, 207, 21, 12, 5, 8],⟨areaIndex (0,5,8),true,(172429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[194, 3, 216, 219, 15, 214, 213],⟨areaIndex (3,4,7),true,(138659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[194, 209, 212, 214, 11, 241, 7],⟨areaIndex (0,2,8),true,(11569/31250)⟩⟩, .regular ⟨.polynomial 21,[218, 6],⟨areaIndex (2,4,5),true,(87623/125000)⟩⟩,
   .regular ⟨.polynomial 23,[240, 234, 5],⟨areaIndex (0,3,9),true,(316017/1000000)⟩⟩, .regular ⟨.polynomial 24,[238, 4, 212],⟨areaIndex (0,4,5),true,(358429/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[224, 221, 8],⟨areaIndex (2,5,8),true,(157537/500000)⟩⟩, .regular ⟨.polynomial 34,[209, 178, 12, 21, 3],⟨areaIndex (0,2,3),false,(824333/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 223, 5, 226, 201],⟨areaIndex (0,2,7),true,(30673/250000)⟩⟩, .regular ⟨.polynomial 3,[23, 29, 230, 5, 180],⟨areaIndex (2,4,9),true,(7711/50000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 225, 22, 228, 203],⟨areaIndex (2,4,7),true,(9123/62500)⟩⟩, .regular ⟨.polynomial 28,[250, 224, 5, 25, 15],⟨areaIndex (0,3,4),true,(122307/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(122307/500000)⟩, ⟨areaIndex (2,4,7),true,(9123/62500)⟩, ⟨areaIndex (2,4,9),true,(7711/50000)⟩,
   ⟨areaIndex (0,2,7),true,(30673/250000)⟩, ⟨areaIndex (0,2,3),false,(824333/1000000)⟩, ⟨areaIndex (2,5,8),true,(157537/500000)⟩,
   ⟨areaIndex (0,4,5),true,(358429/1000000)⟩, ⟨areaIndex (0,3,9),true,(316017/1000000)⟩, ⟨areaIndex (2,4,5),true,(87623/125000)⟩,
   ⟨areaIndex (0,2,8),true,(11569/31250)⟩, ⟨areaIndex (3,4,7),true,(138659/1000000)⟩, ⟨areaIndex (0,5,8),true,(172429/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[8, 223, 2, 225, 18],⟨areaIndex (2,3,4),true,(19279/125000)⟩⟩, .regular ⟨.polynomial 30,[18, 220, 7, 6, 17],⟨areaIndex (0,5,8),true,(172863/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 221, 247, 7, 212],⟨areaIndex (2,4,8),true,(165563/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 233, 13, 20, 251, 11, 186],⟨areaIndex (0,4,7),true,(2981/15625)⟩⟩,
   .regular ⟨.polynomial 11,[3, 221, 229, 44, 12, 17, 187],⟨areaIndex (4,7,9),true,(189771/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 253, 204],⟨areaIndex (0,2,3),true,(331833/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[251, 4, 225],⟨areaIndex (0,4,5),true,(358863/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 244, 8],⟨areaIndex (1,2,4),true,(360197/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (0,2,5),true,(358863/1000000)⟩⟩, .regular ⟨.polynomial 33,[8],⟨areaIndex (2,4,5),false,(105721/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[14, 209, 258, 13, 255, 7, 234],⟨areaIndex (4,7,8),true,(50593/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[15, 210, 259, 14, 9, 16, 233],⟨areaIndex (5,7,8),true,(64653/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(64653/500000)⟩, ⟨areaIndex (4,7,8),true,(50593/500000)⟩, ⟨areaIndex (2,4,5),false,(105721/125000)⟩,
   ⟨areaIndex (0,2,5),true,(358863/1000000)⟩, ⟨areaIndex (1,2,4),true,(360197/1000000)⟩, ⟨areaIndex (0,4,5),true,(358863/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(331833/1000000)⟩, ⟨areaIndex (4,7,9),true,(189771/1000000)⟩, ⟨areaIndex (0,4,7),true,(2981/15625)⟩,
   ⟨areaIndex (2,4,8),true,(165563/1000000)⟩, ⟨areaIndex (0,5,8),true,(172863/1000000)⟩, ⟨areaIndex (2,3,4),true,(19279/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[226, 13, 8, 15, 19, 245, 235],⟨areaIndex (3,7,9),true,(130077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[224, 8, 255, 9, 268, 5, 252],⟨areaIndex (1,2,7),true,(121251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[4, 233, 19, 11, 5, 7],⟨areaIndex (0,5,8),true,(173147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[220, 3, 242, 245, 14, 240, 239],⟨areaIndex (3,4,7),true,(138693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[220, 235, 238, 240, 10, 267, 7],⟨areaIndex (0,2,8),true,(370761/1000000)⟩⟩, .regular ⟨.polynomial 21,[244, 6],⟨areaIndex (2,4,5),true,(175259/250000)⟩⟩,
   .regular ⟨.polynomial 23,[266, 260, 5],⟨areaIndex (0,3,9),true,(316077/1000000)⟩⟩, .regular ⟨.polynomial 24,[264, 4, 238],⟨areaIndex (0,4,5),true,(359147/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[250, 247, 8],⟨areaIndex (2,5,8),true,(157653/500000)⟩⟩, .regular ⟨.polynomial 34,[235, 204, 12, 20, 3],⟨areaIndex (0,2,3),false,(824023/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 249, 5, 252, 227],⟨areaIndex (0,2,7),true,(122961/1000000)⟩⟩, .regular ⟨.polynomial 3,[22, 55, 256, 5, 206],⟨areaIndex (2,4,9),true,(154243/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(154243/1000000)⟩, ⟨areaIndex (0,2,7),true,(122961/1000000)⟩, ⟨areaIndex (0,2,3),false,(824023/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(157653/500000)⟩, ⟨areaIndex (0,4,5),true,(359147/1000000)⟩, ⟨areaIndex (0,3,9),true,(316077/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(175259/250000)⟩, ⟨areaIndex (0,2,8),true,(370761/1000000)⟩, ⟨areaIndex (3,4,7),true,(138693/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(173147/1000000)⟩, ⟨areaIndex (1,2,7),true,(121251/1000000)⟩, ⟨areaIndex (3,7,9),true,(130077/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 5,[6, 251, 21, 254, 229],⟨areaIndex (2,4,7),true,(36511/250000)⟩⟩, .regular ⟨.polynomial 28,[276, 250, 5, 24, 15],⟨areaIndex (0,3,4),true,(61193/250000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 249, 2, 251, 44],⟨areaIndex (2,3,4),true,(19281/125000)⟩⟩, .regular ⟨.polynomial 30,[18, 246, 7, 6, 17],⟨areaIndex (0,5,8),true,(173351/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 247, 273, 7, 238],⟨areaIndex (2,4,8),true,(165753/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 259, 13, 20, 277, 11, 212],⟨areaIndex (0,4,7),true,(191029/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 247, 255, 70, 12, 17, 213],⟨areaIndex (4,7,9),true,(189841/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 279, 230],⟨areaIndex (0,2,3),true,(166051/500000)⟩⟩,
   .regular ⟨.polynomial 13,[277, 4, 251],⟨areaIndex (0,4,5),true,(359351/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 270, 8],⟨areaIndex (1,2,4),true,(72059/200000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (0,2,5),true,(359351/1000000)⟩⟩, .regular ⟨.polynomial 33,[8],⟨areaIndex (2,4,5),false,(105719/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(105719/125000)⟩, ⟨areaIndex (0,2,5),true,(359351/1000000)⟩, ⟨areaIndex (1,2,4),true,(72059/200000)⟩,
   ⟨areaIndex (0,4,5),true,(359351/1000000)⟩, ⟨areaIndex (0,2,3),true,(166051/500000)⟩, ⟨areaIndex (4,7,9),true,(189841/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(191029/1000000)⟩, ⟨areaIndex (2,4,8),true,(165753/1000000)⟩, ⟨areaIndex (0,5,8),true,(173351/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(19281/125000)⟩, ⟨areaIndex (0,3,4),true,(61193/250000)⟩, ⟨areaIndex (2,4,7),true,(36511/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[14, 235, 284, 13, 281, 7, 260],⟨areaIndex (4,7,8),true,(10121/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[15, 236, 285, 14, 9, 16, 259],⟨areaIndex (5,7,8),true,(64707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[252, 13, 8, 15, 19, 271, 261],⟨areaIndex (3,7,9),true,(130107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[250, 8, 281, 9, 294, 5, 278],⟨areaIndex (1,2,7),true,(121261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[4, 259, 19, 11, 5, 7],⟨areaIndex (0,5,8),true,(43371/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[246, 3, 268, 271, 14, 266, 265],⟨areaIndex (3,4,7),true,(138709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[246, 261, 264, 266, 10, 293, 7],⟨areaIndex (0,2,8),true,(185511/500000)⟩⟩, .regular ⟨.polynomial 21,[270, 6],⟨areaIndex (2,4,5),true,(35053/50000)⟩⟩,
   .regular ⟨.polynomial 23,[292, 286, 5],⟨areaIndex (0,3,9),true,(316107/1000000)⟩⟩, .regular ⟨.polynomial 24,[290, 4, 264],⟨areaIndex (0,4,5),true,(89871/250000)⟩⟩,
   .regular ⟨.polynomial 25,[276, 273, 8],⟨areaIndex (2,5,8),true,(157707/500000)⟩⟩, .regular ⟨.polynomial 34,[261, 230, 12, 20, 3],⟨areaIndex (0,2,3),false,(20597/25000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(20597/25000)⟩, ⟨areaIndex (2,5,8),true,(157707/500000)⟩, ⟨areaIndex (0,4,5),true,(89871/250000)⟩,
   ⟨areaIndex (0,3,9),true,(316107/1000000)⟩, ⟨areaIndex (2,4,5),true,(35053/50000)⟩, ⟨areaIndex (0,2,8),true,(185511/500000)⟩,
   ⟨areaIndex (3,4,7),true,(138709/1000000)⟩, ⟨areaIndex (0,5,8),true,(43371/250000)⟩, ⟨areaIndex (1,2,7),true,(121261/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(130107/1000000)⟩, ⟨areaIndex (5,7,8),true,(64707/500000)⟩, ⟨areaIndex (4,7,8),true,(10121/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[13, 275, 5, 278, 253],⟨areaIndex (0,2,7),true,(123087/1000000)⟩⟩, .regular ⟨.polynomial 3,[22, 81, 282, 5, 232],⟨areaIndex (2,4,9),true,(154253/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 277, 21, 280, 255],⟨areaIndex (2,4,7),true,(146081/1000000)⟩⟩, .regular ⟨.polynomial 28,[302, 276, 5, 24, 15],⟨areaIndex (0,3,4),true,(61211/250000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 275, 2, 277, 70],⟨areaIndex (2,3,4),true,(30851/200000)⟩⟩, .regular ⟨.polynomial 30,[18, 272, 7, 6, 17],⟨areaIndex (0,5,8),true,(8679/50000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 273, 299, 7, 264],⟨areaIndex (2,4,8),true,(82921/500000)⟩⟩, .regular ⟨.polynomial 31,[3, 285, 13, 20, 303, 11, 238],⟨areaIndex (0,4,7),true,(191143/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 273, 281, 96, 12, 17, 239],⟨areaIndex (4,7,9),true,(1519/8000)⟩⟩, .regular ⟨.polynomial 12,[8, 305, 256],⟨areaIndex (0,2,3),true,(83057/250000)⟩⟩,
   .regular ⟨.polynomial 13,[303, 4, 277],⟨areaIndex (0,4,5),true,(17979/50000)⟩⟩, .regular ⟨.polynomial 15,[19, 296, 8],⟨areaIndex (1,2,4),true,(180171/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(180171/500000)⟩, ⟨areaIndex (0,4,5),true,(17979/50000)⟩, ⟨areaIndex (0,2,3),true,(83057/250000)⟩,
   ⟨areaIndex (4,7,9),true,(1519/8000)⟩, ⟨areaIndex (0,4,7),true,(191143/1000000)⟩, ⟨areaIndex (2,4,8),true,(82921/500000)⟩,
   ⟨areaIndex (0,5,8),true,(8679/50000)⟩, ⟨areaIndex (2,3,4),true,(30851/200000)⟩, ⟨areaIndex (0,3,4),true,(61211/250000)⟩,
   ⟨areaIndex (2,4,7),true,(146081/1000000)⟩, ⟨areaIndex (2,4,9),true,(154253/1000000)⟩, ⟨areaIndex (0,2,7),true,(123087/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 19,[1],⟨areaIndex (0,2,5),true,(17979/50000)⟩⟩, .regular ⟨.polynomial 33,[8],⟨areaIndex (2,4,5),false,(169149/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[14, 261, 310, 13, 307, 7, 286],⟨areaIndex (4,7,8),true,(50611/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[15, 262, 311, 14, 9, 16, 285],⟨areaIndex (5,7,8),true,(25893/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[278, 13, 8, 15, 19, 297, 287],⟨areaIndex (3,7,9),true,(130121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[276, 8, 307, 9, 320, 5, 304],⟨areaIndex (1,2,7),true,(60633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[4, 285, 19, 11, 5, 7],⟨areaIndex (0,5,8),true,(86821/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[271, 286, 289, 291, 9, 318, 6],⟨areaIndex (0,2,8),true,(46393/125000)⟩⟩,
   .regular ⟨.polynomial 21,[295, 5],⟨areaIndex (2,4,5),true,(43817/62500)⟩⟩, .regular ⟨.polynomial 23,[317, 311, 4],⟨areaIndex (0,3,9),true,(316121/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[315, 3, 289],⟨areaIndex (0,4,5),true,(179821/500000)⟩⟩, .regular ⟨.polynomial 25,[301, 298, 7],⟨areaIndex (2,5,8),true,(63093/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(63093/200000)⟩, ⟨areaIndex (0,4,5),true,(179821/500000)⟩, ⟨areaIndex (0,3,9),true,(316121/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(43817/62500)⟩, ⟨areaIndex (0,2,8),true,(46393/125000)⟩, ⟨areaIndex (0,5,8),true,(86821/500000)⟩,
   ⟨areaIndex (1,2,7),true,(60633/500000)⟩, ⟨areaIndex (3,7,9),true,(130121/1000000)⟩, ⟨areaIndex (5,7,8),true,(25893/200000)⟩,
   ⟨areaIndex (4,7,8),true,(50611/500000)⟩, ⟨areaIndex (2,4,5),false,(169149/200000)⟩, ⟨areaIndex (0,2,5),true,(17979/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 34,[286, 255, 11, 19, 3],⟨areaIndex (0,2,3),false,(823811/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 300, 5, 303, 278],⟨areaIndex (0,2,7),true,(61573/500000)⟩⟩,
   .regular ⟨.polynomial 3,[21, 106, 307, 5, 257],⟨areaIndex (2,4,9),true,(154257/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 302, 20, 305, 280],⟨areaIndex (2,4,7),true,(73049/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 299, 1, 301, 94],⟨areaIndex (2,3,4),true,(77129/500000)⟩⟩, .regular ⟨.polynomial 30,[16, 296, 6, 5, 15],⟨areaIndex (0,5,8),true,(173687/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 297, 323, 6, 288],⟨areaIndex (2,4,8),true,(41471/250000)⟩⟩, .regular ⟨.polynomial 13,[324, 1, 298],⟨areaIndex (0,4,5),true,(359687/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 317, 4],⟨areaIndex (1,2,4),true,(90091/250000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (0,2,5),true,(359687/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5],⟨areaIndex (2,4,5),false,(422871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[10, 282, 331, 9, 3, 14, 308],⟨areaIndex (4,5,7),true,(169011/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(169011/500000)⟩, ⟨areaIndex (2,4,5),false,(422871/500000)⟩, ⟨areaIndex (0,2,5),true,(359687/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(90091/250000)⟩, ⟨areaIndex (0,4,5),true,(359687/1000000)⟩, ⟨areaIndex (2,4,8),true,(41471/250000)⟩,
   ⟨areaIndex (0,5,8),true,(173687/1000000)⟩, ⟨areaIndex (2,3,4),true,(77129/500000)⟩, ⟨areaIndex (2,4,7),true,(73049/500000)⟩,
   ⟨areaIndex (2,4,9),true,(154257/1000000)⟩, ⟨areaIndex (0,2,7),true,(61573/500000)⟩, ⟨areaIndex (0,2,3),false,(823811/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[1, 303, 12, 5, 2, 4],⟨areaIndex (0,5,8),true,(43429/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(43429/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(359687/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(316121/1000000)⟩, ⟨areaIndex (0,5,8),true,(43429/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(90091/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(43817/62500)⟩,
   ⟨areaIndex (2,5,8),true,(63093/200000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (4,5,7),true,(169011/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmplStage1
