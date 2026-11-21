module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((24157/200000),(41503/200000)), ((105769/1000000),(401833/1000000)), ((39467/50000),(875281/1000000)), ((306167/500000),(906107/1000000)), ((39467/50000),(875281/1000000)), ((91327/100000),(1)), ((105769/1000000),(17989/40000)), ((83293/250000),(678499/1000000)), ((23287/50000),(782539/1000000)), ((59903/250000),(579479/1000000)), ((107527/500000),(679461/2000000)), ((14763/20000),(110851/125000)), ((929279/1000000),(1)), ((2508/15625),(438287/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (1,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (0,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (2,6,7) false, Bracket.fact (5,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(372802387499/500000000000)⟩, ⟨areaIndex (3,5,9),false,(752235206853/1000000000000)⟩, ⟨areaIndex (2,5,8),false,(57875631731/200000000000)⟩,
   ⟨areaIndex (2,4,8),false,(660227/1000000)⟩, ⟨areaIndex (2,4,5),false,(875281/1000000)⟩, ⟨areaIndex (2,3,9),false,(1570670427/10000000000)⟩,
   ⟨areaIndex (2,3,5),false,(46294324969/50000000000)⟩, ⟨areaIndex (1,4,5),false,(875281/1000000)⟩, ⟨areaIndex (0,8,9),false,(378739774871/500000000000)⟩,
   ⟨areaIndex (0,5,9),false,(175843/200000)⟩, ⟨areaIndex (0,5,8),false,(119478460623/400000000000)⟩, ⟨areaIndex (0,2,5),false,(153912036883/200000000000)⟩,
   ⟨areaIndex (0,1,5),false,(70659520219/200000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(536782952723/2000000000000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(899219/2000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(39467/50000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(419997109717/1000000000000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(124719/1000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),true,(141151/200000)⟩, ⟨areaIndex (0,2,8),true,(46347836171/100000000000)⟩, ⟨areaIndex (0,2,4),true,(39467/50000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(37666824647/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (372802387499/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (752235206853/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (57875631731/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (660227/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (875281/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (1570670427/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (46294324969/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (875281/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (378739774871/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (175843/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (119478460623/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (153912036883/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (70659520219/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (536782952723/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (899219/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (39467/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (419997109717/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (124719/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (141151/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (46347836171/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (39467/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (37666824647/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 7 0 5 8 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .affine (2,5,7,9)

def clause7 : Clause := [(relation7.index facts true).getD []]

def terms8 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation10 : Relation := .fan (2,5,9) 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .fan (3,5,9) 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,1,2,5)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,3,5,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 0 1 4 6

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (4,5,6,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (4,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   clause8_holds S hs,
   clause9_holds S hs,
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 25, 40, 29, 3],⟨areaIndex (0,2,7),true,(22059/125000)⟩⟩, .regular ⟨.polynomial 1,[35, 27, 32, 31, 7],⟨areaIndex (2,4,9),true,(58433/500000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 15, 38, 22, 12],⟨areaIndex (3,5,9),true,(217909/500000)⟩⟩, .regular ⟨.polynomial 3,[41, 16, 39, 22, 3],⟨areaIndex (0,5,8),true,(86563/500000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 17, 30, 23, 4],⟨areaIndex (2,5,8),true,(26651/200000)⟩⟩, .regular ⟨.polynomial 5,[33, 20, 30, 24, 7],⟨areaIndex (4,7,8),true,(174383/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 30, 19, 5, 42, 31, 14],⟨areaIndex (2,5,7),true,(2002/15625)⟩⟩, .regular ⟨.polynomial 7,[0, 31, 21],⟨areaIndex (2,5,9),true,(19633/62500)⟩⟩,
   .regular ⟨.polynomial 8,[46],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 9,[31],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[0, 30, 5, 42, 44, 14],⟨areaIndex (2,4,8),false,(127723/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[1, 31, 6, 43, 41, 33],⟨areaIndex (4,5,8),true,(94599/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(94599/1000000)⟩, ⟨areaIndex (2,4,8),false,(127723/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (2,5,9),true,(19633/62500)⟩, ⟨areaIndex (2,5,7),true,(2002/15625)⟩,
   ⟨areaIndex (4,7,8),true,(174383/1000000)⟩, ⟨areaIndex (2,5,8),true,(26651/200000)⟩, ⟨areaIndex (0,5,8),true,(86563/500000)⟩,
   ⟨areaIndex (3,5,9),true,(217909/500000)⟩, ⟨areaIndex (2,4,9),true,(58433/500000)⟩, ⟨areaIndex (0,2,7),true,(22059/125000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[16, 0, 7, 40, 43, 33, 9],⟨areaIndex (3,8,9),true,(33637/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 7, 38, 42, 43, 8],⟨areaIndex (2,5,7),true,(26871/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[15, 27, 1, 34, 48, 18, 12],⟨areaIndex (2,4,8),false,(628989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[15, 28, 32, 3, 45, 7],⟨areaIndex (2,5,8),true,(13831/100000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 40, 30],⟨areaIndex (2,5,9),true,(64071/200000)⟩⟩, .regular ⟨.polynomial 11,[37, 4, 30],⟨areaIndex (3,5,9),true,(56887/125000)⟩⟩,
   .regular ⟨.polynomial 1,[52, 1, 49, 48, 8],⟨areaIndex (2,4,9),true,(62493/500000)⟩⟩, .regular ⟨.polynomial 12,[10, 7, 57, 3, 23],⟨areaIndex (0,5,8),true,(18467/100000)⟩⟩,
   .regular ⟨.polynomial 12,[30, 24, 11, 8, 58],⟨areaIndex (2,5,8),false,(282121/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 34, 1, 4, 30],⟨areaIndex (2,5,8),true,(28139/200000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 42, 0, 44, 12],⟨areaIndex (4,5,8),true,(95361/1000000)⟩⟩, .regular ⟨.polynomial 5,[51, 38, 48, 0, 2],⟨areaIndex (4,7,8),true,(179647/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(179647/1000000)⟩, ⟨areaIndex (4,5,8),true,(95361/1000000)⟩, ⟨areaIndex (2,5,8),true,(28139/200000)⟩,
   ⟨areaIndex (2,5,8),false,(282121/1000000)⟩, ⟨areaIndex (0,5,8),true,(18467/100000)⟩, ⟨areaIndex (2,4,9),true,(62493/500000)⟩,
   ⟨areaIndex (3,5,9),true,(56887/125000)⟩, ⟨areaIndex (2,5,9),true,(64071/200000)⟩, ⟨areaIndex (2,5,8),true,(13831/100000)⟩,
   ⟨areaIndex (2,4,8),false,(628989/1000000)⟩, ⟨areaIndex (2,5,7),true,(26871/200000)⟩, ⟨areaIndex (3,8,9),true,(33637/125000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 15,[69, 36, 15],⟨areaIndex (1,2,5),true,(216851/500000)⟩⟩, .regular ⟨.polynomial 16,[15, 30, 8],⟨areaIndex (3,5,9),false,(743713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[30, 3, 4, 54, 17, 64],⟨areaIndex (0,5,8),true,(93583/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[31, 4, 5, 55, 58, 48, 9],⟨areaIndex (3,8,9),true,(278999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[13, 4, 53, 57, 58, 6],⟨areaIndex (2,5,7),true,(137511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 42, 1, 49, 63, 33, 10],⟨areaIndex (2,4,8),false,(9768/15625)⟩⟩,
   .regular ⟨.polynomial 10,[1, 54, 44],⟨areaIndex (2,5,9),true,(323511/1000000)⟩⟩, .regular ⟨.polynomial 11,[51, 3, 44],⟨areaIndex (3,5,9),true,(464999/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[66, 1, 63, 62, 22],⟨areaIndex (2,4,9),true,(6271/50000)⟩⟩, .regular ⟨.polynomial 12,[43, 37, 24, 10, 71],⟨areaIndex (2,5,8),false,(281359/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[25, 47, 7, 3, 43],⟨areaIndex (2,5,8),true,(142277/1000000)⟩⟩, .regular ⟨.polynomial 14,[65, 55, 0, 57, 25],⟨areaIndex (4,5,8),true,(23881/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(23881/250000)⟩, ⟨areaIndex (2,5,8),true,(142277/1000000)⟩, ⟨areaIndex (2,5,8),false,(281359/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(6271/50000)⟩, ⟨areaIndex (3,5,9),true,(464999/1000000)⟩, ⟨areaIndex (2,5,9),true,(323511/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(9768/15625)⟩, ⟨areaIndex (2,5,7),true,(137511/1000000)⟩, ⟨areaIndex (3,8,9),true,(278999/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(93583/500000)⟩, ⟨areaIndex (3,5,9),false,(743713/1000000)⟩, ⟨areaIndex (1,2,5),true,(216851/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 5,[64, 51, 61, 0, 2],⟨areaIndex (4,7,8),true,(180187/1000000)⟩⟩, .regular ⟨.polynomial 17,[81, 64, 74, 12, 79, 67, 48],⟨areaIndex (1,4,6),true,(85281/500000)⟩⟩,
   .regular ⟨.polynomial 16,[28, 43, 7],⟨areaIndex (3,5,9),false,(740557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[43, 3, 4, 67, 30, 77],⟨areaIndex (0,5,8),true,(188549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[44, 4, 5, 68, 71, 61, 8],⟨areaIndex (3,8,9),true,(142043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[11, 4, 66, 70, 71, 6],⟨areaIndex (2,5,7),true,(13859/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 55, 1, 62, 76, 46, 9],⟨areaIndex (2,4,8),false,(624031/1000000)⟩⟩, .regular ⟨.polynomial 10,[1, 67, 57],⟨areaIndex (2,5,9),true,(32459/100000)⟩⟩,
   .regular ⟨.polynomial 11,[64, 3, 57],⟨areaIndex (3,5,9),true,(235043/500000)⟩⟩, .regular ⟨.polynomial 1,[79, 1, 76, 75, 35],⟨areaIndex (2,4,9),true,(125569/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[56, 50, 37, 10, 84],⟨areaIndex (2,5,8),false,(70299/250000)⟩⟩, .regular ⟨.polynomial 13,[38, 60, 7, 3, 56],⟨areaIndex (2,5,8),true,(143017/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(143017/1000000)⟩, ⟨areaIndex (2,5,8),false,(70299/250000)⟩, ⟨areaIndex (2,4,9),true,(125569/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(235043/500000)⟩, ⟨areaIndex (2,5,9),true,(32459/100000)⟩, ⟨areaIndex (2,4,8),false,(624031/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(13859/100000)⟩, ⟨areaIndex (3,8,9),true,(142043/500000)⟩, ⟨areaIndex (0,5,8),true,(188549/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(740557/1000000)⟩, ⟨areaIndex (1,4,6),true,(85281/500000)⟩, ⟨areaIndex (4,7,8),true,(180187/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[78, 68, 0, 70, 38],⟨areaIndex (4,5,8),true,(239/2500)⟩⟩, .regular ⟨.polynomial 5,[77, 64, 74, 0, 2],⟨areaIndex (4,7,8),true,(180317/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 55, 6],⟨areaIndex (3,5,9),false,(369739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[55, 2, 3, 79, 42, 89],⟨areaIndex (0,5,8),true,(47299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[56, 3, 4, 80, 83, 73, 7],⟨areaIndex (3,8,9),true,(286699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 78, 82, 83, 5],⟨areaIndex (2,5,7),true,(2779/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 67, 1, 74, 88, 58, 8],⟨areaIndex (2,4,8),false,(311823/500000)⟩⟩, .regular ⟨.polynomial 10,[1, 79, 69],⟨areaIndex (2,5,9),true,(6499/20000)⟩⟩,
   .regular ⟨.polynomial 11,[76, 3, 69],⟨areaIndex (3,5,9),true,(472699/1000000)⟩⟩, .regular ⟨.polynomial 1,[91, 1, 88, 87, 47],⟨areaIndex (2,4,9),true,(62809/500000)⟩⟩,
   .regular ⟨.polynomial 12,[68, 62, 49, 9, 96],⟨areaIndex (2,5,8),false,(1757/6250)⟩⟩, .regular ⟨.polynomial 13,[50, 72, 7, 3, 68],⟨areaIndex (2,5,8),true,(143333/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(143333/1000000)⟩, ⟨areaIndex (2,5,8),false,(1757/6250)⟩, ⟨areaIndex (2,4,9),true,(62809/500000)⟩,
   ⟨areaIndex (3,5,9),true,(472699/1000000)⟩, ⟨areaIndex (2,5,9),true,(6499/20000)⟩, ⟨areaIndex (2,4,8),false,(311823/500000)⟩,
   ⟨areaIndex (2,5,7),true,(2779/20000)⟩, ⟨areaIndex (3,8,9),true,(286699/1000000)⟩, ⟨areaIndex (0,5,8),true,(47299/250000)⟩,
   ⟨areaIndex (3,5,9),false,(369739/500000)⟩, ⟨areaIndex (4,7,8),true,(180317/1000000)⟩, ⟨areaIndex (4,5,8),true,(239/2500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[90, 80, 0, 82, 50],⟨areaIndex (4,5,8),true,(5977/62500)⟩⟩, .regular ⟨.polynomial 5,[89, 76, 86, 0, 2],⟨areaIndex (4,7,8),true,(22547/125000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 67, 6],⟨areaIndex (3,5,9),false,(369559/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[67, 2, 3, 91, 54, 101],⟨areaIndex (0,5,8),true,(5921/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[68, 3, 4, 92, 95, 85, 7],⟨areaIndex (3,8,9),true,(288041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 90, 94, 95, 5],⟨areaIndex (2,5,7),true,(139083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 79, 1, 86, 100, 70, 8],⟨areaIndex (2,4,8),false,(623517/1000000)⟩⟩, .regular ⟨.polynomial 10,[1, 91, 81],⟨areaIndex (2,5,9),true,(325083/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[88, 3, 81],⟨areaIndex (3,5,9),true,(474041/1000000)⟩⟩, .regular ⟨.polynomial 1,[103, 1, 100, 99, 59],⟨areaIndex (2,4,9),true,(31409/250000)⟩⟩,
   .regular ⟨.polynomial 12,[80, 74, 61, 9, 108],⟨areaIndex (2,5,8),false,(4392/15625)⟩⟩, .regular ⟨.polynomial 13,[62, 84, 7, 3, 80],⟨areaIndex (2,5,8),true,(17933/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(17933/125000)⟩, ⟨areaIndex (2,5,8),false,(4392/15625)⟩, ⟨areaIndex (2,4,9),true,(31409/250000)⟩,
   ⟨areaIndex (3,5,9),true,(474041/1000000)⟩, ⟨areaIndex (2,5,9),true,(325083/1000000)⟩, ⟨areaIndex (2,4,8),false,(623517/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(139083/1000000)⟩, ⟨areaIndex (3,8,9),true,(288041/1000000)⟩, ⟨areaIndex (0,5,8),true,(5921/31250)⟩,
   ⟨areaIndex (3,5,9),false,(369559/500000)⟩, ⟨areaIndex (4,7,8),true,(22547/125000)⟩, ⟨areaIndex (4,5,8),true,(5977/62500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[102, 92, 0, 94, 62],⟨areaIndex (4,5,8),true,(19129/200000)⟩⟩, .regular ⟨.polynomial 5,[101, 88, 98, 0, 2],⟨areaIndex (4,7,8),true,(180401/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 79, 6],⟨areaIndex (3,5,9),false,(147797/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[79, 2, 3, 103, 66, 113],⟨areaIndex (0,5,8),true,(94793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[80, 3, 4, 104, 107, 97, 7],⟨areaIndex (3,8,9),true,(288731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 102, 106, 107, 5],⟨areaIndex (2,5,7),true,(139131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 91, 1, 98, 112, 82, 8],⟨areaIndex (2,4,8),false,(62347/100000)⟩⟩, .regular ⟨.polynomial 10,[1, 103, 93],⟨areaIndex (2,5,9),true,(325131/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[100, 3, 93],⟨areaIndex (3,5,9),true,(474731/1000000)⟩⟩, .regular ⟨.polynomial 1,[115, 1, 112, 111, 71],⟨areaIndex (2,4,9),true,(125643/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[92, 86, 73, 9, 120],⟨areaIndex (2,5,8),false,(11243/40000)⟩⟩, .regular ⟨.polynomial 13,[74, 96, 7, 3, 92],⟨areaIndex (2,5,8),true,(35879/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(35879/250000)⟩, ⟨areaIndex (2,5,8),false,(11243/40000)⟩, ⟨areaIndex (2,4,9),true,(125643/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(474731/1000000)⟩, ⟨areaIndex (2,5,9),true,(325131/1000000)⟩, ⟨areaIndex (2,4,8),false,(62347/100000)⟩,
   ⟨areaIndex (2,5,7),true,(139131/1000000)⟩, ⟨areaIndex (3,8,9),true,(288731/1000000)⟩, ⟨areaIndex (0,5,8),true,(94793/500000)⟩,
   ⟨areaIndex (3,5,9),false,(147797/200000)⟩, ⟨areaIndex (4,7,8),true,(180401/1000000)⟩, ⟨areaIndex (4,5,8),true,(19129/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[114, 104, 0, 106, 74],⟨areaIndex (4,5,8),true,(95651/1000000)⟩⟩, .regular ⟨.polynomial 5,[113, 100, 110, 0, 2],⟨areaIndex (4,7,8),true,(180411/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[76, 91, 6],⟨areaIndex (3,5,9),false,(738937/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 105, 103],⟨areaIndex (4,5,6),true,(281651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,0,5, true⟩,[95, 0, 123, 50, 131, 126],⟨areaIndex (0,5,6),true,(6479/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[93, 4, 5, 117, 80, 127],⟨areaIndex (0,5,8),true,(2963/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[94, 5, 6, 118, 121, 111, 9],⟨areaIndex (3,8,9),true,(57817/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[12, 5, 116, 120, 121, 7],⟨areaIndex (2,5,7),true,(139149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[5, 105, 1, 112, 126, 96, 10],⟨areaIndex (2,4,8),false,(155863/250000)⟩⟩, .regular ⟨.polynomial 10,[1, 117, 107],⟨areaIndex (2,5,9),true,(325149/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[114, 3, 107],⟨areaIndex (3,5,9),true,(95017/200000)⟩⟩, .regular ⟨.polynomial 1,[129, 1, 126, 125, 85],⟨areaIndex (2,4,9),true,(25129/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(25129/200000)⟩, ⟨areaIndex (3,5,9),true,(95017/200000)⟩, ⟨areaIndex (2,5,9),true,(325149/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(155863/250000)⟩, ⟨areaIndex (2,5,7),true,(139149/1000000)⟩, ⟨areaIndex (3,8,9),true,(57817/200000)⟩,
   ⟨areaIndex (0,5,8),true,(2963/15625)⟩, ⟨areaIndex (0,5,6),true,(6479/62500)⟩, ⟨areaIndex (4,5,6),true,(281651/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(738937/1000000)⟩, ⟨areaIndex (4,7,8),true,(180411/1000000)⟩, ⟨areaIndex (4,5,8),true,(95651/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 12,[106, 100, 87, 11, 134],⟨areaIndex (2,5,8),false,(281069/1000000)⟩⟩, .regular ⟨.polynomial 13,[88, 110, 7, 3, 106],⟨areaIndex (2,5,8),true,(143537/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[128, 118, 0, 120, 88],⟨areaIndex (4,5,8),true,(95653/1000000)⟩⟩, .regular ⟨.polynomial 5,[127, 114, 124, 0, 2],⟨areaIndex (4,7,8),true,(2819/15625)⟩⟩,
   .regular ⟨.polynomial 16,[90, 105, 6],⟨areaIndex (3,5,9),false,(738919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[105, 2, 3, 129, 92, 139],⟨areaIndex (0,5,8),true,(3793/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[106, 3, 4, 130, 133, 123, 7],⟨areaIndex (3,8,9),true,(289267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 128, 132, 133, 5],⟨areaIndex (2,5,7),true,(34789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 117, 1, 124, 138, 108, 8],⟨areaIndex (2,4,8),false,(311723/500000)⟩⟩, .regular ⟨.polynomial 10,[1, 129, 119],⟨areaIndex (2,5,9),true,(81289/250000)⟩⟩,
   .regular ⟨.polynomial 11,[126, 3, 119],⟨areaIndex (3,5,9),true,(475267/1000000)⟩⟩, .regular ⟨.polynomial 1,[141, 1, 138, 137, 97],⟨areaIndex (2,4,9),true,(62823/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(62823/500000)⟩, ⟨areaIndex (3,5,9),true,(475267/1000000)⟩, ⟨areaIndex (2,5,9),true,(81289/250000)⟩,
   ⟨areaIndex (2,4,8),false,(311723/500000)⟩, ⟨areaIndex (2,5,7),true,(34789/250000)⟩, ⟨areaIndex (3,8,9),true,(289267/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3793/20000)⟩, ⟨areaIndex (3,5,9),false,(738919/1000000)⟩, ⟨areaIndex (4,7,8),true,(2819/15625)⟩,
   ⟨areaIndex (4,5,8),true,(95653/1000000)⟩, ⟨areaIndex (2,5,8),true,(143537/1000000)⟩, ⟨areaIndex (2,5,8),false,(281069/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 12,[118, 112, 99, 9, 146],⟨areaIndex (2,5,8),false,(281067/1000000)⟩⟩, .regular ⟨.polynomial 13,[100, 122, 7, 3, 118],⟨areaIndex (2,5,8),true,(71773/500000)⟩⟩,
   .regular ⟨.polynomial 14,[140, 130, 0, 132, 100],⟨areaIndex (4,5,8),true,(47827/500000)⟩⟩, .regular ⟨.polynomial 5,[139, 126, 136, 0, 2],⟨areaIndex (4,7,8),true,(180417/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[102, 117, 6],⟨areaIndex (3,5,9),false,(23091/31250)⟩⟩, .regular ⟨.polynomial 18,[2, 131, 129],⟨areaIndex (4,5,6),true,(140827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[118, 3, 4, 142, 105, 152],⟨areaIndex (0,5,8),true,(94829/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[119, 4, 5, 143, 146, 136, 8],⟨areaIndex (3,8,9),true,(3617/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[11, 4, 141, 145, 146, 6],⟨areaIndex (2,5,7),true,(139159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[4, 130, 1, 137, 151, 121, 9],⟨areaIndex (2,4,8),false,(623443/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 142, 132],⟨areaIndex (2,5,9),true,(325159/1000000)⟩⟩, .regular ⟨.polynomial 11,[139, 3, 132],⟨areaIndex (3,5,9),true,(2971/6250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(2971/6250)⟩, ⟨areaIndex (2,5,9),true,(325159/1000000)⟩, ⟨areaIndex (2,4,8),false,(623443/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(139159/1000000)⟩, ⟨areaIndex (3,8,9),true,(3617/12500)⟩, ⟨areaIndex (0,5,8),true,(94829/500000)⟩,
   ⟨areaIndex (4,5,6),true,(140827/500000)⟩, ⟨areaIndex (3,5,9),false,(23091/31250)⟩, ⟨areaIndex (4,7,8),true,(180417/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(47827/500000)⟩, ⟨areaIndex (2,5,8),true,(71773/500000)⟩, ⟨areaIndex (2,5,8),false,(281067/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[161, 3, 111, 149, 124],⟨areaIndex (0,2,7),true,(99617/500000)⟩⟩, .regular ⟨.polynomial 12,[131, 125, 112, 10, 159],⟨areaIndex (2,5,8),false,(140533/500000)⟩⟩,
   .regular ⟨.polynomial 13,[113, 135, 7, 3, 131],⟨areaIndex (2,5,8),true,(143549/1000000)⟩⟩, .regular ⟨.polynomial 5,[151, 138, 148, 12, 1],⟨areaIndex (4,7,8),true,(90209/500000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 0, 139],⟨areaIndex (4,5,7),true,(23067/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[129, 14, 2, 153, 116, 163],⟨areaIndex (0,5,8),true,(189661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[8, 2, 151, 155, 117, 164, 0],⟨areaIndex (0,5,7),true,(102711/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(102711/250000)⟩, ⟨areaIndex (0,5,8),true,(189661/1000000)⟩, ⟨areaIndex (4,5,7),true,(23067/62500)⟩,
   ⟨areaIndex (4,7,8),true,(90209/500000)⟩, ⟨areaIndex (2,5,8),true,(143549/1000000)⟩, ⟨areaIndex (2,5,8),false,(140533/500000)⟩,
   ⟨areaIndex (0,2,7),true,(99617/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,7),true,(99617/500000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(6479/62500)⟩, ⟨areaIndex (0,5,7),true,(102711/250000)⟩, ⟨areaIndex (0,5,8),true,(189661/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(2971/6250)⟩, ⟨areaIndex (4,5,6),true,(140827/500000)⟩,
   ⟨areaIndex (4,5,7),true,(23067/62500)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllpmStage0
