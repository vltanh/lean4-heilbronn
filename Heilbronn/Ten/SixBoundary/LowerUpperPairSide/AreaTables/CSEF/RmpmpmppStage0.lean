module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(666111/1000000)), ((105659/1000000),(58437/200000)), ((440739/1000000),(881867/1000000)), ((606037/1000000),(907/1000)), ((105659/1000000),(58437/200000)), ((305033/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((71643/200000),(440929/500000)), ((30383/200000),(65421/100000)), ((276039/1000000),(391949/500000)), ((430543/1000000),(217683/250000)), ((324303/500000),(1)), ((119813/1000000),(595039/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(18966166703/25000000000)⟩, ⟨areaIndex (2,3,4),false,(2697433/3125000)⟩, ⟨areaIndex (1,5,9),false,(957212225701/1000000000000)⟩,
   ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,4,5),false,(58437/200000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩,
   ⟨areaIndex (1,2,9),false,(28867127007/62500000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,3,4),false,(414407423533/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(141563/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(74277/500000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(5438463153/25000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(85592576467/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (18966166703/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (2697433/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (957212225701/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (58437/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (704013608767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (28867127007/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (414407423533/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (141563/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (74277/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (5438463153/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (85592576467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 9 1 3 4 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 9 2 4 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 0 4 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 9 0 1 3 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 0 2 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 1 2 3 4

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 2 3 4 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,7,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,4,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,3,4,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,7,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,3,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (833/1000))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,3,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 8 1 2 4 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 1 5 0 2 4 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 8 0 4 7 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,3,4,7)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (4,7,8,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (3,4,7) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,2,4,7)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (3,4,7,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (1,4,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (2,8,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨9,1,2,4,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 4 7 0 1 2 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (1,4,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 8 1 4 7 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 38, 13],⟨areaIndex (0,4,7),false,(508189/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 41, 13],⟨areaIndex (0,8,9),false,(694189/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 26, 22],⟨areaIndex (4,7,9),false,(572647/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 26, 15],⟨areaIndex (2,8,9),false,(572647/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 35, 50, 39, 11],⟨areaIndex (0,1,9),true,(95809/1000000)⟩⟩, .regular ⟨.polynomial 5,[39, 35, 38, 36, 10],⟨areaIndex (1,4,7),true,(185179/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 26, 28, 27, 2],⟨areaIndex (2,4,7),true,(127811/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 19, 38, 21, 4],⟨areaIndex (1,4,8),true,(142781/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 20, 30, 22, 5],⟨areaIndex (2,4,8),true,(26693/200000)⟩⟩, .regular ⟨.polynomial 9,[51, 22, 47, 27, 8],⟨areaIndex (3,7,9),true,(20423/200000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 32, 49, 45, 13],⟨areaIndex (0,2,9),true,(146513/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 24, 49, 42, 19],⟨areaIndex (1,7,9),true,(6481/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(6481/62500)⟩, ⟨areaIndex (0,2,9),true,(146513/1000000)⟩, ⟨areaIndex (3,7,9),true,(20423/200000)⟩,
   ⟨areaIndex (2,4,8),true,(26693/200000)⟩, ⟨areaIndex (1,4,8),true,(142781/1000000)⟩, ⟨areaIndex (2,4,7),true,(127811/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(185179/1000000)⟩, ⟨areaIndex (0,1,9),true,(95809/1000000)⟩, ⟨areaIndex (2,8,9),false,(572647/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(572647/1000000)⟩, ⟨areaIndex (0,8,9),false,(694189/1000000)⟩, ⟨areaIndex (0,4,7),false,(508189/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[1, 25, 50, 34, 20],⟨areaIndex (2,7,9),true,(14971/125000)⟩⟩, .regular ⟨.polynomial 13,[47, 51, 31, 8, 46, 52, 22],⟨areaIndex (1,4,7),true,(19957/100000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 3, 35, 53, 5, 52, 12],⟨areaIndex (2,4,7),true,(130483/1000000)⟩⟩, .regular ⟨.polynomial 15,[28, 62, 53, 49, 54, 48, 20],⟨areaIndex (0,4,7),true,(253019/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[29, 63, 54, 50, 55, 49, 15],⟨areaIndex (1,3,9),true,(175259/500000)⟩⟩, .regular ⟨.polynomial 16,[64, 30, 50, 56, 61, 34, 20],⟨areaIndex (0,3,7),true,(135241/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[61, 29, 57, 39, 7, 32, 18],⟨areaIndex (0,7,8),true,(129703/1000000)⟩⟩, .regular ⟨.polynomial 18,[56, 33, 53, 40, 55, 34, 20],⟨areaIndex (1,7,8),true,(61163/500000)⟩⟩,
   .regular ⟨.polynomial 19,[39, 41, 45, 35, 48, 34, 21],⟨areaIndex (5,7,8),true,(6011/62500)⟩⟩, .regular ⟨.polynomial 20,[2, 59, 32],⟨areaIndex (0,8,9),true,(315703/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[28, 25, 44],⟨areaIndex (1,2,4),false,(82777/125000)⟩⟩, .regular ⟨.polynomial 22,[57, 6, 26],⟨areaIndex (3,4,9),true,(20499/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(20499/125000)⟩, ⟨areaIndex (1,2,4),false,(82777/125000)⟩, ⟨areaIndex (0,8,9),true,(315703/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(6011/62500)⟩, ⟨areaIndex (1,7,8),true,(61163/500000)⟩, ⟨areaIndex (0,7,8),true,(129703/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(135241/1000000)⟩, ⟨areaIndex (1,3,9),true,(175259/500000)⟩, ⟨areaIndex (0,4,7),true,(253019/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(130483/1000000)⟩, ⟨areaIndex (1,4,7),true,(19957/100000)⟩, ⟨areaIndex (2,7,9),true,(14971/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[4, 12, 35],⟨areaIndex (1,8,9),true,(159511/500000)⟩⟩, .regular ⟨.polynomial 24,[26, 52, 10],⟨areaIndex (3,4,7),false,(39981/62500)⟩⟩,
   .regular ⟨.polynomial 25,[26, 13, 39],⟨areaIndex (2,4,7),false,(359879/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 27, 14],⟨areaIndex (4,7,9),false,(127099/250000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 28, 40],⟨areaIndex (2,8,9),false,(266091/500000)⟩⟩, .regular ⟨.polynomial 27,[50, 16, 40],⟨areaIndex (2,8,9),true,(38221/125000)⟩⟩,
   .regular ⟨.polynomial 28,[67],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 29,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[41, 22, 70, 14, 80, 69, 67],⟨areaIndex (1,2,7),true,(57487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[41, 46, 71, 17, 79, 36],⟨areaIndex (1,4,7),false,(482869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,9, true⟩,[37, 47, 22, 20, 17, 10],⟨areaIndex (3,7,9),true,(64181/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[38, 47, 10, 27, 69, 11],⟨areaIndex (3,4,8),true,(12473/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(12473/125000)⟩, ⟨areaIndex (3,7,9),true,(64181/500000)⟩, ⟨areaIndex (1,4,7),false,(482869/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(57487/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(38221/125000)⟩, ⟨areaIndex (2,8,9),false,(266091/500000)⟩, ⟨areaIndex (4,7,9),false,(127099/250000)⟩,
   ⟨areaIndex (2,4,7),false,(359879/1000000)⟩, ⟨areaIndex (3,4,7),false,(39981/62500)⟩, ⟨areaIndex (1,8,9),true,(159511/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[37, 0, 27, 62, 84, 83, 82],⟨areaIndex (0,1,8),true,(5459/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[38, 1, 28, 63, 38],⟨areaIndex (2,3,8),false,(62993/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 53, 59, 65, 86, 85, 1],⟨areaIndex (0,1,7),true,(106931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[39, 51, 9, 30, 28, 47],⟨areaIndex (0,8,9),false,(299741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,4, false⟩,[40, 52, 10, 31, 40],⟨areaIndex (2,4,8),false,(359879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[41, 53, 11, 32, 70, 17],⟨areaIndex (3,4,8),true,(4557/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[13, 53, 29, 63, 33, 64],⟨areaIndex (2,4,7),true,(75657/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[17, 57, 58, 1, 90, 89, 4],⟨areaIndex (0,1,8),true,(115411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[16, 55, 56, 58, 1, 66],⟨areaIndex (2,4,8),true,(154631/1000000)⟩⟩, .support 30 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [14, 49] ⟨areaIndex (1,2,4),true,(124797/500000)⟩,
   .regular ⟨.polynomial 31,[27, 60],⟨areaIndex (0,4,9),true,(729553/1000000)⟩⟩, .regular ⟨.polynomial 32,[27, 61],⟨areaIndex (1,4,9),true,(11284/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(11284/15625)⟩, ⟨areaIndex (0,4,9),true,(729553/1000000)⟩, ⟨areaIndex (1,2,4),true,(124797/500000)⟩,
   ⟨areaIndex (2,4,8),true,(154631/1000000)⟩, ⟨areaIndex (0,1,8),true,(115411/1000000)⟩, ⟨areaIndex (2,4,7),true,(75657/500000)⟩,
   ⟨areaIndex (3,4,8),true,(4557/40000)⟩, ⟨areaIndex (2,4,8),false,(359879/1000000)⟩, ⟨areaIndex (0,8,9),false,(299741/500000)⟩,
   ⟨areaIndex (0,1,7),true,(106931/1000000)⟩, ⟨areaIndex (2,3,8),false,(62993/100000)⟩, ⟨areaIndex (0,1,8),true,(5459/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[69, 27],⟨areaIndex (2,3,5),true,(348013/500000)⟩⟩, .regular ⟨.polynomial 34,[31, 87, 14],⟨areaIndex (0,3,9),true,(356603/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 83, 77],⟨areaIndex (1,2,3),true,(150487/500000)⟩⟩, .regular ⟨.polynomial 2,[51, 8, 38],⟨areaIndex (4,7,9),false,(97513/200000)⟩⟩,
   .regular ⟨.polynomial 3,[52, 7, 64],⟨areaIndex (2,8,9),false,(63877/125000)⟩⟩, .regular ⟨.polynomial 4,[101, 5, 99, 88, 30],⟨areaIndex (0,1,9),true,(116259/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[100, 87, 15, 88, 20],⟨areaIndex (0,1,3),true,(88547/500000)⟩⟩, .regular ⟨.polynomial 6,[10, 42, 77, 76, 2],⟨areaIndex (2,4,7),true,(81271/500000)⟩⟩,
   .regular ⟨.polynomial 37,[102, 78, 9, 10, 59],⟨areaIndex (0,2,4),true,(57119/200000)⟩⟩, .regular ⟨.polynomial 38,[0, 70, 10, 1, 57],⟨areaIndex (0,4,7),true,(261339/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[99, 34, 11, 77, 68],⟨areaIndex (4,5,9),true,(100263/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 71, 12, 73, 7],⟨areaIndex (0,4,8),true,(94503/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(94503/500000)⟩, ⟨areaIndex (4,5,9),true,(100263/1000000)⟩, ⟨areaIndex (0,4,7),true,(261339/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(57119/200000)⟩, ⟨areaIndex (2,4,7),true,(81271/500000)⟩, ⟨areaIndex (0,1,3),true,(88547/500000)⟩,
   ⟨areaIndex (0,1,9),true,(116259/1000000)⟩, ⟨areaIndex (2,8,9),false,(63877/125000)⟩, ⟨areaIndex (4,7,9),false,(97513/200000)⟩,
   ⟨areaIndex (1,2,3),true,(150487/500000)⟩, ⟨areaIndex (0,3,9),true,(356603/1000000)⟩, ⟨areaIndex (2,3,5),true,(348013/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[14, 1, 92, 82, 63],⟨areaIndex (2,4,5),true,(109971/1000000)⟩⟩, .regular ⟨.polynomial 42,[90, 73, 16, 37, 61],⟨areaIndex (3,4,8),true,(237/2000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 74, 84, 76, 10],⟨areaIndex (2,4,8),true,(8169/50000)⟩⟩, .regular ⟨.polynomial 43,[84, 76, 50, 77, 36],⟨areaIndex (7,8,9),true,(103049/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[90, 78, 85, 2, 23],⟨areaIndex (3,7,8),true,(51361/500000)⟩⟩, .regular ⟨.polynomial 10,[11, 87, 18, 100, 68],⟨areaIndex (0,2,9),true,(519/3125)⟩⟩,
   .regular ⟨.polynomial 12,[0, 79, 104, 88, 74],⟨areaIndex (2,7,9),true,(125971/1000000)⟩⟩, .regular ⟨.polynomial 45,[17, 80, 105, 43, 75],⟨areaIndex (3,7,9),true,(65181/500000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 46, 90, 24, 103, 8, 71],⟨areaIndex (0,2,8),true,(98659/500000)⟩⟩, .regular ⟨.polynomial 14,[83, 3, 90, 22, 6, 107, 29],⟨areaIndex (2,4,7),true,(2567/15625)⟩⟩,
   .regular ⟨.polynomial 15,[83, 15, 108, 104, 23, 103, 69],⟨areaIndex (1,3,9),true,(90067/250000)⟩⟩, .regular ⟨.polynomial 47,[93, 116, 24, 40, 5, 103, 73],⟨areaIndex (0,2,4),true,(298403/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(298403/1000000)⟩, ⟨areaIndex (1,3,9),true,(90067/250000)⟩, ⟨areaIndex (2,4,7),true,(2567/15625)⟩,
   ⟨areaIndex (0,2,8),true,(98659/500000)⟩, ⟨areaIndex (3,7,9),true,(65181/500000)⟩, ⟨areaIndex (2,7,9),true,(125971/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(519/3125)⟩, ⟨areaIndex (3,7,8),true,(51361/500000)⟩, ⟨areaIndex (7,8,9),true,(103049/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(8169/50000)⟩, ⟨areaIndex (3,4,8),true,(237/2000)⟩, ⟨areaIndex (2,4,5),true,(109971/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[85, 3, 110, 9, 25, 93, 19],⟨areaIndex (0,4,7),true,(54047/200000)⟩⟩, .regular ⟨.polynomial 16,[18, 86, 106, 26, 34, 49, 76],⟨areaIndex (0,3,7),true,(75359/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 10, 27, 95, 8, 88, 74],⟨areaIndex (0,7,8),true,(6013/40000)⟩⟩, .regular ⟨.polynomial 18,[24, 89, 109, 96, 29, 10, 76],⟨areaIndex (1,7,8),true,(138391/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[95, 97, 15, 11, 27, 90, 77],⟨areaIndex (5,7,8),true,(98097/1000000)⟩⟩, .regular ⟨.polynomial 49,[111, 110, 43],⟨areaIndex (3,4,7),true,(158973/500000)⟩⟩,
   .regular ⟨.polynomial 22,[112, 7, 81],⟨areaIndex (3,4,9),true,(86871/500000)⟩⟩, .regular ⟨.polynomial 26,[16, 79, 91],⟨areaIndex (2,8,9),false,(502267/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[101, 13, 16],⟨areaIndex (2,8,9),true,(16101/50000)⟩⟩, .regular ⟨.polynomial 50,[95, 93, 17],⟨areaIndex (4,7,9),true,(289049/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[31],⟨areaIndex (1,2,5),true,(150487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[92, 15, 121, 9, 131, 32, 118],⟨areaIndex (1,2,7),true,(11757/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(11757/100000)⟩, ⟨areaIndex (1,2,5),true,(150487/500000)⟩, ⟨areaIndex (4,7,9),true,(289049/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(16101/50000)⟩, ⟨areaIndex (2,8,9),false,(502267/1000000)⟩, ⟨areaIndex (3,4,9),true,(86871/500000)⟩,
   ⟨areaIndex (3,4,7),true,(158973/500000)⟩, ⟨areaIndex (5,7,8),true,(98097/1000000)⟩, ⟨areaIndex (1,7,8),true,(138391/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(6013/40000)⟩, ⟨areaIndex (0,3,7),true,(75359/500000)⟩, ⟨areaIndex (0,4,7),true,(54047/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[92, 2, 122, 11, 92],⟨areaIndex (0,4,7),false,(24907/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[93, 3, 123, 12, 131, 88],⟨areaIndex (1,4,7),false,(117863/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, false⟩,[94, 4, 124, 13, 14, 86],⟨areaIndex (2,4,7),false,(2071/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,9, false⟩,[95, 5, 125, 14, 21, 109],⟨areaIndex (2,7,9),true,(127867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[89, 10, 18, 115, 136, 33, 134],⟨areaIndex (0,1,7),true,(110369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,2, true⟩,[89, 7, 1, 19, 66, 95],⟨areaIndex (1,2,7),false,(366523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[90, 8, 2, 20, 90],⟨areaIndex (4,7,9),false,(116623/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[91, 103, 10, 28, 19, 44],⟨areaIndex (0,4,8),true,(96847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[92, 104, 11, 29, 26, 100],⟨areaIndex (0,8,9),false,(70297/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[93, 105, 12, 30, 47, 45],⟨areaIndex (1,4,8),true,(93061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[94, 106, 13, 31, 123, 15],⟨areaIndex (3,4,8),true,(122491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[15, 31, 7, 116, 23, 3, 48],⟨areaIndex (0,4,7),true,(78599/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(78599/250000)⟩, ⟨areaIndex (3,4,8),true,(122491/1000000)⟩, ⟨areaIndex (1,4,8),true,(93061/500000)⟩,
   ⟨areaIndex (0,8,9),false,(70297/125000)⟩, ⟨areaIndex (0,4,8),true,(96847/500000)⟩, ⟨areaIndex (4,7,9),false,(116623/250000)⟩,
   ⟨areaIndex (1,2,7),false,(366523/1000000)⟩, ⟨areaIndex (0,1,7),true,(110369/1000000)⟩, ⟨areaIndex (2,7,9),true,(127867/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(2071/6250)⟩, ⟨areaIndex (1,4,7),false,(117863/250000)⟩, ⟨areaIndex (0,4,7),false,(24907/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[16, 32, 8, 117, 50, 2, 48],⟨areaIndex (1,4,7),true,(373/1250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[17, 33, 9, 118, 34, 119],⟨areaIndex (2,4,7),true,(85047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[7, 34, 110, 112, 0, 120],⟨areaIndex (2,4,8),true,(86133/500000)⟩⟩, .support 30 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [16, 103] ⟨areaIndex (1,2,4),true,(67313/250000)⟩,
   .regular ⟨.polynomial 31,[25, 114],⟨areaIndex (0,4,9),true,(30007/40000)⟩⟩, .regular ⟨.polynomial 32,[25, 115],⟨areaIndex (1,4,9),true,(738241/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[123, 25],⟨areaIndex (2,3,5),true,(697947/1000000)⟩⟩, .regular ⟨.polynomial 35,[19, 136, 130],⟨areaIndex (1,2,3),true,(30357/100000)⟩⟩,
   .regular ⟨.polynomial 2,[104, 6, 16],⟨areaIndex (4,7,9),false,(230343/500000)⟩⟩, .regular ⟨.polynomial 3,[105, 6, 117],⟨areaIndex (2,8,9),false,(493381/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 41, 120],⟨areaIndex (3,4,7),true,(318213/1000000)⟩⟩, .regular ⟨.polynomial 4,[155, 5, 153, 142, 84],⟨areaIndex (0,1,9),true,(23703/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(23703/200000)⟩, ⟨areaIndex (3,4,7),true,(318213/1000000)⟩, ⟨areaIndex (2,8,9),false,(493381/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(230343/500000)⟩, ⟨areaIndex (1,2,3),true,(30357/100000)⟩, ⟨areaIndex (2,3,5),true,(697947/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(738241/1000000)⟩, ⟨areaIndex (0,4,9),true,(30007/40000)⟩, ⟨areaIndex (1,2,4),true,(67313/250000)⟩,
   ⟨areaIndex (2,4,8),true,(86133/500000)⟩, ⟨areaIndex (2,4,7),true,(85047/500000)⟩, ⟨areaIndex (1,4,7),true,(373/1250)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[154, 141, 19, 142, 22],⟨areaIndex (0,1,3),true,(37309/200000)⟩⟩, .regular ⟨.polynomial 6,[10, 21, 131, 130, 3],⟨areaIndex (2,4,7),true,(175461/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[151, 31, 9, 129, 120],⟨areaIndex (4,5,9),true,(103671/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 123, 10, 125, 6],⟨areaIndex (0,4,8),true,(214907/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 1, 144, 134, 115],⟨areaIndex (2,4,5),true,(113201/1000000)⟩⟩, .regular ⟨.polynomial 7,[16, 125, 11, 127, 8],⟨areaIndex (1,4,8),true,(209269/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[143, 126, 15, 35, 114],⟨areaIndex (3,4,8),true,(62263/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 127, 137, 129, 10],⟨areaIndex (2,4,8),true,(1097/6250)⟩⟩,
   .regular ⟨.polynomial 52,[27, 34, 154, 19, 31],⟨areaIndex (1,7,9),true,(119751/1000000)⟩⟩, .regular ⟨.polynomial 9,[43, 35, 155, 10, 32],⟨areaIndex (3,7,9),true,(146863/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[145, 132, 139, 11, 31],⟨areaIndex (3,7,8),true,(115411/1000000)⟩⟩, .regular ⟨.polynomial 43,[140, 37, 31, 133, 32],⟨areaIndex (7,8,9),true,(29253/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(29253/250000)⟩, ⟨areaIndex (3,7,8),true,(115411/1000000)⟩, ⟨areaIndex (3,7,9),true,(146863/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(119751/1000000)⟩, ⟨areaIndex (2,4,8),true,(1097/6250)⟩, ⟨areaIndex (3,4,8),true,(62263/500000)⟩,
   ⟨areaIndex (1,4,8),true,(209269/1000000)⟩, ⟨areaIndex (2,4,5),true,(113201/1000000)⟩, ⟨areaIndex (0,4,8),true,(214907/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(103671/1000000)⟩, ⟨areaIndex (2,4,7),true,(175461/1000000)⟩, ⟨areaIndex (0,1,3),true,(37309/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 10,[12, 142, 19, 155, 123],⟨areaIndex (0,2,9),true,(6799/40000)⟩⟩, .regular ⟨.polynomial 12,[0, 39, 159, 143, 129],⟨areaIndex (2,7,9),true,(64573/500000)⟩⟩,
   .regular ⟨.polynomial 14,[136, 1, 143, 21, 6, 160, 29],⟨areaIndex (2,4,7),true,(18119/100000)⟩⟩, .regular ⟨.polynomial 15,[41, 14, 161, 157, 22, 156, 38],⟨areaIndex (1,3,9),true,(190221/500000)⟩⟩,
   .regular ⟨.polynomial 47,[146, 169, 23, 41, 3, 156, 126],⟨areaIndex (0,2,4),true,(64413/200000)⟩⟩, .regular ⟨.polynomial 16,[16, 43, 158, 24, 36, 46, 128],⟨areaIndex (0,3,7),true,(7987/50000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 6, 25, 147, 5, 140, 126],⟨areaIndex (0,7,8),true,(20309/125000)⟩⟩, .regular ⟨.polynomial 19,[146, 148, 14, 8, 24, 141, 128],⟨areaIndex (5,7,8),true,(100353/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[38, 42, 5],⟨areaIndex (1,2,4),false,(131357/200000)⟩⟩, .regular ⟨.polynomial 22,[163, 5, 132],⟨areaIndex (3,4,9),true,(48479/250000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 130, 142],⟨areaIndex (2,8,9),false,(490127/1000000)⟩⟩, .regular ⟨.polynomial 27,[152, 9, 11],⟨areaIndex (2,8,9),true,(169579/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(169579/500000)⟩, ⟨areaIndex (2,8,9),false,(490127/1000000)⟩, ⟨areaIndex (3,4,9),true,(48479/250000)⟩,
   ⟨areaIndex (1,2,4),false,(131357/200000)⟩, ⟨areaIndex (5,7,8),true,(100353/1000000)⟩, ⟨areaIndex (0,7,8),true,(20309/125000)⟩,
   ⟨areaIndex (0,3,7),true,(7987/50000)⟩, ⟨areaIndex (0,2,4),true,(64413/200000)⟩, ⟨areaIndex (1,3,9),true,(190221/500000)⟩,
   ⟨areaIndex (2,4,7),true,(18119/100000)⟩, ⟨areaIndex (2,7,9),true,(64573/500000)⟩, ⟨areaIndex (0,2,9),true,(6799/40000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 55,[17, 13, 146],⟨areaIndex (3,4,7),true,(332937/1000000)⟩⟩, .regular ⟨.polynomial 50,[147, 145, 13],⟨areaIndex (4,7,9),true,(75753/250000)⟩⟩,
   .regular ⟨.polynomial 28,[30],⟨areaIndex (1,2,5),true,(30357/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[144, 17, 173, 9, 183, 31, 170],⟨areaIndex (1,2,7),true,(117877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[144, 2, 174, 40, 144],⟨areaIndex (0,4,7),false,(484177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[145, 3, 175, 41, 183, 140],⟨areaIndex (1,4,7),false,(113897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, false⟩,[146, 4, 176, 42, 13, 138],⟨areaIndex (2,4,7),false,(153223/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,9, false⟩,[147, 5, 177, 43, 18, 161],⟨areaIndex (2,7,9),true,(65921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[141, 7, 17, 167, 188, 31, 186],⟨areaIndex (0,1,7),true,(113999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[141, 7, 1, 18, 141],⟨areaIndex (4,7,9),false,(89123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[142, 154, 10, 26, 21, 150],⟨areaIndex (0,8,9),false,(547813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[143, 155, 11, 27, 172, 13],⟨areaIndex (3,4,8),true,(129939/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(129939/1000000)⟩, ⟨areaIndex (0,8,9),false,(547813/1000000)⟩, ⟨areaIndex (4,7,9),false,(89123/200000)⟩,
   ⟨areaIndex (0,1,7),true,(113999/1000000)⟩, ⟨areaIndex (2,7,9),true,(65921/500000)⟩, ⟨areaIndex (2,4,7),false,(153223/500000)⟩,
   ⟨areaIndex (1,4,7),false,(113897/250000)⟩, ⟨areaIndex (0,4,7),false,(484177/1000000)⟩, ⟨areaIndex (1,2,7),true,(117877/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(30357/100000)⟩, ⟨areaIndex (4,7,9),true,(75753/250000)⟩, ⟨areaIndex (3,4,7),true,(332937/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[13, 24, 4, 165, 19, 32, 43],⟨areaIndex (0,4,7),true,(68411/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[14, 25, 5, 166, 45, 31, 43],⟨areaIndex (1,4,7),true,(323959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[4, 26, 158, 160, 23, 168],⟨areaIndex (2,4,8),true,(45663/250000)⟩⟩, .support 30 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [12, 151] ⟨areaIndex (1,2,4),true,(135787/500000)⟩,
   .regular ⟨.polynomial 31,[21, 162],⟨areaIndex (0,4,9),true,(381161/500000)⟩⟩, .regular ⟨.polynomial 33,[170, 21],⟨areaIndex (2,3,5),true,(700203/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[158, 5, 188],⟨areaIndex (4,7,9),false,(222567/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 184, 178],⟨areaIndex (1,2,3),true,(303877/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 35, 18],⟨areaIndex (1,4,9),true,(373361/500000)⟩⟩, .regular ⟨.polynomial 3,[153, 6, 165],⟨areaIndex (2,8,9),false,(96599/200000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 175, 34],⟨areaIndex (2,7,9),false,(272983/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 36, 169],⟨areaIndex (3,4,7),true,(6767/20000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(6767/20000)⟩, ⟨areaIndex (2,7,9),false,(272983/1000000)⟩, ⟨areaIndex (2,8,9),false,(96599/200000)⟩,
   ⟨areaIndex (1,4,9),true,(373361/500000)⟩, ⟨areaIndex (1,2,3),true,(303877/1000000)⟩, ⟨areaIndex (4,7,9),false,(222567/500000)⟩,
   ⟨areaIndex (2,3,5),true,(700203/1000000)⟩, ⟨areaIndex (0,4,9),true,(381161/500000)⟩, ⟨areaIndex (1,2,4),true,(135787/500000)⟩,
   ⟨areaIndex (2,4,8),true,(45663/250000)⟩, ⟨areaIndex (1,4,7),true,(323959/1000000)⟩, ⟨areaIndex (0,4,7),true,(68411/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 4,[204, 3, 202, 191, 27],⟨areaIndex (0,1,9),true,(15087/125000)⟩⟩, .regular ⟨.polynomial 36,[203, 190, 16, 191, 19],⟨areaIndex (0,1,3),true,(4967/25000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 18, 180, 179, 4],⟨areaIndex (2,4,7),true,(91743/500000)⟩⟩, .regular ⟨.polynomial 39,[200, 29, 10, 178, 169],⟨areaIndex (4,5,9),true,(107297/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 172, 11, 174, 9],⟨areaIndex (0,4,8),true,(57683/250000)⟩⟩, .regular ⟨.polynomial 41,[13, 1, 193, 183, 164],⟨areaIndex (2,4,5),true,(114571/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[16, 174, 9, 176, 11],⟨areaIndex (1,4,8),true,(55923/250000)⟩⟩, .regular ⟨.polynomial 42,[192, 175, 16, 33, 163],⟨areaIndex (3,4,8),true,(65881/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 176, 186, 178, 13],⟨areaIndex (2,4,8),true,(183329/1000000)⟩⟩, .regular ⟨.polynomial 52,[24, 31, 203, 19, 28],⟨areaIndex (1,7,9),true,(133569/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[40, 32, 204, 10, 29],⟨areaIndex (3,7,9),true,(164959/1000000)⟩⟩, .regular ⟨.polynomial 58,[31, 33, 1, 8, 29],⟨areaIndex (2,7,9),true,(66097/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(66097/500000)⟩, ⟨areaIndex (3,7,9),true,(164959/1000000)⟩, ⟨areaIndex (1,7,9),true,(133569/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(183329/1000000)⟩, ⟨areaIndex (3,4,8),true,(65881/500000)⟩, ⟨areaIndex (1,4,8),true,(55923/250000)⟩,
   ⟨areaIndex (2,4,5),true,(114571/1000000)⟩, ⟨areaIndex (0,4,8),true,(57683/250000)⟩, ⟨areaIndex (4,5,9),true,(107297/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(91743/500000)⟩, ⟨areaIndex (0,1,3),true,(4967/25000)⟩, ⟨areaIndex (0,1,9),true,(15087/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 58,[30, 13, 2, 9, 34],⟨areaIndex (1,2,7),false,(164779/500000)⟩⟩, .regular ⟨.polynomial 53,[196, 183, 190, 13, 30],⟨areaIndex (3,7,8),true,(26181/200000)⟩⟩,
   .regular ⟨.polynomial 43,[191, 36, 2, 184, 31],⟨areaIndex (7,8,9),true,(5283/40000)⟩⟩, .regular ⟨.polynomial 10,[14, 193, 22, 206, 174],⟨areaIndex (0,2,9),true,(17293/100000)⟩⟩,
   .regular ⟨.polynomial 59,[207, 38, 6, 194, 175],⟨areaIndex (2,7,9),true,(135157/1000000)⟩⟩, .regular ⟨.polynomial 14,[187, 1, 194, 24, 8, 211, 30],⟨areaIndex (2,4,7),true,(23737/125000)⟩⟩,
   .regular ⟨.polynomial 15,[40, 16, 212, 208, 25, 207, 37],⟨areaIndex (1,3,9),true,(406721/1000000)⟩⟩, .regular ⟨.polynomial 47,[197, 220, 26, 40, 3, 207, 177],⟨areaIndex (0,2,4),true,(328277/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[224, 42, 211, 31, 19, 2, 38],⟨areaIndex (0,2,9),true,(90993/500000)⟩⟩, .regular ⟨.polynomial 16,[19, 43, 210, 28, 36, 47, 180],⟨areaIndex (0,3,7),true,(21413/125000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 7, 29, 199, 1, 192, 178],⟨areaIndex (0,7,8),true,(17291/100000)⟩⟩, .regular ⟨.polynomial 19,[198, 200, 17, 9, 29, 193, 180],⟨areaIndex (5,7,8),true,(20567/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(20567/200000)⟩, ⟨areaIndex (0,7,8),true,(17291/100000)⟩, ⟨areaIndex (0,3,7),true,(21413/125000)⟩,
   ⟨areaIndex (0,2,9),true,(90993/500000)⟩, ⟨areaIndex (0,2,4),true,(328277/1000000)⟩, ⟨areaIndex (1,3,9),true,(406721/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(23737/125000)⟩, ⟨areaIndex (2,7,9),true,(135157/1000000)⟩, ⟨areaIndex (0,2,9),true,(17293/100000)⟩,
   ⟨areaIndex (7,8,9),true,(5283/40000)⟩, ⟨areaIndex (3,7,8),true,(26181/200000)⟩, ⟨areaIndex (1,2,7),false,(164779/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 54,[11, 42, 6],⟨areaIndex (1,2,4),false,(2381/4000)⟩⟩, .regular ⟨.polynomial 22,[215, 6, 184],⟨areaIndex (3,4,9),true,(44039/200000)⟩⟩,
   .regular ⟨.polynomial 61,[36, 16, 48],⟨areaIndex (1,4,9),true,(38027/50000)⟩⟩, .regular ⟨.polynomial 26,[18, 183, 195],⟨areaIndex (2,8,9),false,(241159/500000)⟩⟩,
   .regular ⟨.polynomial 27,[205, 11, 13],⟨areaIndex (2,8,9),true,(45029/125000)⟩⟩, .regular ⟨.polynomial 55,[21, 15, 199],⟨areaIndex (3,4,7),true,(355667/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[200, 198, 15],⟨areaIndex (4,7,9),true,(12723/40000)⟩⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (1,2,5),true,(303877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[197, 21, 226, 10, 236, 36, 223],⟨areaIndex (1,2,7),true,(117913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[197, 2, 227, 44, 197],⟨areaIndex (0,4,7),false,(234557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[198, 3, 228, 45, 236, 193],⟨areaIndex (1,4,7),false,(17539/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,9, false⟩,[199, 4, 229, 46, 14, 213],⟨areaIndex (2,7,9),true,(139091/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(139091/1000000)⟩, ⟨areaIndex (1,4,7),false,(17539/40000)⟩, ⟨areaIndex (0,4,7),false,(234557/500000)⟩,
   ⟨areaIndex (1,2,7),true,(117913/1000000)⟩, ⟨areaIndex (1,2,5),true,(303877/1000000)⟩, ⟨areaIndex (4,7,9),true,(12723/40000)⟩,
   ⟨areaIndex (3,4,7),true,(355667/1000000)⟩, ⟨areaIndex (2,8,9),true,(45029/125000)⟩, ⟨areaIndex (2,8,9),false,(241159/500000)⟩,
   ⟨areaIndex (1,4,9),true,(38027/50000)⟩, ⟨areaIndex (3,4,9),true,(44039/200000)⟩, ⟨areaIndex (1,2,4),false,(2381/4000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[195, 5, 26, 46, 44, 192],⟨areaIndex (2,4,7),false,(278943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[194, 7, 19, 220, 241, 35, 239],⟨areaIndex (0,1,7),true,(117613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[195, 8, 20, 221, 162, 213],⟨areaIndex (3,5,7),false,(599723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[195, 8, 3, 21, 195],⟨areaIndex (4,7,9),false,(21483/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[196, 208, 11, 31, 19, 204],⟨areaIndex (0,8,9),false,(537281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[197, 209, 12, 32, 226, 15],⟨areaIndex (3,4,8),true,(27657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[14, 27, 6, 219, 22, 37, 49],⟨areaIndex (0,4,7),true,(359943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[15, 28, 7, 220, 51, 36, 16],⟨areaIndex (1,4,7),true,(170159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 20, 30, 216, 48, 12, 11],⟨areaIndex (1,2,8),true,(190391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,7, true⟩,[5, 30, 213, 215, 10, 35],⟨areaIndex (1,7,8),false,(54937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[6, 31, 214, 216, 28, 224],⟨areaIndex (2,4,8),true,(191319/1000000)⟩⟩, .support 30 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [15, 207] ⟨areaIndex (1,2,4),true,(271849/1000000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(271849/1000000)⟩, ⟨areaIndex (2,4,8),true,(191319/1000000)⟩, ⟨areaIndex (1,7,8),false,(54937/250000)⟩,
   ⟨areaIndex (1,2,8),true,(190391/1000000)⟩, ⟨areaIndex (1,4,7),true,(170159/500000)⟩, ⟨areaIndex (0,4,7),true,(359943/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(27657/200000)⟩, ⟨areaIndex (0,8,9),false,(537281/1000000)⟩, ⟨areaIndex (4,7,9),false,(21483/50000)⟩,
   ⟨areaIndex (3,5,7),false,(599723/1000000)⟩, ⟨areaIndex (0,1,7),true,(117613/1000000)⟩, ⟨areaIndex (2,4,7),false,(278943/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[25, 218],⟨areaIndex (0,4,9),true,(19319/25000)⟩⟩, .regular ⟨.polynomial 35,[16, 238, 232],⟨areaIndex (1,2,3),true,(303913/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 40, 19],⟨areaIndex (1,4,9),true,(395981/500000)⟩⟩, .regular ⟨.polynomial 56,[210, 7, 41],⟨areaIndex (4,7,9),false,(210227/500000)⟩⟩,
   .regular ⟨.polynomial 3,[208, 5, 220],⟨areaIndex (2,8,9),false,(59291/125000)⟩⟩, .regular ⟨.polynomial 51,[11, 39, 223],⟨areaIndex (3,4,7),true,(36219/100000)⟩⟩,
   .regular ⟨.polynomial 4,[258, 3, 256, 245, 29],⟨areaIndex (0,1,9),true,(140241/1000000)⟩⟩, .regular ⟨.polynomial 36,[257, 244, 17, 245, 20],⟨areaIndex (0,1,3),true,(53067/250000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 20, 234, 233, 3],⟨areaIndex (2,4,7),true,(48043/250000)⟩⟩, .regular ⟨.polynomial 7,[13, 225, 6, 227, 5],⟨areaIndex (1,4,8),true,(15653/62500)⟩⟩,
   .regular ⟨.polynomial 42,[243, 226, 11, 32, 214],⟨areaIndex (3,4,8),true,(35151/250000)⟩⟩, .regular ⟨.polynomial 8,[2, 227, 237, 229, 7],⟨areaIndex (2,4,8),true,(196011/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(196011/1000000)⟩, ⟨areaIndex (3,4,8),true,(35151/250000)⟩, ⟨areaIndex (1,4,8),true,(15653/62500)⟩,
   ⟨areaIndex (2,4,7),true,(48043/250000)⟩, ⟨areaIndex (0,1,3),true,(53067/250000)⟩, ⟨areaIndex (0,1,9),true,(140241/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(36219/100000)⟩, ⟨areaIndex (2,8,9),false,(59291/125000)⟩, ⟨areaIndex (4,7,9),false,(210227/500000)⟩,
   ⟨areaIndex (1,4,9),true,(395981/500000)⟩, ⟨areaIndex (1,2,3),true,(303913/1000000)⟩, ⟨areaIndex (0,4,9),true,(19319/25000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 62,[22, 6, 17, 249, 25],⟨areaIndex (0,3,7),true,(86747/500000)⟩⟩, .regular ⟨.polynomial 52,[23, 30, 255, 17, 27],⟨areaIndex (1,7,9),true,(36803/250000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 31, 256, 8, 28],⟨areaIndex (3,7,9),true,(189437/1000000)⟩⟩, .regular ⟨.polynomial 63,[30, 233, 19, 240, 17],⟨areaIndex (2,4,7),true,(24241/125000)⟩⟩,
   .regular ⟨.polynomial 58,[31, 33, 2, 0, 29],⟨areaIndex (2,7,9),true,(37661/250000)⟩⟩, .regular ⟨.polynomial 53,[248, 235, 242, 11, 28],⟨areaIndex (3,7,8),true,(151761/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[243, 35, 1, 236, 29],⟨areaIndex (7,8,9),true,(156271/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 245, 18, 258, 226],⟨areaIndex (0,2,9),true,(94591/500000)⟩⟩,
   .regular ⟨.polynomial 14,[238, 0, 245, 19, 8, 262, 27],⟨areaIndex (2,4,7),true,(100217/500000)⟩⟩, .regular ⟨.polynomial 47,[247, 270, 20, 37, 1, 257, 227],⟨areaIndex (0,2,4),true,(33363/100000)⟩⟩,
   .regular ⟨.polynomial 64,[39, 25, 8, 10, 19, 247, 17],⟨areaIndex (1,4,7),true,(343783/1000000)⟩⟩, .regular ⟨.polynomial 60,[275, 40, 262, 28, 16, 2, 36],⟨areaIndex (0,2,9),true,(207913/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(207913/1000000)⟩, ⟨areaIndex (1,4,7),true,(343783/1000000)⟩, ⟨areaIndex (0,2,4),true,(33363/100000)⟩,
   ⟨areaIndex (2,4,7),true,(100217/500000)⟩, ⟨areaIndex (0,2,9),true,(94591/500000)⟩, ⟨areaIndex (7,8,9),true,(156271/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(151761/1000000)⟩, ⟨areaIndex (2,7,9),true,(37661/250000)⟩, ⟨areaIndex (2,4,7),true,(24241/125000)⟩,
   ⟨areaIndex (3,7,9),true,(189437/1000000)⟩, ⟨areaIndex (1,7,9),true,(36803/250000)⟩, ⟨areaIndex (0,3,7),true,(86747/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 16,[16, 41, 261, 23, 34, 46, 231],⟨areaIndex (0,3,7),true,(23101/125000)⟩⟩, .regular ⟨.polynomial 17,[3, 6, 24, 250, 1, 243, 229],⟨areaIndex (0,7,8),true,(9447/50000)⟩⟩,
   .regular ⟨.polynomial 61,[3, 12, 43],⟨areaIndex (1,4,9),true,(80907/100000)⟩⟩, .regular ⟨.polynomial 61,[4, 234, 13],⟨areaIndex (4,7,9),false,(201673/500000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 232, 244],⟨areaIndex (2,8,9),false,(117409/250000)⟩⟩, .regular ⟨.polynomial 55,[18, 11, 247],⟨areaIndex (3,4,7),true,(77073/200000)⟩⟩,
   .regular ⟨.polynomial 50,[248, 246, 11],⟨areaIndex (4,7,9),true,(342271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[244, 16, 273, 6, 283, 29, 270],⟨areaIndex (1,2,7),true,(117917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[244, 1, 274, 37, 244],⟨areaIndex (0,4,7),false,(222459/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,9, false⟩,[245, 2, 275, 38, 9, 259],⟨areaIndex (2,7,9),true,(2409/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[241, 3, 20, 11, 241],⟨areaIndex (1,4,7),false,(202429/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[242, 4, 21, 12, 35, 239],⟨areaIndex (2,4,7),false,(239393/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(239393/1000000)⟩, ⟨areaIndex (1,4,7),false,(202429/500000)⟩, ⟨areaIndex (2,7,9),true,(2409/15625)⟩,
   ⟨areaIndex (0,4,7),false,(222459/500000)⟩, ⟨areaIndex (1,2,7),true,(117917/1000000)⟩, ⟨areaIndex (4,7,9),true,(342271/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(77073/200000)⟩, ⟨areaIndex (2,8,9),false,(117409/250000)⟩, ⟨areaIndex (4,7,9),false,(201673/500000)⟩,
   ⟨areaIndex (1,4,9),true,(80907/100000)⟩, ⟨areaIndex (0,7,8),true,(9447/50000)⟩, ⟨areaIndex (0,3,7),true,(23101/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[241, 6, 15, 267, 288, 28, 286],⟨areaIndex (0,1,7),true,(61029/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[8, 18, 3, 262, 37, 27, 10],⟨areaIndex (1,4,7),true,(36819/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,7, true⟩,[10, 19, 254, 256, 5, 280],⟨areaIndex (0,7,8),false,(43661/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,7, true⟩,[11, 20, 255, 257, 4, 25],⟨areaIndex (1,7,8),false,(92109/500000)⟩⟩,
   .regular ⟨.polynomial 56,[247, 2, 9],⟨areaIndex (1,7,9),false,(4597/25000)⟩⟩, .regular ⟨.polynomial 65,[4, 266, 15, 9, 1],⟨areaIndex (0,2,7),true,(91279/500000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 11, 284, 4, 1],⟨areaIndex (0,4,7),true,(206707/500000)⟩⟩, .regular ⟨.polynomial 66,[1, 261, 0, 268, 7],⟨areaIndex (0,7,8),true,(57881/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(57881/250000)⟩, ⟨areaIndex (0,4,7),true,(206707/500000)⟩, ⟨areaIndex (0,2,7),true,(91279/500000)⟩,
   ⟨areaIndex (1,7,9),false,(4597/25000)⟩, ⟨areaIndex (1,7,8),false,(92109/500000)⟩, ⟨areaIndex (0,7,8),false,(43661/200000)⟩,
   ⟨areaIndex (1,4,7),true,(36819/100000)⟩, ⟨areaIndex (0,1,7),true,(61029/500000)⟩] ++ state19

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
  exact false_of_endpoints (l := 0) (u := 5)
    (index := areaIndex (0,7,8)) (low := (57881/250000))
    (high := (43661/200000)) hb21
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpmppStage0
