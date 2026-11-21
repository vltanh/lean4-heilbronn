module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(42309/62500)), ((105659/1000000),(299233/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(299233/1000000)), ((60893/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((82713/250000),(813887/1000000)), ((151479/1000000),(164007/250000)), ((269073/1000000),(811241/1000000)), ((398811/1000000),(55091/62500)), ((26031/40000),(1)), ((119813/1000000),(157/250))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(198815537/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,9),false,(7616541/15625000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,2,9),false,(10292763/15625000)⟩,
   ⟨areaIndex (0,1,4),false,(299233/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(11981378631/62500000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (198815537/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (7616541/15625000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (10292763/15625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (11981378631/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 8 1 2 4 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 9 2 4 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 8 0 4 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 8 1 4 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 7 1 2 4 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 7 2 3 5 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 0 2 4 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 8 1 2 4 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 2 3 4 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,4,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,4,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,3,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,4,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,4,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation41 : Relation := .fan (0,1,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,4,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 7 1 3 4 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 8 1 3 4 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,4,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,7,8,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (4,7,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 3 2 5 7 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,2,4,7)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 4 7 0 1 2 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (1,4,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,4,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 1 9 2 4 7 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (0,1,7,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,7,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (2,8,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 38, 12],⟨areaIndex (0,4,7),false,(508189/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 41, 12],⟨areaIndex (0,8,9),false,(694189/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 31, 27],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 3,[3, 28, 24],⟨areaIndex (4,7,9),false,(609263/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 28, 15],⟨areaIndex (2,8,9),false,(609263/1000000)⟩⟩, .regular ⟨.polynomial 5,[52, 37, 50, 40, 11],⟨areaIndex (0,1,9),true,(95809/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 29, 48, 41, 14],⟨areaIndex (1,2,4),true,(62521/500000)⟩⟩, .regular ⟨.polynomial 7,[31, 28, 30, 29, 2],⟨areaIndex (2,4,7),true,(12013/100000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 25, 36, 28, 9],⟨areaIndex (3,4,8),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 9,[51, 21, 48, 1, 9],⟨areaIndex (0,4,7),true,(21511/125000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 21, 49, 23, 6],⟨areaIndex (0,4,8),true,(66101/500000)⟩⟩, .regular ⟨.polynomial 11,[4, 23, 43, 3, 11],⟨areaIndex (1,4,7),true,(148701/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(148701/1000000)⟩, ⟨areaIndex (0,4,8),true,(66101/500000)⟩, ⟨areaIndex (0,4,7),true,(21511/125000)⟩,
   ⟨areaIndex (3,4,8),true,(93731/1000000)⟩, ⟨areaIndex (2,4,7),true,(12013/100000)⟩, ⟨areaIndex (1,2,4),true,(62521/500000)⟩,
   ⟨areaIndex (0,1,9),true,(95809/1000000)⟩, ⟨areaIndex (2,8,9),false,(609263/1000000)⟩, ⟨areaIndex (4,7,9),false,(609263/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(170893/250000)⟩, ⟨areaIndex (0,8,9),false,(694189/1000000)⟩, ⟨areaIndex (0,4,7),false,(508189/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 23, 44, 25, 8],⟨areaIndex (1,4,8),true,(16079/125000)⟩⟩, .regular ⟨.polynomial 13,[44, 26, 5, 4, 10],⟨areaIndex (2,4,8),true,(11089/100000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 25, 0, 32, 14],⟨areaIndex (3,4,8),true,(753/8000)⟩⟩, .regular ⟨.polynomial 15,[7, 26, 38, 28, 11],⟨areaIndex (2,4,8),true,(124271/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 28, 54, 35, 15],⟨areaIndex (3,7,9),true,(20423/200000)⟩⟩, .regular ⟨.polynomial 17,[11, 40, 56, 52, 20],⟨areaIndex (0,2,9),true,(146513/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 30, 56, 50, 25],⟨areaIndex (1,7,9),true,(6481/62500)⟩⟩, .regular ⟨.polynomial 19,[12, 56, 42, 62, 54, 8, 22],⟨areaIndex (0,2,8),true,(62461/500000)⟩⟩,
   .regular ⟨.polynomial 20,[33, 2, 42, 59, 4, 58, 18],⟨areaIndex (2,4,7),true,(129251/1000000)⟩⟩, .regular ⟨.polynomial 21,[33, 1, 59, 5, 60, 43, 16],⟨areaIndex (0,4,7),true,(182109/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[34, 58, 3, 6, 54, 44, 17],⟨areaIndex (1,4,7),true,(21209/125000)⟩⟩, .regular ⟨.polynomial 23,[16, 6, 46, 57, 58, 42, 26],⟨areaIndex (2,3,7),true,(1804/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(1804/15625)⟩, ⟨areaIndex (1,4,7),true,(21209/125000)⟩, ⟨areaIndex (0,4,7),true,(182109/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(129251/1000000)⟩, ⟨areaIndex (0,2,8),true,(62461/500000)⟩, ⟨areaIndex (1,7,9),true,(6481/62500)⟩,
   ⟨areaIndex (0,2,9),true,(146513/1000000)⟩, ⟨areaIndex (3,7,9),true,(20423/200000)⟩, ⟨areaIndex (2,4,8),true,(124271/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(753/8000)⟩, ⟨areaIndex (2,4,8),true,(11089/100000)⟩, ⟨areaIndex (1,4,8),true,(16079/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[54, 37, 41, 3, 52, 39, 21],⟨areaIndex (2,5,8),true,(149961/1000000)⟩⟩, .regular ⟨.polynomial 25,[67, 35, 64, 47, 7, 38, 25],⟨areaIndex (0,7,8),true,(120709/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 36, 58, 48, 61, 39, 26],⟨areaIndex (1,7,8),true,(3333/31250)⟩⟩, .regular ⟨.polynomial 27,[47, 49, 53, 43, 57, 40, 29],⟨areaIndex (5,7,8),true,(95469/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[37, 67, 31],⟨areaIndex (0,1,9),false,(249787/500000)⟩⟩, .regular ⟨.polynomial 29,[3, 67, 39],⟨areaIndex (0,8,9),true,(306709/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[35, 33, 53],⟨areaIndex (1,2,4),false,(3439/5000)⟩⟩, .regular ⟨.polynomial 31,[33, 7, 10],⟨areaIndex (3,4,7),false,(124973/200000)⟩⟩,
   .regular ⟨.polynomial 32,[34, 16, 17],⟨areaIndex (2,3,8),false,(81397/125000)⟩⟩, .regular ⟨.polynomial 33,[9, 55, 49],⟨areaIndex (2,3,8),true,(18841/62500)⟩⟩,
   .regular ⟨.polynomial 34,[18, 34, 45],⟨areaIndex (2,8,9),false,(72249/125000)⟩⟩, .regular ⟨.polynomial 35,[20, 51, 48],⟨areaIndex (3,4,7),true,(2241/8000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(2241/8000)⟩, ⟨areaIndex (2,8,9),false,(72249/125000)⟩, ⟨areaIndex (2,3,8),true,(18841/62500)⟩,
   ⟨areaIndex (2,3,8),false,(81397/125000)⟩, ⟨areaIndex (3,4,7),false,(124973/200000)⟩, ⟨areaIndex (1,2,4),false,(3439/5000)⟩,
   ⟨areaIndex (0,8,9),true,(306709/1000000)⟩, ⟨areaIndex (0,1,9),false,(249787/500000)⟩, ⟨areaIndex (5,7,8),true,(95469/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(3333/31250)⟩, ⟨areaIndex (0,7,8),true,(120709/1000000)⟩, ⟨areaIndex (2,5,8),true,(149961/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[44, 49, 75, 15, 84, 30, 72],⟨areaIndex (1,2,7),true,(19277/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[42, 2, 15, 72, 73, 65, 61],⟨areaIndex (2,7,9),true,(19437/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[41, 24, 23, 5, 86, 85, 84],⟨areaIndex (0,1,8),true,(123969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[3, 57, 15, 6, 71, 60],⟨areaIndex (3,4,8),true,(102069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 57, 63, 17, 88, 87, 1],⟨areaIndex (0,1,7),true,(25011/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[9, 58, 64, 18, 72, 17],⟨areaIndex (2,5,7),true,(15713/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[43, 55, 4, 22, 43],⟨areaIndex (2,4,7),false,(360767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[44, 56, 5, 23, 44],⟨areaIndex (4,7,9),false,(127629/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[10, 55, 6, 67, 87, 34, 84],⟨areaIndex (0,4,7),true,(23217/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[11, 56, 7, 68, 39, 33, 78],⟨areaIndex (1,4,7),true,(108777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[12, 57, 8, 69, 31, 70],⟨areaIndex (2,4,7),true,(72549/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(72549/500000)⟩, ⟨areaIndex (1,4,7),true,(108777/500000)⟩, ⟨areaIndex (0,4,7),true,(23217/100000)⟩,
   ⟨areaIndex (4,7,9),false,(127629/250000)⟩, ⟨areaIndex (2,4,7),false,(360767/1000000)⟩, ⟨areaIndex (2,5,7),true,(15713/125000)⟩,
   ⟨areaIndex (0,1,7),true,(25011/200000)⟩, ⟨areaIndex (3,4,8),true,(102069/1000000)⟩, ⟨areaIndex (0,1,8),true,(123969/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(19437/125000)⟩, ⟨areaIndex (1,2,7),true,(19277/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[16, 61, 64, 7, 94, 93, 6],⟨areaIndex (0,1,8),true,(1077/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[17, 62, 65, 8, 79, 75, 6],⟨areaIndex (2,5,8),true,(196497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[5, 60, 61, 63, 2, 73],⟨areaIndex (2,4,8),true,(152857/1000000)⟩⟩, .regular ⟨.polynomial 37,[25, 64],⟨areaIndex (0,4,9),true,(720559/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[25, 24],⟨areaIndex (1,3,5),true,(28359/40000)⟩⟩, .regular ⟨.polynomial 39,[26, 66],⟨areaIndex (1,4,9),true,(353253/500000)⟩⟩,
   .regular ⟨.polynomial 40,[76, 26],⟨areaIndex (2,3,5),true,(695319/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 96, 89],⟨areaIndex (0,1,3),true,(62211/200000)⟩⟩,
   .regular ⟨.polynomial 42,[60, 90, 9],⟨areaIndex (3,4,7),false,(583787/1000000)⟩⟩, .regular ⟨.polynomial 3,[57, 9, 18],⟨areaIndex (4,7,9),false,(494669/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 7, 69],⟨areaIndex (2,8,9),false,(274703/500000)⟩⟩, .regular ⟨.polynomial 43,[18, 75, 72],⟨areaIndex (3,4,7),true,(288069/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(288069/1000000)⟩, ⟨areaIndex (2,8,9),false,(274703/500000)⟩, ⟨areaIndex (4,7,9),false,(494669/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(583787/1000000)⟩, ⟨areaIndex (0,1,3),true,(62211/200000)⟩, ⟨areaIndex (2,3,5),true,(695319/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(353253/500000)⟩, ⟨areaIndex (1,3,5),true,(28359/40000)⟩, ⟨areaIndex (0,4,9),true,(720559/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(152857/1000000)⟩, ⟨areaIndex (2,5,8),true,(196497/1000000)⟩, ⟨areaIndex (0,1,8),true,(1077/8000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[107, 6, 105, 95, 29],⟨areaIndex (0,1,9),true,(21963/200000)⟩⟩, .regular ⟨.polynomial 5,[108, 7, 106, 96, 32],⟨areaIndex (1,2,4),true,(151191/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 89, 97, 93, 62],⟨areaIndex (1,2,3),true,(49419/500000)⟩⟩, .regular ⟨.polynomial 7,[12, 24, 86, 85, 4],⟨areaIndex (2,4,7),true,(80369/500000)⟩⟩,
   .regular ⟨.polynomial 45,[109, 87, 12, 2, 67],⟨areaIndex (0,2,4),true,(203803/1000000)⟩⟩, .regular ⟨.polynomial 10,[19, 76, 13, 78, 7],⟨areaIndex (0,4,8),true,(179117/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 77, 12, 79, 8],⟨areaIndex (1,4,8),true,(173727/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 78, 90, 80, 9],⟨areaIndex (2,4,8),true,(80347/500000)⟩⟩,
   .regular ⟨.polynomial 16,[109, 80, 106, 8, 67],⟨areaIndex (3,7,9),true,(4151/40000)⟩⟩, .regular ⟨.polynomial 46,[45, 82, 91, 9, 25],⟨areaIndex (3,7,8),true,(52011/500000)⟩⟩,
   .regular ⟨.polynomial 47,[92, 82, 31, 83, 26],⟨areaIndex (7,8,9),true,(56003/500000)⟩⟩, .regular ⟨.polynomial 17,[10, 94, 19, 106, 74],⟨areaIndex (0,2,9),true,(10009/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(10009/62500)⟩, ⟨areaIndex (7,8,9),true,(56003/500000)⟩, ⟨areaIndex (3,7,8),true,(52011/500000)⟩,
   ⟨areaIndex (3,7,9),true,(4151/40000)⟩, ⟨areaIndex (2,4,8),true,(80347/500000)⟩, ⟨areaIndex (1,4,8),true,(173727/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(179117/1000000)⟩, ⟨areaIndex (0,2,4),true,(203803/1000000)⟩, ⟨areaIndex (2,4,7),true,(80369/500000)⟩,
   ⟨areaIndex (1,2,3),true,(49419/500000)⟩, ⟨areaIndex (1,2,4),true,(151191/1000000)⟩, ⟨areaIndex (0,1,9),true,(21963/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[107, 90, 18, 99, 72],⟨areaIndex (1,3,9),true,(11687/125000)⟩⟩, .regular ⟨.polynomial 19,[11, 43, 96, 24, 108, 7, 76],⟨areaIndex (0,2,8),true,(174943/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[94, 36, 107, 50, 21, 10, 78],⟨areaIndex (2,5,7),true,(30217/200000)⟩⟩, .regular ⟨.polynomial 21,[87, 1, 113, 7, 23, 97, 16],⟨areaIndex (0,4,7),true,(59503/250000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 7, 99, 110, 111, 16, 79],⟨areaIndex (2,3,7),true,(59833/500000)⟩⟩, .regular ⟨.polynomial 25,[12, 6, 25, 99, 5, 90, 77],⟨areaIndex (0,7,8),true,(26339/200000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 7, 24, 100, 113, 91, 78],⟨areaIndex (1,7,8),true,(11479/100000)⟩⟩, .regular ⟨.polynomial 50,[99, 0, 112, 9, 26, 92, 83],⟨areaIndex (5,7,8),true,(1959/20000)⟩⟩,
   .regular ⟨.polynomial 28,[89, 28, 83],⟨areaIndex (0,1,9),false,(94603/200000)⟩⟩, .regular ⟨.polynomial 32,[83, 13, 40],⟨areaIndex (2,3,8),false,(606809/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 104, 12],⟨areaIndex (2,3,8),true,(19793/62500)⟩⟩, .regular ⟨.polynomial 51,[19, 83, 44],⟨areaIndex (4,7,9),false,(479029/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(479029/1000000)⟩, ⟨areaIndex (2,3,8),true,(19793/62500)⟩, ⟨areaIndex (2,3,8),false,(606809/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(94603/200000)⟩, ⟨areaIndex (5,7,8),true,(1959/20000)⟩, ⟨areaIndex (1,7,8),true,(11479/100000)⟩,
   ⟨areaIndex (0,7,8),true,(26339/200000)⟩, ⟨areaIndex (2,3,7),true,(59833/500000)⟩, ⟨areaIndex (0,4,7),true,(59503/250000)⟩,
   ⟨areaIndex (2,5,7),true,(30217/200000)⟩, ⟨areaIndex (0,2,8),true,(174943/1000000)⟩, ⟨areaIndex (1,3,9),true,(11687/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[16, 84, 95],⟨areaIndex (2,8,9),false,(541569/1000000)⟩⟩, .regular ⟨.polynomial 52,[107, 46, 14],⟨areaIndex (2,8,9),true,(180251/500000)⟩⟩,
   .regular ⟨.polynomial 53,[99, 97, 15],⟨areaIndex (4,7,9),true,(149003/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[94, 0, 125, 11, 94],⟨areaIndex (0,4,7),false,(489183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[95, 1, 126, 12, 133, 91],⟨areaIndex (1,4,7),false,(115319/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[52, 106, 39, 6, 136, 33, 133],⟨areaIndex (0,1,8),true,(1753/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[53, 107, 40, 7, 121, 110],⟨areaIndex (3,4,8),true,(103631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[9, 21, 113, 14, 138, 35, 1],⟨areaIndex (0,1,7),true,(27147/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,2, true⟩,[92, 5, 53, 28, 61, 97],⟨areaIndex (1,2,7),false,(389571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[93, 6, 54, 29, 93],⟨areaIndex (2,4,7),false,(341761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[94, 105, 8, 26, 22, 101],⟨areaIndex (0,8,9),false,(23227/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[95, 106, 9, 27, 32, 99, 22],⟨areaIndex (1,3,8),false,(57859/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(57859/100000)⟩, ⟨areaIndex (0,8,9),false,(23227/40000)⟩, ⟨areaIndex (2,4,7),false,(341761/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(389571/1000000)⟩, ⟨areaIndex (0,1,7),true,(27147/200000)⟩, ⟨areaIndex (3,4,8),true,(103631/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(1753/12500)⟩, ⟨areaIndex (1,4,7),false,(115319/250000)⟩, ⟨areaIndex (0,4,7),false,(489183/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(149003/500000)⟩, ⟨areaIndex (2,8,9),true,(180251/500000)⟩, ⟨areaIndex (2,8,9),false,(541569/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[96, 107, 10, 28, 98, 123],⟨areaIndex (2,3,8),false,(573381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[12, 26, 58, 119, 32, 31, 45],⟨areaIndex (0,4,7),true,(693/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[13, 27, 59, 120, 36, 31, 44],⟨areaIndex (1,4,7),true,(126511/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[14, 28, 60, 121, 31, 122],⟨areaIndex (2,4,7),true,(82657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[43, 113, 30, 9, 45, 126, 25],⟨areaIndex (2,5,8),true,(103829/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[17, 30, 112, 114, 1, 124],⟨areaIndex (2,4,8),true,(166829/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 115],⟨areaIndex (0,4,9),true,(146309/200000)⟩⟩, .regular ⟨.polynomial 38,[24, 23],⟨areaIndex (1,3,5),true,(71959/100000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 117],⟨areaIndex (1,4,9),true,(8933/12500)⟩⟩, .regular ⟨.polynomial 40,[127, 25],⟨areaIndex (2,3,5),true,(3489/5000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 147, 140],⟨areaIndex (0,1,3),true,(64347/200000)⟩⟩, .regular ⟨.polynomial 42,[111, 141, 8],⟨areaIndex (3,4,7),false,(548319/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(548319/1000000)⟩, ⟨areaIndex (0,1,3),true,(64347/200000)⟩, ⟨areaIndex (2,3,5),true,(3489/5000)⟩,
   ⟨areaIndex (1,4,9),true,(8933/12500)⟩, ⟨areaIndex (1,3,5),true,(71959/100000)⟩, ⟨areaIndex (0,4,9),true,(146309/200000)⟩,
   ⟨areaIndex (2,4,8),true,(166829/1000000)⟩, ⟨areaIndex (2,5,8),true,(103829/500000)⟩, ⟨areaIndex (2,4,7),true,(82657/500000)⟩,
   ⟨areaIndex (1,4,7),true,(126511/500000)⟩, ⟨areaIndex (0,4,7),true,(693/2500)⟩, ⟨areaIndex (2,3,8),false,(573381/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 3,[108, 8, 69],⟨areaIndex (4,7,9),false,(474453/1000000)⟩⟩, .regular ⟨.polynomial 4,[109, 7, 120],⟨areaIndex (2,8,9),false,(267717/500000)⟩⟩,
   .regular ⟨.polynomial 43,[19, 40, 123],⟨areaIndex (3,4,7),true,(300653/1000000)⟩⟩, .regular ⟨.polynomial 5,[158, 6, 156, 146, 80],⟨areaIndex (0,1,9),true,(22183/200000)⟩⟩,
   .regular ⟨.polynomial 5,[159, 7, 157, 147, 31],⟨areaIndex (1,2,4),true,(161279/1000000)⟩⟩, .regular ⟨.polynomial 44,[0, 140, 148, 144, 113],⟨areaIndex (1,2,3),true,(50009/500000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 75, 137, 136, 4],⟨areaIndex (2,4,7),true,(16899/100000)⟩⟩, .regular ⟨.polynomial 45,[160, 138, 12, 2, 118],⟨areaIndex (0,2,4),true,(213911/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 127, 13, 129, 7],⟨areaIndex (0,4,8),true,(197729/1000000)⟩⟩, .regular ⟨.polynomial 12,[18, 128, 12, 130, 8],⟨areaIndex (1,4,8),true,(47419/250000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 129, 141, 131, 9],⟨areaIndex (2,4,8),true,(169159/1000000)⟩⟩, .regular ⟨.polynomial 16,[160, 32, 157, 8, 31],⟨areaIndex (3,7,9),true,(28453/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(28453/250000)⟩, ⟨areaIndex (2,4,8),true,(169159/1000000)⟩, ⟨areaIndex (1,4,8),true,(47419/250000)⟩,
   ⟨areaIndex (0,4,8),true,(197729/1000000)⟩, ⟨areaIndex (0,2,4),true,(213911/1000000)⟩, ⟨areaIndex (2,4,7),true,(16899/100000)⟩,
   ⟨areaIndex (1,2,3),true,(50009/500000)⟩, ⟨areaIndex (1,2,4),true,(161279/1000000)⟩, ⟨areaIndex (0,1,9),true,(22183/200000)⟩,
   ⟨areaIndex (3,4,7),true,(300653/1000000)⟩, ⟨areaIndex (2,8,9),false,(267717/500000)⟩, ⟨areaIndex (4,7,9),false,(474453/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[43, 133, 142, 9, 26],⟨areaIndex (3,7,8),true,(114377/1000000)⟩⟩, .regular ⟨.polynomial 47,[143, 34, 82, 134, 27],⟨areaIndex (7,8,9),true,(61703/500000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 145, 19, 157, 125],⟨areaIndex (0,2,9),true,(8107/50000)⟩⟩, .regular ⟨.polynomial 48,[158, 141, 18, 150, 123],⟨areaIndex (1,3,9),true,(94447/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[137, 1, 146, 21, 5, 162, 29],⟨areaIndex (2,4,7),true,(170223/1000000)⟩⟩, .regular ⟨.polynomial 54,[45, 11, 147, 21, 24, 159, 29],⟨areaIndex (2,5,7),true,(165973/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 6, 149, 160, 161, 15, 129],⟨areaIndex (2,3,7),true,(24791/200000)⟩⟩, .regular ⟨.polynomial 25,[11, 5, 24, 149, 4, 140, 127],⟨areaIndex (0,7,8),true,(137703/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 6, 23, 150, 163, 141, 128],⟨areaIndex (1,7,8),true,(59737/500000)⟩⟩, .regular ⟨.polynomial 50,[149, 0, 162, 8, 25, 142, 133],⟨areaIndex (5,7,8),true,(25191/250000)⟩⟩,
   .regular ⟨.polynomial 28,[139, 27, 133],⟨areaIndex (0,1,9),false,(462029/1000000)⟩⟩, .regular ⟨.polynomial 55,[38, 42, 6],⟨areaIndex (1,2,4),false,(42539/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(42539/62500)⟩, ⟨areaIndex (0,1,9),false,(462029/1000000)⟩, ⟨areaIndex (5,7,8),true,(25191/250000)⟩,
   ⟨areaIndex (1,7,8),true,(59737/500000)⟩, ⟨areaIndex (0,7,8),true,(137703/1000000)⟩, ⟨areaIndex (2,3,7),true,(24791/200000)⟩,
   ⟨areaIndex (2,5,7),true,(165973/1000000)⟩, ⟨areaIndex (2,4,7),true,(170223/1000000)⟩, ⟨areaIndex (1,3,9),true,(94447/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(8107/50000)⟩, ⟨areaIndex (7,8,9),true,(61703/500000)⟩, ⟨areaIndex (3,7,8),true,(114377/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[5, 154, 11],⟨areaIndex (2,3,8),true,(82833/250000)⟩⟩, .regular ⟨.polynomial 51,[8, 133, 94],⟨areaIndex (4,7,9),false,(58693/125000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 134, 145],⟨areaIndex (2,8,9),false,(33319/62500)⟩⟩, .regular ⟨.polynomial 52,[157, 96, 13],⟨areaIndex (2,8,9),true,(185951/500000)⟩⟩,
   .regular ⟨.polynomial 53,[149, 147, 14],⟨areaIndex (4,7,9),true,(154703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[144, 0, 175, 39, 144],⟨areaIndex (0,4,7),false,(477783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[145, 1, 176, 40, 183, 141],⟨areaIndex (1,4,7),false,(112081/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[102, 156, 38, 6, 186, 32, 183],⟨areaIndex (0,1,8),true,(18171/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[103, 157, 39, 7, 171, 160],⟨areaIndex (3,4,8),true,(105133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[44, 20, 163, 14, 188, 34, 1],⟨areaIndex (0,1,7),true,(7071/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,2, true⟩,[142, 5, 103, 17, 10, 147],⟨areaIndex (1,2,7),false,(374473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[143, 6, 104, 18, 143],⟨areaIndex (2,4,7),false,(330361/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(330361/1000000)⟩, ⟨areaIndex (1,2,7),false,(374473/1000000)⟩, ⟨areaIndex (0,1,7),true,(7071/50000)⟩,
   ⟨areaIndex (3,4,8),true,(105133/1000000)⟩, ⟨areaIndex (0,1,8),true,(18171/125000)⟩, ⟨areaIndex (1,4,7),false,(112081/250000)⟩,
   ⟨areaIndex (0,4,7),false,(477783/1000000)⟩, ⟨areaIndex (4,7,9),true,(154703/500000)⟩, ⟨areaIndex (2,8,9),true,(185951/500000)⟩,
   ⟨areaIndex (2,8,9),false,(33319/62500)⟩, ⟨areaIndex (4,7,9),false,(58693/125000)⟩, ⟨areaIndex (2,3,8),true,(82833/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[144, 155, 8, 25, 21, 151],⟨areaIndex (0,8,9),false,(571073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[145, 156, 9, 26, 31, 149, 21],⟨areaIndex (1,3,8),false,(113547/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[146, 157, 10, 27, 148, 173],⟨areaIndex (2,3,8),false,(112627/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[12, 25, 108, 169, 31, 30, 44],⟨areaIndex (0,4,7),true,(294599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[13, 26, 109, 170, 35, 30, 43],⟨areaIndex (1,4,7),true,(53219/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[14, 27, 110, 171, 30, 172],⟨areaIndex (2,4,7),true,(21301/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[42, 163, 29, 9, 44, 176, 24],⟨areaIndex (2,5,8),true,(27207/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[17, 29, 162, 164, 1, 174],⟨areaIndex (2,4,8),true,(21401/125000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 165],⟨areaIndex (0,4,9),true,(737553/1000000)⟩⟩, .regular ⟨.polynomial 38,[24, 23],⟨areaIndex (1,3,5),true,(45443/62500)⟩⟩,
   .regular ⟨.polynomial 39,[25, 167],⟨areaIndex (1,4,9),true,(179831/250000)⟩⟩, .regular ⟨.polynomial 40,[177, 25],⟨areaIndex (2,3,5),true,(350307/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(350307/500000)⟩, ⟨areaIndex (1,4,9),true,(179831/250000)⟩, ⟨areaIndex (1,3,5),true,(45443/62500)⟩,
   ⟨areaIndex (0,4,9),true,(737553/1000000)⟩, ⟨areaIndex (2,4,8),true,(21401/125000)⟩, ⟨areaIndex (2,5,8),true,(27207/125000)⟩,
   ⟨areaIndex (2,4,7),true,(21301/125000)⟩, ⟨areaIndex (1,4,7),true,(53219/200000)⟩, ⟨areaIndex (0,4,7),true,(294599/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(112627/200000)⟩, ⟨areaIndex (1,3,8),false,(113547/200000)⟩, ⟨areaIndex (0,8,9),false,(571073/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[14, 197, 190],⟨areaIndex (0,1,3),true,(16371/50000)⟩⟩, .regular ⟨.polynomial 42,[161, 191, 8],⟨areaIndex (3,4,7),false,(267623/500000)⟩⟩,
   .regular ⟨.polynomial 3,[158, 8, 119],⟨areaIndex (4,7,9),false,(469359/1000000)⟩⟩, .regular ⟨.polynomial 4,[159, 7, 170],⟨areaIndex (2,8,9),false,(106211/200000)⟩⟩,
   .regular ⟨.polynomial 43,[19, 39, 173],⟨areaIndex (3,4,7),true,(31251/100000)⟩⟩, .regular ⟨.polynomial 5,[208, 6, 206, 196, 29],⟨areaIndex (0,1,9),true,(4509/40000)⟩⟩,
   .regular ⟨.polynomial 5,[209, 7, 207, 197, 31],⟨areaIndex (1,2,4),true,(166057/1000000)⟩⟩, .regular ⟨.polynomial 44,[0, 190, 198, 194, 163],⟨areaIndex (1,2,3),true,(100577/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 125, 187, 186, 4],⟨areaIndex (2,4,7),true,(85833/500000)⟩⟩, .regular ⟨.polynomial 45,[210, 188, 12, 2, 168],⟨areaIndex (0,2,4),true,(43787/200000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 177, 13, 179, 7],⟨areaIndex (0,4,8),true,(204513/1000000)⟩⟩, .regular ⟨.polynomial 12,[18, 178, 12, 180, 8],⟨areaIndex (1,4,8),true,(195253/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(195253/1000000)⟩, ⟨areaIndex (0,4,8),true,(204513/1000000)⟩, ⟨areaIndex (0,2,4),true,(43787/200000)⟩,
   ⟨areaIndex (2,4,7),true,(85833/500000)⟩, ⟨areaIndex (1,2,3),true,(100577/1000000)⟩, ⟨areaIndex (1,2,4),true,(166057/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(4509/40000)⟩, ⟨areaIndex (3,4,7),true,(31251/100000)⟩, ⟨areaIndex (2,8,9),false,(106211/200000)⟩,
   ⟨areaIndex (4,7,9),false,(469359/1000000)⟩, ⟨areaIndex (3,4,7),false,(267623/500000)⟩, ⟨areaIndex (0,1,3),true,(16371/50000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[3, 179, 191, 181, 9],⟨areaIndex (2,4,8),true,(6861/40000)⟩⟩, .regular ⟨.polynomial 56,[27, 32, 207, 20, 31],⟨areaIndex (1,7,9),true,(8961/62500)⟩⟩,
   .regular ⟨.polynomial 16,[211, 33, 208, 9, 32],⟨areaIndex (3,7,9),true,(24211/200000)⟩⟩, .regular ⟨.polynomial 46,[44, 184, 193, 10, 27],⟨areaIndex (3,7,8),true,(122869/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[194, 35, 133, 185, 28],⟨areaIndex (7,8,9),true,(65437/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 196, 20, 208, 176],⟨areaIndex (0,2,9),true,(164169/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[209, 192, 19, 201, 174],⟨areaIndex (1,3,9),true,(18999/200000)⟩⟩, .regular ⟨.polynomial 20,[188, 1, 197, 22, 6, 213, 30],⟨areaIndex (2,4,7),true,(174779/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[46, 12, 198, 22, 25, 210, 30],⟨areaIndex (2,5,7),true,(2697/15625)⟩⟩, .regular ⟨.polynomial 23,[14, 6, 200, 211, 212, 16, 180],⟨areaIndex (2,3,7),true,(127141/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[225, 41, 213, 30, 16, 2, 39],⟨areaIndex (0,2,9),true,(4231/25000)⟩⟩, .regular ⟨.polynomial 25,[13, 6, 26, 201, 0, 192, 179],⟨areaIndex (0,7,8),true,(17759/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(17759/125000)⟩, ⟨areaIndex (0,2,9),true,(4231/25000)⟩, ⟨areaIndex (2,3,7),true,(127141/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(2697/15625)⟩, ⟨areaIndex (2,4,7),true,(174779/1000000)⟩, ⟨areaIndex (1,3,9),true,(18999/200000)⟩,
   ⟨areaIndex (0,2,9),true,(164169/1000000)⟩, ⟨areaIndex (7,8,9),true,(65437/500000)⟩, ⟨areaIndex (3,7,8),true,(122869/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(24211/200000)⟩, ⟨areaIndex (1,7,9),true,(8961/62500)⟩, ⟨areaIndex (2,4,8),true,(6861/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[17, 7, 25, 202, 215, 193, 180],⟨areaIndex (1,7,8),true,(61161/500000)⟩⟩, .regular ⟨.polynomial 50,[201, 0, 214, 9, 27, 194, 185],⟨areaIndex (5,7,8),true,(102843/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[191, 29, 185],⟨areaIndex (0,1,9),false,(456021/1000000)⟩⟩, .regular ⟨.polynomial 55,[40, 44, 7],⟨areaIndex (1,2,4),false,(324009/500000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 206, 12],⟨areaIndex (2,3,8),true,(34301/100000)⟩⟩, .regular ⟨.polynomial 51,[9, 185, 146],⟨areaIndex (4,7,9),false,(116247/250000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 186, 197],⟨areaIndex (2,8,9),false,(265369/500000)⟩⟩, .regular ⟨.polynomial 52,[209, 148, 14],⟨areaIndex (2,8,9),true,(37937/100000)⟩⟩,
   .regular ⟨.polynomial 53,[201, 199, 15],⟨areaIndex (4,7,9),true,(158437/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[196, 0, 227, 41, 196],⟨areaIndex (0,4,7),false,(94063/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[193, 1, 20, 41, 193],⟨areaIndex (1,4,7),false,(434091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[154, 208, 40, 6, 238, 34, 235],⟨areaIndex (0,1,8),true,(74627/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(74627/500000)⟩, ⟨areaIndex (1,4,7),false,(434091/1000000)⟩, ⟨areaIndex (0,4,7),false,(94063/200000)⟩,
   ⟨areaIndex (4,7,9),true,(158437/500000)⟩, ⟨areaIndex (2,8,9),true,(37937/100000)⟩, ⟨areaIndex (2,8,9),false,(265369/500000)⟩,
   ⟨areaIndex (4,7,9),false,(116247/250000)⟩, ⟨areaIndex (2,3,8),true,(34301/100000)⟩, ⟨areaIndex (1,2,4),false,(324009/500000)⟩,
   ⟨areaIndex (0,1,9),false,(456021/1000000)⟩, ⟨areaIndex (5,7,8),true,(102843/1000000)⟩, ⟨areaIndex (1,7,8),true,(61161/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[155, 209, 41, 7, 223, 212],⟨areaIndex (3,4,8),true,(10633/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[46, 21, 215, 15, 240, 36, 1],⟨areaIndex (0,1,7),true,(72207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[194, 5, 155, 18, 194],⟨areaIndex (2,4,7),false,(322893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[195, 6, 156, 19, 195],⟨areaIndex (2,7,9),false,(30361/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[196, 207, 8, 27, 17, 203],⟨areaIndex (0,8,9),false,(70953/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[197, 208, 9, 28, 33, 201, 22],⟨areaIndex (1,3,8),false,(56461/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[198, 209, 10, 29, 200, 225],⟨areaIndex (2,3,8),false,(560271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[12, 26, 160, 221, 33, 32, 46],⟨areaIndex (0,4,7),true,(9421/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[13, 27, 161, 222, 37, 32, 45],⟨areaIndex (1,4,7),true,(135779/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[43, 214, 29, 8, 44, 246, 7],⟨areaIndex (0,1,8),true,(151889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[44, 215, 30, 9, 46, 228, 25],⟨areaIndex (2,5,8),true,(222333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[17, 30, 214, 216, 27, 226],⟨areaIndex (2,4,8),true,(543/3125)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(543/3125)⟩, ⟨areaIndex (2,5,8),true,(222333/1000000)⟩, ⟨areaIndex (0,1,8),true,(151889/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(135779/500000)⟩, ⟨areaIndex (0,4,7),true,(9421/31250)⟩, ⟨areaIndex (2,3,8),false,(560271/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(56461/100000)⟩, ⟨areaIndex (0,8,9),false,(70953/125000)⟩, ⟨areaIndex (2,7,9),false,(30361/100000)⟩,
   ⟨areaIndex (2,4,7),false,(322893/1000000)⟩, ⟨areaIndex (0,1,7),true,(72207/500000)⟩, ⟨areaIndex (3,4,8),true,(10633/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 37,[24, 217],⟨areaIndex (0,4,9),true,(370961/500000)⟩⟩, .regular ⟨.polynomial 38,[24, 23],⟨areaIndex (1,3,5),true,(146403/200000)⟩⟩,
   .regular ⟨.polynomial 40,[228, 24],⟨areaIndex (2,3,5),true,(702693/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 248, 241],⟨areaIndex (0,1,3),true,(165207/500000)⟩⟩,
   .regular ⟨.polynomial 42,[212, 242, 7],⟨areaIndex (3,4,7),false,(529783/1000000)⟩⟩, .regular ⟨.polynomial 58,[8, 39, 20],⟨areaIndex (1,4,9),true,(22869/31250)⟩⟩,
   .regular ⟨.polynomial 4,[210, 6, 221],⟨areaIndex (2,8,9),false,(528503/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 39, 224],⟨areaIndex (3,4,7),true,(322199/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[259, 2, 257, 247, 28],⟨areaIndex (0,1,9),true,(30047/250000)⟩⟩, .regular ⟨.polynomial 5,[260, 3, 258, 248, 30],⟨areaIndex (1,2,4),true,(170791/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 241, 249, 245, 214],⟨areaIndex (1,2,3),true,(10113/100000)⟩⟩, .regular ⟨.polynomial 45,[260, 238, 10, 1, 218],⟨areaIndex (0,2,4),true,(111837/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(111837/500000)⟩, ⟨areaIndex (1,2,3),true,(10113/100000)⟩, ⟨areaIndex (1,2,4),true,(170791/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(30047/250000)⟩, ⟨areaIndex (3,4,7),true,(322199/1000000)⟩, ⟨areaIndex (2,8,9),false,(528503/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(22869/31250)⟩, ⟨areaIndex (3,4,7),false,(529783/1000000)⟩, ⟨areaIndex (0,1,3),true,(165207/500000)⟩,
   ⟨areaIndex (2,3,5),true,(702693/1000000)⟩, ⟨areaIndex (1,3,5),true,(146403/200000)⟩, ⟨areaIndex (0,4,9),true,(370961/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 10,[16, 227, 11, 229, 30],⟨areaIndex (0,4,8),true,(52171/250000)⟩⟩, .regular ⟨.polynomial 12,[16, 228, 7, 230, 31],⟨areaIndex (1,4,8),true,(100339/500000)⟩⟩,
   .regular ⟨.polynomial 56,[24, 29, 256, 17, 28],⟨areaIndex (1,7,9),true,(37749/250000)⟩⟩, .regular ⟨.polynomial 16,[260, 30, 257, 7, 29],⟨areaIndex (3,7,9),true,(12637/100000)⟩⟩,
   .regular ⟨.polynomial 59,[29, 24, 1, 44, 31],⟨areaIndex (1,2,7),false,(83159/250000)⟩⟩, .regular ⟨.polynomial 46,[43, 234, 243, 9, 26],⟨areaIndex (3,7,8),true,(129419/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[244, 33, 183, 235, 27],⟨areaIndex (7,8,9),true,(34013/250000)⟩⟩, .regular ⟨.polynomial 17,[10, 246, 18, 258, 226],⟨areaIndex (0,2,9),true,(34083/200000)⟩⟩,
   .regular ⟨.polynomial 20,[237, 0, 246, 19, 20, 262, 27],⟨areaIndex (2,4,7),true,(177947/1000000)⟩⟩, .regular ⟨.polynomial 54,[43, 10, 247, 19, 22, 259, 27],⟨areaIndex (2,5,7),true,(2744/15625)⟩⟩,
   .regular ⟨.polynomial 23,[12, 6, 249, 260, 261, 14, 229],⟨areaIndex (2,3,7),true,(32451/250000)⟩⟩, .regular ⟨.polynomial 57,[274, 38, 262, 27, 14, 2, 36],⟨areaIndex (0,2,9),true,(181743/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(181743/1000000)⟩, ⟨areaIndex (2,3,7),true,(32451/250000)⟩, ⟨areaIndex (2,5,7),true,(2744/15625)⟩,
   ⟨areaIndex (2,4,7),true,(177947/1000000)⟩, ⟨areaIndex (0,2,9),true,(34083/200000)⟩, ⟨areaIndex (7,8,9),true,(34013/250000)⟩,
   ⟨areaIndex (3,7,8),true,(129419/1000000)⟩, ⟨areaIndex (1,2,7),false,(83159/250000)⟩, ⟨areaIndex (3,7,9),true,(12637/100000)⟩,
   ⟨areaIndex (1,7,9),true,(37749/250000)⟩, ⟨areaIndex (1,4,8),true,(100339/500000)⟩, ⟨areaIndex (0,4,8),true,(52171/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 25,[12, 5, 23, 250, 0, 241, 228],⟨areaIndex (0,7,8),true,(146281/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 6, 19, 251, 264, 242, 229],⟨areaIndex (1,7,8),true,(125673/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[250, 0, 263, 8, 24, 243, 234],⟨areaIndex (5,7,8),true,(52239/500000)⟩⟩, .regular ⟨.polynomial 28,[240, 26, 234],⟨areaIndex (0,1,9),false,(112913/250000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 41, 7],⟨areaIndex (1,2,4),false,(29439/50000)⟩⟩, .regular ⟨.polynomial 60,[32, 14, 44],⟨areaIndex (1,4,9),true,(184857/250000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 256, 12],⟨areaIndex (2,3,8),true,(352223/1000000)⟩⟩, .regular ⟨.polynomial 51,[10, 235, 196],⟨areaIndex (4,7,9),false,(23091/50000)⟩⟩,
   .regular ⟨.polynomial 52,[258, 197, 13],⟨areaIndex (2,8,9),true,(96137/250000)⟩⟩, .regular ⟨.polynomial 53,[250, 248, 14],⟨areaIndex (4,7,9),true,(80513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[245, 0, 276, 38, 245],⟨areaIndex (0,4,7),false,(465137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[242, 1, 20, 38, 242],⟨areaIndex (1,4,7),false,(421293/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(421293/1000000)⟩, ⟨areaIndex (0,4,7),false,(465137/1000000)⟩, ⟨areaIndex (4,7,9),true,(80513/250000)⟩,
   ⟨areaIndex (2,8,9),true,(96137/250000)⟩, ⟨areaIndex (4,7,9),false,(23091/50000)⟩, ⟨areaIndex (2,3,8),true,(352223/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(184857/250000)⟩, ⟨areaIndex (1,2,4),false,(29439/50000)⟩, ⟨areaIndex (0,1,9),false,(112913/250000)⟩,
   ⟨areaIndex (5,7,8),true,(52239/500000)⟩, ⟨areaIndex (1,7,8),true,(125673/1000000)⟩, ⟨areaIndex (0,7,8),true,(146281/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[243, 2, 21, 39, 26, 240],⟨areaIndex (2,4,7),false,(313119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[204, 258, 38, 6, 272, 261],⟨areaIndex (3,4,8),true,(4291/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[43, 20, 264, 15, 289, 34, 40],⟨areaIndex (0,1,7),true,(36513/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[243, 5, 204, 18, 243],⟨areaIndex (2,7,9),false,(9227/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[244, 255, 7, 40, 16, 251],⟨areaIndex (0,8,9),false,(70461/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[245, 256, 8, 41, 247, 272],⟨areaIndex (2,3,8),false,(278783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[35, 23, 207, 268, 30, 29, 41],⟨areaIndex (0,4,7),true,(38297/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[36, 24, 208, 269, 33, 29, 13],⟨areaIndex (1,4,7),true,(139823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[39, 261, 26, 6, 40, 293, 5],⟨areaIndex (0,1,8),true,(38323/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[40, 262, 27, 7, 42, 275, 23],⟨areaIndex (2,5,8),true,(224629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[14, 27, 261, 263, 25, 273],⟨areaIndex (2,4,8),true,(17559/100000)⟩⟩, .regular ⟨.polynomial 37,[22, 264],⟨areaIndex (0,4,9),true,(746131/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(746131/1000000)⟩, ⟨areaIndex (2,4,8),true,(17559/100000)⟩, ⟨areaIndex (2,5,8),true,(224629/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(38323/250000)⟩, ⟨areaIndex (1,4,7),true,(139823/500000)⟩, ⟨areaIndex (0,4,7),true,(38297/125000)⟩,
   ⟨areaIndex (2,3,8),false,(278783/500000)⟩, ⟨areaIndex (0,8,9),false,(70461/125000)⟩, ⟨areaIndex (2,7,9),false,(9227/31250)⟩,
   ⟨areaIndex (0,1,7),true,(36513/250000)⟩, ⟨areaIndex (3,4,8),true,(4291/40000)⟩, ⟨areaIndex (2,4,7),false,(313119/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[22, 21],⟨areaIndex (1,3,5),true,(737001/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 294, 287],⟨areaIndex (0,1,3),true,(83013/250000)⟩⟩,
   .regular ⟨.polynomial 42,[258, 288, 6],⟨areaIndex (3,4,7),false,(104339/200000)⟩⟩, .regular ⟨.polynomial 58,[7, 36, 17],⟨areaIndex (1,4,9),true,(376347/500000)⟩⟩,
   .regular ⟨.polynomial 4,[256, 5, 267],⟨areaIndex (2,8,9),false,(526673/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 35, 270],⟨areaIndex (3,4,7),true,(164847/500000)⟩⟩,
   .regular ⟨.polynomial 5,[305, 2, 303, 293, 25],⟨areaIndex (0,1,9),true,(6779/50000)⟩⟩, .regular ⟨.polynomial 5,[306, 3, 304, 294, 27],⟨areaIndex (1,2,4),true,(22093/125000)⟩⟩,
   .regular ⟨.polynomial 45,[305, 283, 8, 0, 263],⟨areaIndex (0,2,4),true,(57361/250000)⟩⟩, .regular ⟨.polynomial 10,[14, 272, 9, 274, 25],⟨areaIndex (0,4,8),true,(4239/20000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 273, 6, 275, 26],⟨areaIndex (1,4,8),true,(207889/1000000)⟩⟩, .regular ⟨.polynomial 56,[20, 25, 301, 15, 24],⟨areaIndex (1,7,9),true,(39259/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(39259/250000)⟩, ⟨areaIndex (1,4,8),true,(207889/1000000)⟩, ⟨areaIndex (0,4,8),true,(4239/20000)⟩,
   ⟨areaIndex (0,2,4),true,(57361/250000)⟩, ⟨areaIndex (1,2,4),true,(22093/125000)⟩, ⟨areaIndex (0,1,9),true,(6779/50000)⟩,
   ⟨areaIndex (3,4,7),true,(164847/500000)⟩, ⟨areaIndex (2,8,9),false,(526673/1000000)⟩, ⟨areaIndex (1,4,9),true,(376347/500000)⟩,
   ⟨areaIndex (3,4,7),false,(104339/200000)⟩, ⟨areaIndex (0,1,3),true,(83013/250000)⟩, ⟨areaIndex (1,3,5),true,(737001/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 16,[305, 26, 302, 6, 25],⟨areaIndex (3,7,9),true,(13031/100000)⟩⟩, .regular ⟨.polynomial 59,[25, 21, 1, 40, 27],⟨areaIndex (1,2,7),false,(149741/500000)⟩⟩,
   .regular ⟨.polynomial 46,[39, 279, 288, 8, 25],⟨areaIndex (3,7,8),true,(34119/250000)⟩⟩, .regular ⟨.polynomial 47,[289, 29, 228, 280, 26],⟨areaIndex (7,8,9),true,(141837/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 291, 16, 303, 271],⟨areaIndex (0,2,9),true,(45699/250000)⟩⟩, .regular ⟨.polynomial 20,[282, 0, 291, 17, 18, 307, 24],⟨areaIndex (2,4,7),true,(45557/250000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 5, 293, 304, 305, 12, 273],⟨areaIndex (2,3,7),true,(132203/1000000)⟩⟩, .regular ⟨.polynomial 57,[318, 33, 306, 24, 12, 1, 31],⟨areaIndex (0,2,9),true,(197369/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 4, 20, 294, 0, 285, 272],⟨areaIndex (0,7,8),true,(151257/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 5, 17, 295, 308, 286, 273],⟨areaIndex (1,7,8),true,(6521/50000)⟩⟩,
   .regular ⟨.polynomial 50,[294, 0, 307, 7, 21, 287, 278],⟨areaIndex (5,7,8),true,(26581/250000)⟩⟩, .regular ⟨.polynomial 28,[284, 23, 278],⟨areaIndex (0,1,9),false,(447443/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,9),false,(447443/1000000)⟩, ⟨areaIndex (5,7,8),true,(26581/250000)⟩, ⟨areaIndex (1,7,8),true,(6521/50000)⟩,
   ⟨areaIndex (0,7,8),true,(151257/1000000)⟩, ⟨areaIndex (0,2,9),true,(197369/1000000)⟩, ⟨areaIndex (2,3,7),true,(132203/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(45557/250000)⟩, ⟨areaIndex (0,2,9),true,(45699/250000)⟩, ⟨areaIndex (7,8,9),true,(141837/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(34119/250000)⟩, ⟨areaIndex (1,2,7),false,(149741/500000)⟩, ⟨areaIndex (3,7,9),true,(13031/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 55,[10, 36, 6],⟨areaIndex (1,2,4),false,(538547/1000000)⟩⟩, .regular ⟨.polynomial 60,[29, 13, 39],⟨areaIndex (1,4,9),true,(379367/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 300, 11],⟨areaIndex (2,3,8),true,(361679/1000000)⟩⟩, .regular ⟨.polynomial 52,[301, 240, 11],⟨areaIndex (2,8,9),true,(390333/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[293, 291, 12],⟨areaIndex (4,7,9),true,(327837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[288, 0, 319, 34, 288],⟨areaIndex (0,4,7),false,(57419/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[285, 1, 18, 34, 291, 6],⟨areaIndex (0,1,7),false,(257401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[286, 2, 19, 35, 286],⟨areaIndex (1,4,7),false,(102367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[287, 3, 20, 36, 24, 284],⟨areaIndex (2,4,7),false,(299317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[288, 4, 21, 37, 320, 308],⟨areaIndex (2,7,9),true,(155949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[249, 303, 36, 7, 249],⟨areaIndex (2,5,8),false,(452321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[250, 304, 37, 8, 318, 307],⟨areaIndex (3,4,8),true,(27061/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(27061/250000)⟩, ⟨areaIndex (2,5,8),false,(452321/1000000)⟩, ⟨areaIndex (2,7,9),true,(155949/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(299317/1000000)⟩, ⟨areaIndex (1,4,7),false,(102367/250000)⟩, ⟨areaIndex (0,1,7),false,(257401/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(57419/125000)⟩, ⟨areaIndex (4,7,9),true,(327837/1000000)⟩, ⟨areaIndex (2,8,9),true,(390333/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(361679/1000000)⟩, ⟨areaIndex (1,4,9),true,(379367/500000)⟩, ⟨areaIndex (1,2,4),false,(538547/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[42, 21, 310, 17, 335, 34, 39],⟨areaIndex (0,1,7),true,(4599/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[289, 8, 3, 19, 289],⟨areaIndex (2,7,9),false,(142599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[290, 301, 10, 39, 325, 293],⟨areaIndex (1,8,9),false,(581413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[291, 302, 11, 40, 293, 318],⟨areaIndex (2,3,8),false,(555351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[35, 24, 6, 314, 31, 30, 40],⟨areaIndex (0,4,7),true,(310987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[36, 25, 7, 315, 33, 30, 15],⟨areaIndex (1,4,7),true,(288733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[39, 307, 27, 6, 40, 339, 5],⟨areaIndex (0,1,8),true,(154629/1000000)⟩⟩, .regular ⟨.polynomial 37,[22, 308],⟨areaIndex (0,4,9),true,(751107/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 21],⟨areaIndex (1,3,5),true,(371797/500000)⟩⟩, .regular ⟨.polynomial 41,[8, 338, 331],⟨areaIndex (0,1,3),true,(20823/62500)⟩⟩,
   .regular ⟨.polynomial 42,[302, 332, 4],⟨areaIndex (3,4,7),false,(16019/31250)⟩⟩, .regular ⟨.polynomial 58,[5, 35, 18],⟨areaIndex (1,4,9),true,(386803/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(386803/500000)⟩, ⟨areaIndex (3,4,7),false,(16019/31250)⟩, ⟨areaIndex (0,1,3),true,(20823/62500)⟩,
   ⟨areaIndex (1,3,5),true,(371797/500000)⟩, ⟨areaIndex (0,4,9),true,(751107/1000000)⟩, ⟨areaIndex (0,1,8),true,(154629/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(288733/1000000)⟩, ⟨areaIndex (0,4,7),true,(310987/1000000)⟩, ⟨areaIndex (2,3,8),false,(555351/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(581413/1000000)⟩, ⟨areaIndex (2,7,9),false,(142599/500000)⟩, ⟨areaIndex (0,1,7),true,(4599/31250)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 58,[303, 6, 19],⟨areaIndex (1,7,9),false,(277771/1000000)⟩⟩, .regular ⟨.polynomial 58,[304, 7, 37],⟨areaIndex (4,7,9),false,(112143/250000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 35, 315],⟨areaIndex (3,4,7),true,(8443/25000)⟩⟩, .regular ⟨.polynomial 5,[350, 3, 348, 338, 26],⟨areaIndex (0,1,9),true,(151837/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[351, 4, 349, 339, 28],⟨areaIndex (1,2,4),true,(182753/1000000)⟩⟩, .regular ⟨.polynomial 45,[350, 328, 9, 0, 308],⟨areaIndex (0,2,4),true,(117737/500000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 317, 10, 319, 4],⟨areaIndex (0,4,8),true,(110099/500000)⟩⟩, .regular ⟨.polynomial 12,[13, 318, 7, 320, 5],⟨areaIndex (1,4,8),true,(27531/125000)⟩⟩,
   .regular ⟨.polynomial 15,[38, 319, 331, 321, 6],⟨areaIndex (2,4,8),true,(181663/1000000)⟩⟩, .regular ⟨.polynomial 56,[20, 28, 347, 15, 27],⟨areaIndex (1,7,9),true,(163489/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[351, 29, 348, 7, 28],⟨areaIndex (3,7,9),true,(33687/250000)⟩⟩, .regular ⟨.polynomial 59,[27, 21, 1, 41, 30],⟨areaIndex (1,2,7),false,(265337/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(265337/1000000)⟩, ⟨areaIndex (3,7,9),true,(33687/250000)⟩, ⟨areaIndex (1,7,9),true,(163489/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(181663/1000000)⟩, ⟨areaIndex (1,4,8),true,(27531/125000)⟩, ⟨areaIndex (0,4,8),true,(110099/500000)⟩,
   ⟨areaIndex (0,2,4),true,(117737/500000)⟩, ⟨areaIndex (1,2,4),true,(182753/1000000)⟩, ⟨areaIndex (0,1,9),true,(151837/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(8443/25000)⟩, ⟨areaIndex (4,7,9),false,(112143/250000)⟩, ⟨areaIndex (1,7,9),false,(277771/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 46,[41, 325, 334, 9, 27],⟨areaIndex (3,7,8),true,(18251/125000)⟩⟩, .regular ⟨.polynomial 47,[335, 32, 27, 326, 28],⟨areaIndex (7,8,9),true,(30063/200000)⟩⟩,
   .regular ⟨.polynomial 61,[35, 328, 5, 331, 27],⟨areaIndex (3,4,8),true,(55857/500000)⟩⟩, .regular ⟨.polynomial 62,[328, 350, 337, 15, 6, 5, 24],⟨areaIndex (2,4,7),true,(1897/10000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 5, 339, 350, 351, 13, 319],⟨areaIndex (2,3,7),true,(6741/50000)⟩⟩, .regular ⟨.polynomial 57,[364, 36, 352, 24, 13, 1, 33],⟨areaIndex (0,2,9),true,(43087/200000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 4, 22, 340, 0, 331, 318],⟨areaIndex (0,7,8),true,(157537/1000000)⟩⟩, .regular ⟨.polynomial 26,[14, 5, 19, 341, 354, 332, 319],⟨areaIndex (1,7,8),true,(27177/200000)⟩⟩,
   .regular ⟨.polynomial 50,[340, 0, 353, 7, 23, 333, 324],⟨areaIndex (5,7,8),true,(3397/31250)⟩⟩, .regular ⟨.polynomial 63,[38, 359, 20],⟨areaIndex (0,1,9),false,(110543/250000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 360, 8],⟨areaIndex (0,8,9),true,(100213/250000)⟩⟩, .regular ⟨.polynomial 55,[11, 39, 7],⟨areaIndex (1,2,4),false,(97021/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(97021/200000)⟩, ⟨areaIndex (0,8,9),true,(100213/250000)⟩, ⟨areaIndex (0,1,9),false,(110543/250000)⟩,
   ⟨areaIndex (5,7,8),true,(3397/31250)⟩, ⟨areaIndex (1,7,8),true,(27177/200000)⟩, ⟨areaIndex (0,7,8),true,(157537/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(43087/200000)⟩, ⟨areaIndex (2,3,7),true,(6741/50000)⟩, ⟨areaIndex (2,4,7),true,(1897/10000)⟩,
   ⟨areaIndex (3,4,8),true,(55857/500000)⟩, ⟨areaIndex (7,8,9),true,(30063/200000)⟩, ⟨areaIndex (3,7,8),true,(18251/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 60,[30, 14, 43],⟨areaIndex (1,4,9),true,(780059/1000000)⟩⟩, .regular ⟨.polynomial 60,[31, 328, 15],⟨areaIndex (4,7,9),false,(442119/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[6, 16, 12],⟨areaIndex (1,8,9),true,(449689/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 349, 14],⟨areaIndex (2,3,8),true,(93457/250000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 328, 339],⟨areaIndex (2,8,9),false,(2603/5000)⟩⟩, .regular ⟨.polynomial 35,[14, 16, 342],⟨areaIndex (3,4,7),true,(175361/500000)⟩⟩,
   .regular ⟨.polynomial 53,[343, 341, 16],⟨areaIndex (4,7,9),true,(67263/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[338, 0, 369, 38, 338],⟨areaIndex (0,4,7),false,(225437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[339, 1, 370, 39, 379, 27, 367],⟨areaIndex (1,2,7),true,(102483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[336, 2, 23, 39, 336],⟨areaIndex (1,4,7),false,(394537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[337, 3, 24, 40, 29, 334],⟨areaIndex (2,4,7),false,(56421/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[338, 4, 25, 41, 370, 358],⟨areaIndex (2,7,9),true,(80919/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(80919/500000)⟩, ⟨areaIndex (2,4,7),false,(56421/200000)⟩, ⟨areaIndex (1,4,7),false,(394537/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(102483/1000000)⟩, ⟨areaIndex (0,4,7),false,(225437/500000)⟩, ⟨areaIndex (4,7,9),true,(67263/200000)⟩,
   ⟨areaIndex (3,4,7),true,(175361/500000)⟩, ⟨areaIndex (2,8,9),false,(2603/5000)⟩, ⟨areaIndex (2,3,8),true,(93457/250000)⟩,
   ⟨areaIndex (1,8,9),true,(449689/1000000)⟩, ⟨areaIndex (4,7,9),false,(442119/1000000)⟩, ⟨areaIndex (1,4,9),true,(780059/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[339, 347, 9, 28, 339],⟨areaIndex (1,4,8),false,(87913/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[45, 24, 359, 20, 384, 39, 42],⟨areaIndex (0,1,7),true,(7409/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,9, true⟩,[338, 7, 2, 22, 373, 341],⟨areaIndex (1,7,9),false,(263463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[339, 8, 3, 23, 341, 366],⟨areaIndex (2,3,7),false,(136111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[11, 26, 4, 362, 34, 33, 44],⟨areaIndex (0,4,7),true,(6389/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[12, 27, 5, 363, 36, 33, 16],⟨areaIndex (1,4,7),true,(301111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[43, 355, 29, 27, 44, 387, 4],⟨areaIndex (0,1,8),true,(156201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,7, true⟩,[17, 29, 354, 356, 9, 33],⟨areaIndex (1,7,8),false,(38833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,9, true⟩,[18, 30, 355, 357, 347, 5],⟨areaIndex (1,8,9),false,(573511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,3, true⟩,[19, 31, 356, 358, 347, 5, 372],⟨areaIndex (2,3,8),false,(270721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[20, 32, 357, 359, 30, 369],⟨areaIndex (2,4,8),true,(92943/500000)⟩⟩, .regular ⟨.polynomial 37,[28, 360],⟨areaIndex (0,4,9),true,(757387/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(757387/1000000)⟩, ⟨areaIndex (2,4,8),true,(92943/500000)⟩, ⟨areaIndex (2,3,8),false,(270721/500000)⟩,
   ⟨areaIndex (1,8,9),false,(573511/1000000)⟩, ⟨areaIndex (1,7,8),false,(38833/200000)⟩, ⟨areaIndex (0,1,8),true,(156201/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(301111/1000000)⟩, ⟨areaIndex (0,4,7),true,(6389/20000)⟩, ⟨areaIndex (2,3,7),false,(136111/500000)⟩,
   ⟨areaIndex (1,7,9),false,(263463/1000000)⟩, ⟨areaIndex (0,1,7),true,(7409/50000)⟩, ⟨areaIndex (1,4,8),false,(87913/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 40,[370, 27],⟨areaIndex (2,3,5),true,(354277/500000)⟩⟩, .regular ⟨.polynomial 41,[11, 390, 383],⟨areaIndex (0,1,3),true,(16709/50000)⟩⟩,
   .regular ⟨.polynomial 42,[354, 384, 8],⟨areaIndex (3,4,7),false,(50023/100000)⟩⟩, .regular ⟨.polynomial 58,[9, 41, 20],⟨areaIndex (1,4,9),true,(160183/200000)⟩⟩,
   .regular ⟨.polynomial 58,[355, 10, 42],⟨areaIndex (4,7,9),false,(429741/1000000)⟩⟩, .regular ⟨.polynomial 4,[353, 6, 364],⟨areaIndex (2,8,9),false,(516377/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[401, 2, 399, 389, 30],⟨areaIndex (0,1,9),true,(869/5000)⟩⟩, .regular ⟨.polynomial 5,[402, 3, 400, 390, 33],⟨areaIndex (1,2,4),true,(7627/40000)⟩⟩,
   .regular ⟨.polynomial 45,[401, 379, 8, 0, 359],⟨areaIndex (0,2,4),true,(121733/500000)⟩⟩, .regular ⟨.polynomial 10,[16, 368, 9, 370, 4],⟨areaIndex (0,4,8),true,(233037/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[391, 371, 16, 372, 21],⟨areaIndex (4,5,7),true,(13447/125000)⟩⟩, .regular ⟨.polynomial 12,[17, 370, 7, 372, 6],⟨areaIndex (1,4,8),true,(29811/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(29811/125000)⟩, ⟨areaIndex (4,5,7),true,(13447/125000)⟩, ⟨areaIndex (0,4,8),true,(233037/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(121733/500000)⟩, ⟨areaIndex (1,2,4),true,(7627/40000)⟩, ⟨areaIndex (0,1,9),true,(869/5000)⟩,
   ⟨areaIndex (2,8,9),false,(516377/1000000)⟩, ⟨areaIndex (4,7,9),false,(429741/1000000)⟩, ⟨areaIndex (1,4,9),true,(160183/200000)⟩,
   ⟨areaIndex (3,4,7),false,(50023/100000)⟩, ⟨areaIndex (0,1,3),true,(16709/50000)⟩, ⟨areaIndex (2,3,5),true,(354277/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 15,[44, 371, 383, 373, 7],⟨areaIndex (2,4,8),true,(191241/1000000)⟩⟩, .regular ⟨.polynomial 56,[23, 30, 399, 19, 29],⟨areaIndex (1,7,9),true,(172639/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[403, 31, 400, 32, 30],⟨areaIndex (3,7,9),true,(8857/62500)⟩⟩, .regular ⟨.polynomial 66,[30, 33, 397, 47, 29],⟨areaIndex (2,3,7),true,(135817/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[31, 377, 22, 386, 20],⟨areaIndex (2,4,7),true,(193311/1000000)⟩⟩, .regular ⟨.polynomial 59,[32, 34, 3, 0, 31],⟨areaIndex (2,7,9),true,(171947/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 379, 388, 36, 31],⟨areaIndex (3,7,8),true,(80197/500000)⟩⟩, .regular ⟨.polynomial 47,[389, 36, 1, 380, 32],⟨areaIndex (7,8,9),true,(33511/200000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 45, 391, 25, 403, 10, 371],⟨areaIndex (0,2,8),true,(46181/200000)⟩⟩, .regular ⟨.polynomial 62,[382, 404, 391, 17, 8, 7, 24],⟨areaIndex (2,4,7),true,(50631/250000)⟩⟩,
   .regular ⟨.polynomial 21,[39, 1, 408, 9, 22, 392, 16],⟨areaIndex (0,4,7),true,(80309/250000)⟩⟩, .regular ⟨.polynomial 23,[15, 8, 394, 405, 406, 41, 374],⟨areaIndex (2,3,7),true,(2777/20000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(2777/20000)⟩, ⟨areaIndex (0,4,7),true,(80309/250000)⟩, ⟨areaIndex (2,4,7),true,(50631/250000)⟩,
   ⟨areaIndex (0,2,8),true,(46181/200000)⟩, ⟨areaIndex (7,8,9),true,(33511/200000)⟩, ⟨areaIndex (3,7,8),true,(80197/500000)⟩,
   ⟨areaIndex (2,7,9),true,(171947/1000000)⟩, ⟨areaIndex (2,4,7),true,(193311/1000000)⟩, ⟨areaIndex (2,3,7),true,(135817/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(8857/62500)⟩, ⟨areaIndex (1,7,9),true,(172639/1000000)⟩, ⟨areaIndex (2,4,8),true,(191241/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 57,[419, 41, 407, 1, 17, 2, 38],⟨areaIndex (0,2,9),true,(61053/250000)⟩⟩, .regular ⟨.polynomial 24,[24, 386, 390, 3, 45, 14, 22],⟨areaIndex (2,5,8),true,(9991/40000)⟩⟩,
   .regular ⟨.polynomial 25,[17, 6, 26, 396, 1, 387, 374],⟨areaIndex (0,7,8),true,(6737/40000)⟩⟩, .regular ⟨.polynomial 60,[33, 13, 44],⟨areaIndex (1,4,9),true,(162013/200000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 398, 9],⟨areaIndex (2,3,8),true,(98061/250000)⟩⟩, .regular ⟨.polynomial 51,[7, 11, 46],⟨areaIndex (2,4,9),true,(355393/500000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 378, 389],⟨areaIndex (2,8,9),false,(255511/500000)⟩⟩, .regular ⟨.polynomial 53,[392, 390, 11],⟨areaIndex (4,7,9),true,(70711/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[387, 0, 418, 9, 387],⟨areaIndex (0,4,7),false,(216817/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[388, 1, 419, 10, 428, 25, 416],⟨areaIndex (1,2,7),true,(2583/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[385, 2, 20, 40, 385],⟨areaIndex (1,4,7),false,(368147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[386, 3, 21, 41, 27, 383],⟨areaIndex (2,4,7),false,(15749/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(15749/62500)⟩, ⟨areaIndex (1,4,7),false,(368147/1000000)⟩, ⟨areaIndex (1,2,7),true,(2583/25000)⟩,
   ⟨areaIndex (0,4,7),false,(216817/500000)⟩, ⟨areaIndex (4,7,9),true,(70711/200000)⟩, ⟨areaIndex (2,8,9),false,(255511/500000)⟩,
   ⟨areaIndex (2,4,9),true,(355393/500000)⟩, ⟨areaIndex (2,3,8),true,(98061/250000)⟩, ⟨areaIndex (1,4,9),true,(162013/200000)⟩,
   ⟨areaIndex (0,7,8),true,(6737/40000)⟩, ⟨areaIndex (2,5,8),true,(9991/40000)⟩, ⟨areaIndex (0,2,9),true,(61053/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[387, 4, 22, 42, 419, 6],⟨areaIndex (2,7,9),true,(173971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[348, 402, 11, 8, 432, 35, 429],⟨areaIndex (0,1,8),true,(159417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[40, 19, 408, 14, 433, 36, 0],⟨areaIndex (0,1,7),true,(75729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[387, 7, 2, 17, 387],⟨areaIndex (2,7,9),false,(14949/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[388, 8, 3, 18, 388],⟨areaIndex (4,7,9),false,(26173/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[10, 21, 4, 411, 33, 29, 13],⟨areaIndex (1,4,7),true,(159837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,7, true⟩,[1, 22, 401, 403, 9, 428],⟨areaIndex (0,7,8),false,(110189/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,7, true⟩,[2, 23, 402, 404, 8, 29],⟨areaIndex (1,7,8),false,(41573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,9, true⟩,[3, 24, 403, 405, 392, 4],⟨areaIndex (2,8,9),false,(495157/1000000)⟩⟩, .regular ⟨.polynomial 58,[396, 3, 13],⟨areaIndex (1,7,9),false,(27639/125000)⟩⟩,
   .regular ⟨.polynomial 68,[1, 416, 26],⟨areaIndex (2,7,9),false,(117301/500000)⟩⟩, .regular ⟨.polynomial 69,[8, 417, 20, 13, 3],⟨areaIndex (0,2,7),true,(189349/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(189349/1000000)⟩, ⟨areaIndex (2,7,9),false,(117301/500000)⟩, ⟨areaIndex (1,7,9),false,(27639/125000)⟩,
   ⟨areaIndex (2,8,9),false,(495157/1000000)⟩, ⟨areaIndex (1,7,8),false,(41573/250000)⟩, ⟨areaIndex (0,7,8),false,(110189/500000)⟩,
   ⟨areaIndex (1,4,7),true,(159837/500000)⟩, ⟨areaIndex (4,7,9),false,(26173/62500)⟩, ⟨areaIndex (2,7,9),false,(14949/62500)⟩,
   ⟨areaIndex (0,1,7),true,(75729/500000)⟩, ⟨areaIndex (0,1,8),true,(159417/1000000)⟩, ⟨areaIndex (2,7,9),true,(173971/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 56,[9, 16, 434, 6, 2],⟨areaIndex (0,4,7),true,(188317/500000)⟩⟩, .regular ⟨.polynomial 56,[10, 17, 435, 7, 16],⟨areaIndex (1,7,9),true,(192047/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[2, 411, 1, 420, 7],⟨areaIndex (2,4,7),true,(119423/500000)⟩⟩, .regular ⟨.polynomial 67,[7, 15, 17, 412, 421],⟨areaIndex (1,4,7),false,(1389/4000)⟩⟩,
   .regular ⟨.polynomial 59,[18, 20, 2, 1, 5],⟨areaIndex (1,4,7),true,(87807/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(87807/250000)⟩, ⟨areaIndex (1,4,7),false,(1389/4000)⟩, ⟨areaIndex (2,4,7),true,(119423/500000)⟩,
   ⟨areaIndex (1,7,9),true,(192047/1000000)⟩, ⟨areaIndex (0,4,7),true,(188317/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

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
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (1,4,7)) (low := (87807/250000))
    (high := (1389/4000)) hb34
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpppmpStage0
