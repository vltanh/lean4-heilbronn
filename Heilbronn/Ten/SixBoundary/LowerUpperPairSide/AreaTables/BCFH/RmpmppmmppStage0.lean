module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmppmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(44639/62500)), ((21139/200000),(260757/500000)), ((478337/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((478337/1000000),(881577/1000000)), ((18607/40000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4344/15625),(184993/250000)), ((212863/1000000),(656731/1000000)), ((28341/250000),(73849/100000)), ((45259/100000),(448229/500000)), ((71/100),(1)), ((119863/1000000),(508997/1000000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(765135097989/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(955514659/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(48667477257/62500000000)⟩,
   ⟨areaIndex (0,1,2),false,(17317298299/31250000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (765135097989/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955514659/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (48667477257/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (17317298299/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 1 2 4 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 9 2 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 2 3 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 8 0 4 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 0 2 4 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,1,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (4,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,4,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,5,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (4,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 4 2 5 7 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .six 1 4 2 3 5 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (0,2,8) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,5,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 43, 24],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 44, 13],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 23, 16],⟨areaIndex (2,3,8),false,(116703/200000)⟩⟩, .regular ⟨.polynomial 3,[57, 48, 55, 54, 11],⟨areaIndex (0,2,5),true,(93993/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 46, 57, 54, 11],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[56, 45, 55, 49, 11],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 31, 2, 45, 13],⟨areaIndex (1,2,5),true,(51479/500000)⟩⟩, .regular ⟨.polynomial 7,[61, 30, 58, 43, 12],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 34, 44, 35, 8],⟨areaIndex (1,2,3),true,(96867/1000000)⟩⟩, .regular ⟨.polynomial 9,[37, 29, 35, 34, 11],⟨areaIndex (2,4,9),true,(817/8000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 41, 53, 49, 18],⟨areaIndex (2,4,8),true,(7263/62500)⟩⟩, .regular ⟨.polynomial 11,[4, 25, 45, 32, 13],⟨areaIndex (1,5,8),true,(212661/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(212661/1000000)⟩, ⟨areaIndex (2,4,8),true,(7263/62500)⟩, ⟨areaIndex (2,4,9),true,(817/8000)⟩,
   ⟨areaIndex (1,2,3),true,(96867/1000000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(51479/500000)⟩,
   ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (0,2,5),true,(93993/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(116703/200000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[37, 26, 33, 29, 14],⟨areaIndex (4,5,8),true,(94701/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 67, 34, 66, 2, 65, 14],⟨areaIndex (0,1,8),true,(55273/500000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 6, 33, 56, 3, 54, 12],⟨areaIndex (2,4,7),true,(121189/1000000)⟩⟩, .regular ⟨.polynomial 15,[42, 45, 29, 53, 36, 48, 12],⟨areaIndex (1,5,7),true,(169897/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[60, 34, 56, 5, 58, 35, 15],⟨areaIndex (4,7,9),true,(145629/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 58, 59, 36, 9, 30, 24],⟨areaIndex (7,8,9),true,(5871/62500)⟩⟩,
   .regular ⟨.polynomial 18,[46, 29, 35, 37, 45, 31, 19],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 19,[5, 62, 50],⟨areaIndex (0,1,4),true,(148273/500000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 61, 39],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 21,[59, 53, 6],⟨areaIndex (1,2,4),true,(307189/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[55, 52, 3],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 23,[55, 52, 6],⟨areaIndex (1,4,9),true,(331629/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(331629/1000000)⟩, ⟨areaIndex (1,3,8),true,(56303/200000)⟩, ⟨areaIndex (1,2,4),true,(307189/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(72203/250000)⟩, ⟨areaIndex (0,1,4),true,(148273/500000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩,
   ⟨areaIndex (7,8,9),true,(5871/62500)⟩, ⟨areaIndex (4,7,9),true,(145629/1000000)⟩, ⟨areaIndex (1,5,7),true,(169897/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(121189/1000000)⟩, ⟨areaIndex (0,1,8),true,(55273/500000)⟩, ⟨areaIndex (4,5,8),true,(94701/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[38, 5, 35],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 25,[12, 38, 36],⟨areaIndex (4,5,7),true,(280701/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[61],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 27,[52],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 28,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[56],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[55],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 62, 74, 17, 85, 38],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 63, 75, 18, 27, 38],⟨areaIndex (0,8,9),false,(159961/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 64, 76, 19, 84, 11],⟨areaIndex (2,4,8),true,(6457/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 65, 77, 20, 76, 10],⟨areaIndex (4,8,9),true,(132293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[42, 1, 78, 14, 81, 61, 50],⟨areaIndex (3,8,9),true,(60123/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(60123/500000)⟩, ⟨areaIndex (4,8,9),true,(132293/1000000)⟩, ⟨areaIndex (2,4,8),true,(6457/50000)⟩,
   ⟨areaIndex (0,8,9),false,(159961/250000)⟩, ⟨areaIndex (0,2,8),false,(642157/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (4,5,7),true,(280701/1000000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[4, 55, 77, 30, 85, 64, 52],⟨areaIndex (3,4,7),true,(123619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 56, 78, 31, 83, 63, 1],⟨areaIndex (3,7,9),true,(124299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 57, 79, 32, 80, 28, 3],⟨areaIndex (4,7,9),true,(6021/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[45, 0, 79, 83, 90, 31],⟨areaIndex (0,2,7),true,(51617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[46, 1, 80, 84, 46],⟨areaIndex (0,4,7),false,(118893/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[8, 23, 81, 82, 95, 78, 77],⟨areaIndex (1,2,7),true,(60017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[46, 17, 26, 75, 78, 68, 62],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[47, 57, 31, 20, 34, 70],⟨areaIndex (2,3,8),true,(25801/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[48, 58, 32, 21, 37, 15],⟨areaIndex (2,5,8),false,(554273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[16, 59, 66, 1, 38, 79],⟨areaIndex (1,5,8),true,(56009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[17, 60, 67, 2, 71, 63],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[48, 21, 69, 32, 16, 17],⟨areaIndex (3,4,7),false,(6843/25000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(6843/25000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (1,5,8),true,(56009/250000)⟩,
   ⟨areaIndex (2,5,8),false,(554273/1000000)⟩, ⟨areaIndex (2,3,8),true,(25801/125000)⟩, ⟨areaIndex (2,7,9),true,(110469/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(60017/500000)⟩, ⟨areaIndex (0,4,7),false,(118893/200000)⟩, ⟨areaIndex (0,2,7),true,(51617/500000)⟩,
   ⟨areaIndex (4,7,9),true,(6021/31250)⟩, ⟨areaIndex (3,7,9),true,(124299/1000000)⟩, ⟨areaIndex (3,4,7),true,(123619/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[49, 1, 69, 14, 102, 28, 100],⟨areaIndex (0,1,8),true,(157417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[50, 2, 70, 15, 18, 19],⟨areaIndex (3,4,8),false,(104579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 61, 69, 72, 75, 16],⟨areaIndex (2,4,7),true,(2158/15625)⟩⟩, .regular ⟨.polynomial 30,[70, 32],⟨areaIndex (2,3,5),true,(139073/200000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 95, 83],⟨areaIndex (0,1,4),true,(343417/1000000)⟩⟩, .regular ⟨.polynomial 32,[101, 93, 15],⟨areaIndex (0,3,9),true,(310299/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 86, 3],⟨areaIndex (1,2,4),true,(175573/500000)⟩⟩, .regular ⟨.polynomial 34,[13, 85, 74],⟨areaIndex (1,2,8),true,(153017/500000)⟩⟩,
   .regular ⟨.polynomial 35,[89, 88, 19],⟨areaIndex (1,3,4),true,(309619/1000000)⟩⟩, .regular ⟨.polynomial 36,[88, 11, 10],⟨areaIndex (1,4,5),true,(416803/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[90, 87, 19],⟨areaIndex (1,4,9),true,(23667/62500)⟩⟩, .regular ⟨.polynomial 38,[81, 16, 69],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(296469/1000000)⟩, ⟨areaIndex (1,4,9),true,(23667/62500)⟩, ⟨areaIndex (1,4,5),true,(416803/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(309619/1000000)⟩, ⟨areaIndex (1,2,8),true,(153017/500000)⟩, ⟨areaIndex (1,2,4),true,(175573/500000)⟩,
   ⟨areaIndex (0,3,9),true,(310299/1000000)⟩, ⟨areaIndex (0,1,4),true,(343417/1000000)⟩, ⟨areaIndex (2,3,5),true,(139073/200000)⟩,
   ⟨areaIndex (2,4,7),true,(2158/15625)⟩, ⟨areaIndex (3,4,8),false,(104579/500000)⟩, ⟨areaIndex (0,1,8),true,(157417/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[13, 73, 71],⟨areaIndex (4,5,7),true,(285767/1000000)⟩⟩, .regular ⟨.polynomial 3,[115, 106, 113, 112, 34],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[116, 104, 9, 54, 69],⟨areaIndex (0,1,9),true,(54979/500000)⟩⟩, .regular ⟨.polynomial 6,[117, 88, 1, 8, 70],⟨areaIndex (1,2,5),true,(56823/500000)⟩⟩,
   .regular ⟨.polynomial 7,[118, 54, 115, 100, 69],⟨areaIndex (0,2,9),true,(47713/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 91, 101, 93, 37],⟨areaIndex (1,2,3),true,(17839/125000)⟩⟩,
   .regular ⟨.polynomial 9,[94, 6, 92, 91, 37],⟨areaIndex (2,4,9),true,(27467/250000)⟩⟩, .regular ⟨.polynomial 11,[3, 81, 101, 88, 38],⟨areaIndex (1,5,8),true,(56283/250000)⟩⟩,
   .regular ⟨.polynomial 41,[101, 7, 100, 43, 20],⟨areaIndex (1,5,7),true,(192741/1000000)⟩⟩, .regular ⟨.polynomial 42,[102, 30, 101, 31, 21],⟨areaIndex (1,7,9),true,(21539/200000)⟩⟩,
   .regular ⟨.polynomial 43,[117, 101, 113, 47, 20],⟨areaIndex (0,1,8),true,(41631/250000)⟩⟩, .regular ⟨.polynomial 44,[107, 86, 12, 97, 43],⟨areaIndex (1,3,9),true,(143351/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(143351/1000000)⟩, ⟨areaIndex (0,1,8),true,(41631/250000)⟩, ⟨areaIndex (1,7,9),true,(21539/200000)⟩,
   ⟨areaIndex (1,5,7),true,(192741/1000000)⟩, ⟨areaIndex (1,5,8),true,(56283/250000)⟩, ⟨areaIndex (2,4,9),true,(27467/250000)⟩,
   ⟨areaIndex (1,2,3),true,(17839/125000)⟩, ⟨areaIndex (0,2,9),true,(47713/500000)⟩, ⟨areaIndex (1,2,5),true,(56823/500000)⟩,
   ⟨areaIndex (0,1,9),true,(54979/500000)⟩, ⟨areaIndex (0,2,5),true,(101513/1000000)⟩, ⟨areaIndex (4,5,7),true,(285767/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[94, 103, 91, 14, 93, 104, 77],⟨areaIndex (5,7,8),true,(23637/250000)⟩⟩, .regular ⟨.polynomial 17,[6, 114, 115, 92, 8, 86, 80],⟨areaIndex (7,8,9),true,(94869/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[102, 1, 91, 93, 22, 87, 75],⟨areaIndex (3,7,8),true,(95867/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 118, 106],⟨areaIndex (0,1,4),true,(88131/250000)⟩⟩,
   .regular ⟨.polynomial 22,[109, 106, 1],⟨areaIndex (1,3,8),true,(281867/1000000)⟩⟩, .regular ⟨.polynomial 23,[109, 7, 38],⟨areaIndex (1,4,9),true,(393367/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[100, 97, 5],⟨areaIndex (2,5,8),true,(70137/250000)⟩⟩, .regular ⟨.polynomial 24,[93, 4, 6],⟨areaIndex (3,5,7),true,(56683/200000)⟩⟩,
   .regular ⟨.polynomial 25,[33, 93, 7],⟨areaIndex (4,5,7),true,(57463/200000)⟩⟩, .regular ⟨.polynomial 26,[24],⟨areaIndex (0,1,4),false,(690381/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[16],⟨areaIndex (1,2,5),true,(17839/125000)⟩⟩, .regular ⟨.polynomial 28,[31],⟨areaIndex (3,4,5),false,(60927/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(60927/200000)⟩, ⟨areaIndex (1,2,5),true,(17839/125000)⟩, ⟨areaIndex (0,1,4),false,(690381/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(57463/200000)⟩, ⟨areaIndex (3,5,7),true,(56683/200000)⟩, ⟨areaIndex (2,5,8),true,(70137/250000)⟩,
   ⟨areaIndex (1,4,9),true,(393367/1000000)⟩, ⟨areaIndex (1,3,8),true,(281867/1000000)⟩, ⟨areaIndex (0,1,4),true,(88131/250000)⟩,
   ⟨areaIndex (3,7,8),true,(95867/1000000)⟩, ⟨areaIndex (7,8,9),true,(94869/1000000)⟩, ⟨areaIndex (5,7,8),true,(23637/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[2, 115, 127, 13, 138, 91],⟨areaIndex (0,2,8),false,(315769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[3, 116, 128, 14, 22, 91],⟨areaIndex (0,8,9),false,(314101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[4, 117, 129, 15, 95, 91],⟨areaIndex (1,2,8),false,(80187/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 118, 130, 16, 138, 32],⟨areaIndex (2,4,8),true,(140789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[6, 119, 131, 17, 34, 16, 103],⟨areaIndex (3,8,9),true,(64527/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 120, 132, 18, 131, 11],⟨areaIndex (4,8,9),true,(146477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 109, 131, 50, 36, 116, 1],⟨areaIndex (3,7,9),true,(32723/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 110, 132, 51, 133, 24, 1],⟨areaIndex (4,7,9),true,(201871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[51, 105, 133, 135, 38, 107, 1],⟨areaIndex (3,8,9),true,(66461/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[99, 1, 133, 137, 144, 28],⟨areaIndex (0,2,7),true,(103581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[100, 2, 134, 138, 100],⟨areaIndex (0,4,7),false,(292633/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 21, 135, 136, 149, 39, 131],⟨areaIndex (1,2,7),true,(124537/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(124537/1000000)⟩, ⟨areaIndex (0,4,7),false,(292633/500000)⟩, ⟨areaIndex (0,2,7),true,(103581/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(66461/500000)⟩, ⟨areaIndex (4,7,9),true,(201871/1000000)⟩, ⟨areaIndex (3,7,9),true,(32723/250000)⟩,
   ⟨areaIndex (4,8,9),true,(146477/1000000)⟩, ⟨areaIndex (3,8,9),true,(64527/500000)⟩, ⟨areaIndex (2,4,8),true,(140789/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(80187/125000)⟩, ⟨areaIndex (0,8,9),false,(314101/500000)⟩, ⟨areaIndex (0,2,8),false,(315769/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[9, 115, 126, 0, 39, 124, 112],⟨areaIndex (3,4,7),true,(128089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[101, 17, 28, 130, 133, 123, 37],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[102, 112, 30, 21, 32, 46],⟨areaIndex (2,3,8),true,(4227/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[103, 113, 31, 22, 16, 70],⟨areaIndex (2,5,8),false,(550217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[71, 114, 21, 1, 17, 134],⟨areaIndex (1,5,8),true,(229297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[72, 115, 22, 2, 126, 118],⟨areaIndex (4,5,8),true,(49963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[103, 21, 124, 51, 71, 18],⟨areaIndex (3,4,7),false,(136753/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[104, 1, 24, 15, 157, 27, 155],⟨areaIndex (0,1,8),true,(175589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 31, 123, 126, 129, 16],⟨areaIndex (2,4,7),true,(141099/1000000)⟩⟩, .regular ⟨.polynomial 48,[118, 31],⟨areaIndex (0,4,9),true,(694719/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[136, 33],⟨areaIndex (1,3,5),true,(347199/500000)⟩⟩, .regular ⟨.polynomial 30,[126, 32],⟨areaIndex (2,3,5),true,(695717/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(695717/1000000)⟩, ⟨areaIndex (1,3,5),true,(347199/500000)⟩, ⟨areaIndex (0,4,9),true,(694719/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(141099/1000000)⟩, ⟨areaIndex (0,1,8),true,(175589/1000000)⟩, ⟨areaIndex (3,4,7),false,(136753/500000)⟩,
   ⟨areaIndex (4,5,8),true,(49963/500000)⟩, ⟨areaIndex (1,5,8),true,(229297/1000000)⟩, ⟨areaIndex (2,5,8),false,(550217/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(4227/20000)⟩, ⟨areaIndex (2,7,9),true,(11211/100000)⟩, ⟨areaIndex (3,4,7),true,(128089/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[4, 151, 139],⟨areaIndex (0,1,4),true,(361589/1000000)⟩⟩, .regular ⟨.polynomial 32,[157, 149, 18],⟨areaIndex (0,3,9),true,(79223/250000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 142, 5],⟨areaIndex (1,2,4),true,(89659/250000)⟩⟩, .regular ⟨.polynomial 34,[15, 141, 130],⟨areaIndex (1,2,8),true,(310537/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[145, 144, 15],⟨areaIndex (1,3,4),true,(314089/1000000)⟩⟩, .regular ⟨.polynomial 36,[144, 12, 11],⟨areaIndex (1,4,5),true,(422223/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[136, 16, 124],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩, .regular ⟨.polynomial 39,[13, 128, 42],⟨areaIndex (4,5,7),true,(143737/500000)⟩⟩,
   .regular ⟨.polynomial 4,[170, 10, 7, 51, 123],⟨areaIndex (0,1,9),true,(112427/1000000)⟩⟩, .regular ⟨.polynomial 7,[171, 50, 168, 153, 122],⟨areaIndex (0,2,9),true,(48177/500000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 144, 154, 146, 90],⟨areaIndex (1,2,3),true,(36247/250000)⟩⟩, .regular ⟨.polynomial 9,[147, 4, 145, 144, 90],⟨areaIndex (2,4,9),true,(55041/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(55041/500000)⟩, ⟨areaIndex (1,2,3),true,(36247/250000)⟩, ⟨areaIndex (0,2,9),true,(48177/500000)⟩,
   ⟨areaIndex (0,1,9),true,(112427/1000000)⟩, ⟨areaIndex (4,5,7),true,(143737/500000)⟩, ⟨areaIndex (2,5,9),true,(29811/100000)⟩,
   ⟨areaIndex (1,4,5),true,(422223/1000000)⟩, ⟨areaIndex (1,3,4),true,(314089/1000000)⟩, ⟨areaIndex (1,2,8),true,(310537/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(89659/250000)⟩, ⟨areaIndex (0,3,9),true,(79223/250000)⟩, ⟨areaIndex (0,1,4),true,(361589/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 11,[37, 134, 13, 41, 91],⟨areaIndex (1,5,8),true,(11471/50000)⟩⟩, .regular ⟨.polynomial 41,[154, 5, 153, 41, 18],⟨areaIndex (1,5,7),true,(97059/500000)⟩⟩,
   .regular ⟨.polynomial 42,[155, 30, 154, 31, 19],⟨areaIndex (1,7,9),true,(113149/1000000)⟩⟩, .regular ⟨.polynomial 45,[145, 154, 142, 9, 44, 155, 128],⟨areaIndex (5,7,8),true,(95383/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 165, 18, 143, 6, 137, 131],⟨areaIndex (7,8,9),true,(19013/200000)⟩⟩, .regular ⟨.polynomial 18,[153, 1, 142, 144, 17, 138, 126],⟨areaIndex (3,7,8),true,(6001/62500)⟩⟩,
   .regular ⟨.polynomial 22,[159, 156, 0],⟨areaIndex (1,3,8),true,(8813/31250)⟩⟩, .regular ⟨.polynomial 23,[159, 4, 35],⟨areaIndex (1,4,9),true,(20401/50000)⟩⟩,
   .regular ⟨.polynomial 46,[150, 147, 4],⟨areaIndex (2,5,8),true,(281383/1000000)⟩⟩, .regular ⟨.polynomial 24,[143, 3, 5],⟨areaIndex (3,5,7),true,(284399/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 143, 6],⟨areaIndex (4,5,7),true,(288309/1000000)⟩⟩, .regular ⟨.polynomial 26,[18],⟨areaIndex (0,1,4),false,(685911/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(685911/1000000)⟩, ⟨areaIndex (4,5,7),true,(288309/1000000)⟩, ⟨areaIndex (3,5,7),true,(284399/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(281383/1000000)⟩, ⟨areaIndex (1,4,9),true,(20401/50000)⟩, ⟨areaIndex (1,3,8),true,(8813/31250)⟩,
   ⟨areaIndex (3,7,8),true,(6001/62500)⟩, ⟨areaIndex (7,8,9),true,(19013/200000)⟩, ⟨areaIndex (5,7,8),true,(95383/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(113149/1000000)⟩, ⟨areaIndex (1,5,7),true,(97059/500000)⟩, ⟨areaIndex (1,5,8),true,(11471/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[13],⟨areaIndex (1,2,5),true,(36247/250000)⟩⟩, .regular ⟨.polynomial 28,[25],⟨areaIndex (3,4,5),false,(304283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[2, 165, 177, 30, 188, 141],⟨areaIndex (0,2,8),false,(629909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[3, 166, 178, 31, 18, 141],⟨areaIndex (0,8,9),false,(25049/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[4, 167, 179, 32, 145, 141],⟨areaIndex (1,2,8),false,(32031/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 168, 180, 33, 188, 26],⟨areaIndex (2,4,8),true,(71361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[6, 169, 181, 34, 32, 10],⟨areaIndex (4,8,9),true,(37379/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 158, 180, 45, 29, 165, 46],⟨areaIndex (3,7,9),true,(6631/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 159, 181, 46, 34, 20, 1],⟨areaIndex (4,7,9),true,(101441/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[46, 154, 182, 184, 31, 156, 1],⟨areaIndex (3,8,9),true,(16859/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[148, 1, 182, 186, 193, 24],⟨areaIndex (0,2,7),true,(831/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[7, 18, 183, 184, 197, 31, 179],⟨areaIndex (1,2,7),true,(62653/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(62653/500000)⟩, ⟨areaIndex (0,2,7),true,(831/8000)⟩, ⟨areaIndex (3,8,9),true,(16859/125000)⟩,
   ⟨areaIndex (4,7,9),true,(101441/500000)⟩, ⟨areaIndex (3,7,9),true,(6631/50000)⟩, ⟨areaIndex (4,8,9),true,(37379/250000)⟩,
   ⟨areaIndex (2,4,8),true,(71361/500000)⟩, ⟨areaIndex (1,2,8),false,(32031/50000)⟩, ⟨areaIndex (0,8,9),false,(25049/40000)⟩,
   ⟨areaIndex (0,2,8),false,(629909/1000000)⟩, ⟨areaIndex (3,4,5),false,(304283/1000000)⟩, ⟨areaIndex (1,2,5),true,(36247/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[7, 163, 174, 0, 31, 172, 160],⟨areaIndex (3,4,7),true,(64393/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[149, 15, 23, 178, 181, 171, 30],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[150, 160, 25, 19, 27, 38],⟨areaIndex (2,3,8),true,(26471/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[151, 161, 26, 20, 14, 118],⟨areaIndex (2,5,8),false,(549867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[119, 162, 19, 1, 15, 41],⟨areaIndex (1,5,8),true,(57573/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[120, 163, 20, 2, 174, 166],⟨areaIndex (4,5,8),true,(100011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[151, 19, 172, 45, 119, 16],⟨areaIndex (3,4,7),false,(54689/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[152, 1, 22, 13, 205, 42, 203],⟨areaIndex (0,1,8),true,(22341/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 28, 171, 174, 177, 14],⟨areaIndex (2,4,7),true,(35379/250000)⟩⟩, .regular ⟨.polynomial 48,[166, 28],⟨areaIndex (0,4,9),true,(138983/200000)⟩⟩,
   .regular ⟨.polynomial 49,[184, 30],⟨areaIndex (1,3,5),true,(695233/1000000)⟩⟩, .regular ⟨.polynomial 30,[174, 29],⟨areaIndex (2,3,5),true,(347933/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(347933/500000)⟩, ⟨areaIndex (1,3,5),true,(695233/1000000)⟩, ⟨areaIndex (0,4,9),true,(138983/200000)⟩,
   ⟨areaIndex (2,4,7),true,(35379/250000)⟩, ⟨areaIndex (0,1,8),true,(22341/125000)⟩, ⟨areaIndex (3,4,7),false,(54689/200000)⟩,
   ⟨areaIndex (4,5,8),true,(100011/1000000)⟩, ⟨areaIndex (1,5,8),true,(57573/250000)⟩, ⟨areaIndex (2,5,8),false,(549867/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(26471/125000)⟩, ⟨areaIndex (2,7,9),true,(14033/125000)⟩, ⟨areaIndex (3,4,7),true,(64393/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 31,[4, 199, 187],⟨areaIndex (0,1,4),true,(45591/125000)⟩⟩, .regular ⟨.polynomial 32,[205, 197, 17],⟨areaIndex (0,3,9),true,(15931/50000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 190, 5],⟨areaIndex (1,2,4),true,(179911/500000)⟩⟩, .regular ⟨.polynomial 34,[15, 189, 178],⟨areaIndex (1,2,8),true,(155653/500000)⟩⟩,
   .regular ⟨.polynomial 35,[193, 192, 15],⟨areaIndex (1,3,4),true,(157393/500000)⟩⟩, .regular ⟨.polynomial 36,[192, 12, 11],⟨areaIndex (1,4,5),true,(423303/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[184, 16, 172],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩, .regular ⟨.polynomial 39,[13, 176, 39],⟨areaIndex (4,5,7),true,(144197/500000)⟩⟩,
   .regular ⟨.polynomial 4,[218, 10, 7, 46, 171],⟨areaIndex (0,1,9),true,(28293/250000)⟩⟩, .regular ⟨.polynomial 7,[219, 45, 216, 201, 170],⟨areaIndex (0,2,9),true,(4819/50000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 192, 202, 194, 138],⟨areaIndex (1,2,3),true,(36337/250000)⟩⟩, .regular ⟨.polynomial 9,[195, 4, 193, 192, 138],⟨areaIndex (2,4,9),true,(55051/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(55051/500000)⟩, ⟨areaIndex (1,2,3),true,(36337/250000)⟩, ⟨areaIndex (0,2,9),true,(4819/50000)⟩,
   ⟨areaIndex (0,1,9),true,(28293/250000)⟩, ⟨areaIndex (4,5,7),true,(144197/500000)⟩, ⟨areaIndex (2,5,9),true,(37283/125000)⟩,
   ⟨areaIndex (1,4,5),true,(423303/1000000)⟩, ⟨areaIndex (1,3,4),true,(157393/500000)⟩, ⟨areaIndex (1,2,8),true,(155653/500000)⟩,
   ⟨areaIndex (1,2,4),true,(179911/500000)⟩, ⟨areaIndex (0,3,9),true,(15931/50000)⟩, ⟨areaIndex (0,1,4),true,(45591/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 11,[35, 182, 13, 39, 139],⟨areaIndex (1,5,8),true,(230551/1000000)⟩⟩, .regular ⟨.polynomial 41,[202, 5, 201, 39, 18],⟨areaIndex (1,5,7),true,(194809/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[203, 29, 202, 30, 19],⟨areaIndex (1,7,9),true,(22821/200000)⟩⟩, .regular ⟨.polynomial 45,[193, 202, 190, 9, 42, 203, 176],⟨areaIndex (5,7,8),true,(95613/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 213, 18, 191, 6, 185, 179],⟨areaIndex (7,8,9),true,(9509/100000)⟩⟩, .regular ⟨.polynomial 18,[201, 1, 190, 192, 17, 186, 174],⟨areaIndex (3,7,8),true,(96063/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[207, 204, 0],⟨areaIndex (1,3,8),true,(282063/1000000)⟩⟩, .regular ⟨.polynomial 23,[207, 4, 34],⟨areaIndex (1,4,9),true,(409987/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[198, 195, 4],⟨areaIndex (2,5,8),true,(281613/1000000)⟩⟩, .regular ⟨.polynomial 24,[191, 3, 5],⟨areaIndex (3,5,7),true,(71169/250000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 191, 6],⟨areaIndex (4,5,7),true,(18039/62500)⟩⟩, .regular ⟨.polynomial 26,[18],⟨areaIndex (0,1,4),false,(342607/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(342607/500000)⟩, ⟨areaIndex (4,5,7),true,(18039/62500)⟩, ⟨areaIndex (3,5,7),true,(71169/250000)⟩,
   ⟨areaIndex (2,5,8),true,(281613/1000000)⟩, ⟨areaIndex (1,4,9),true,(409987/1000000)⟩, ⟨areaIndex (1,3,8),true,(282063/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(96063/1000000)⟩, ⟨areaIndex (7,8,9),true,(9509/100000)⟩, ⟨areaIndex (5,7,8),true,(95613/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(22821/200000)⟩, ⟨areaIndex (1,5,7),true,(194809/1000000)⟩, ⟨areaIndex (1,5,8),true,(230551/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 47,[13],⟨areaIndex (1,2,5),true,(36337/250000)⟩⟩, .regular ⟨.polynomial 28,[25],⟨areaIndex (3,4,5),false,(152067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[2, 213, 225, 30, 236, 189],⟨areaIndex (0,2,8),false,(629653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[3, 214, 226, 31, 18, 189],⟨areaIndex (0,8,9),false,(312933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[4, 215, 227, 32, 193, 189],⟨areaIndex (1,2,8),false,(640483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 216, 228, 33, 236, 26],⟨areaIndex (2,4,8),true,(35757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[6, 217, 229, 34, 32, 10],⟨areaIndex (4,8,9),true,(149961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 206, 228, 44, 29, 213, 45],⟨areaIndex (3,7,9),true,(133231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 207, 229, 45, 34, 20, 1],⟨areaIndex (4,7,9),true,(101527/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[195, 0, 229, 233, 240, 23],⟨areaIndex (0,2,7),true,(103883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 17, 230, 231, 244, 30, 226],⟨areaIndex (1,2,7),true,(62719/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[6, 210, 221, 0, 30, 219, 207],⟨areaIndex (3,4,7),true,(25779/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(25779/200000)⟩, ⟨areaIndex (1,2,7),true,(62719/500000)⟩, ⟨areaIndex (0,2,7),true,(103883/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(101527/500000)⟩, ⟨areaIndex (3,7,9),true,(133231/1000000)⟩, ⟨areaIndex (4,8,9),true,(149961/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(35757/250000)⟩, ⟨areaIndex (1,2,8),false,(640483/1000000)⟩, ⟨areaIndex (0,8,9),false,(312933/500000)⟩,
   ⟨areaIndex (0,2,8),false,(629653/1000000)⟩, ⟨areaIndex (3,4,5),false,(152067/500000)⟩, ⟨areaIndex (1,2,5),true,(36337/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[196, 14, 22, 225, 228, 218, 29],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[197, 207, 24, 18, 26, 37],⟨areaIndex (2,3,8),true,(105939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[198, 208, 25, 19, 13, 165],⟨areaIndex (2,5,8),false,(54979/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[166, 209, 18, 1, 14, 40],⟨areaIndex (1,5,8),true,(46153/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[167, 210, 19, 2, 221, 213],⟨areaIndex (4,5,8),true,(20007/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[198, 18, 219, 44, 166, 15],⟨areaIndex (3,4,7),false,(13671/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[199, 1, 21, 12, 252, 41, 250],⟨areaIndex (0,1,8),true,(179801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 27, 218, 221, 224, 13],⟨areaIndex (2,4,7),true,(141587/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[213, 27],⟨areaIndex (0,4,9),true,(34747/50000)⟩⟩, .regular ⟨.polynomial 49,[231, 29],⟨areaIndex (1,3,5),true,(695463/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[221, 28],⟨areaIndex (2,3,5),true,(695913/1000000)⟩⟩, .regular ⟨.polynomial 31,[4, 246, 234],⟨areaIndex (0,1,4),true,(365801/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(365801/1000000)⟩, ⟨areaIndex (2,3,5),true,(695913/1000000)⟩, ⟨areaIndex (1,3,5),true,(695463/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(34747/50000)⟩, ⟨areaIndex (2,4,7),true,(141587/1000000)⟩, ⟨areaIndex (0,1,8),true,(179801/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(13671/50000)⟩, ⟨areaIndex (4,5,8),true,(20007/200000)⟩, ⟨areaIndex (1,5,8),true,(46153/200000)⟩,
   ⟨areaIndex (2,5,8),false,(54979/100000)⟩, ⟨areaIndex (2,3,8),true,(105939/500000)⟩, ⟨areaIndex (2,7,9),true,(112279/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[13, 236, 4],⟨areaIndex (1,2,4),true,(14401/40000)⟩⟩, .regular ⟨.polynomial 34,[14, 235, 224],⟨areaIndex (1,2,8),true,(155719/500000)⟩⟩,
   .regular ⟨.polynomial 35,[239, 238, 14],⟨areaIndex (1,3,4),true,(62979/200000)⟩⟩, .regular ⟨.polynomial 36,[238, 11, 10],⟨areaIndex (1,4,5),true,(2119/5000)⟩⟩,
   .regular ⟨.polynomial 38,[230, 15, 218],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩, .regular ⟨.polynomial 4,[263, 8, 5, 43, 216],⟨areaIndex (0,1,9),true,(113303/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[264, 42, 261, 246, 215],⟨areaIndex (0,2,9),true,(48191/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 237, 247, 239, 183],⟨areaIndex (1,2,3),true,(14541/100000)⟩⟩,
   .regular ⟨.polynomial 9,[240, 3, 238, 237, 183],⟨areaIndex (2,4,9),true,(13763/125000)⟩⟩, .regular ⟨.polynomial 11,[32, 227, 11, 36, 184],⟨areaIndex (1,5,8),true,(57709/250000)⟩⟩,
   .regular ⟨.polynomial 42,[247, 25, 246, 26, 16],⟨areaIndex (1,7,9),true,(57191/500000)⟩⟩, .regular ⟨.polynomial 50,[12, 246, 229, 10, 38, 8, 218],⟨areaIndex (2,3,8),true,(13249/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(13249/62500)⟩, ⟨areaIndex (1,7,9),true,(57191/500000)⟩, ⟨areaIndex (1,5,8),true,(57709/250000)⟩,
   ⟨areaIndex (2,4,9),true,(13763/125000)⟩, ⟨areaIndex (1,2,3),true,(14541/100000)⟩, ⟨areaIndex (0,2,9),true,(48191/500000)⟩,
   ⟨areaIndex (0,1,9),true,(113303/1000000)⟩, ⟨areaIndex (2,5,9),true,(298279/1000000)⟩, ⟨areaIndex (1,4,5),true,(2119/5000)⟩,
   ⟨areaIndex (1,3,4),true,(62979/200000)⟩, ⟨areaIndex (1,2,8),true,(155719/500000)⟩, ⟨areaIndex (1,2,4),true,(14401/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 45,[238, 247, 235, 8, 39, 248, 221],⟨areaIndex (5,7,8),true,(957/10000)⟩⟩, .regular ⟨.polynomial 17,[4, 258, 16, 236, 6, 230, 224],⟨areaIndex (7,8,9),true,(95093/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[246, 1, 235, 237, 15, 231, 219],⟨areaIndex (3,7,8),true,(1201/12500)⟩⟩, .regular ⟨.polynomial 22,[252, 249, 0],⟨areaIndex (1,3,8),true,(1763/6250)⟩⟩,
   .regular ⟨.polynomial 23,[252, 5, 31],⟨areaIndex (1,4,9),true,(102609/250000)⟩⟩, .regular ⟨.polynomial 46,[243, 240, 4],⟨areaIndex (2,5,8),true,(2817/10000)⟩⟩,
   .regular ⟨.polynomial 26,[15],⟨areaIndex (0,1,4),false,(137021/200000)⟩⟩, .regular ⟨.polynomial 47,[11],⟨areaIndex (1,2,5),true,(14541/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[1, 255, 267, 25, 278, 231],⟨areaIndex (0,2,8),false,(629613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[2, 256, 268, 26, 15, 231],⟨areaIndex (0,8,9),false,(39113/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[3, 257, 269, 27, 235, 231],⟨areaIndex (1,2,8),false,(640461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 258, 270, 28, 278, 22],⟨areaIndex (2,4,8),true,(143079/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(143079/1000000)⟩, ⟨areaIndex (1,2,8),false,(640461/1000000)⟩, ⟨areaIndex (0,8,9),false,(39113/62500)⟩,
   ⟨areaIndex (0,2,8),false,(629613/1000000)⟩, ⟨areaIndex (1,2,5),true,(14541/100000)⟩, ⟨areaIndex (0,1,4),false,(137021/200000)⟩,
   ⟨areaIndex (2,5,8),true,(2817/10000)⟩, ⟨areaIndex (1,4,9),true,(102609/250000)⟩, ⟨areaIndex (1,3,8),true,(1763/6250)⟩,
   ⟨areaIndex (3,7,8),true,(1201/12500)⟩, ⟨areaIndex (7,8,9),true,(95093/1000000)⟩, ⟨areaIndex (5,7,8),true,(957/10000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[5, 259, 271, 29, 27, 7],⟨areaIndex (4,8,9),true,(150049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 248, 270, 39, 28, 16, 0],⟨areaIndex (4,7,9),true,(5077/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[236, 0, 270, 274, 281, 19],⟨areaIndex (0,2,7),true,(25971/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 13, 271, 272, 285, 25, 267],⟨areaIndex (1,2,7),true,(125461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[5, 251, 262, 0, 25, 260, 248],⟨areaIndex (3,4,7),true,(8057/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[237, 247, 19, 13, 9, 204],⟨areaIndex (2,5,8),false,(68721/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[205, 248, 12, 18, 10, 32],⟨areaIndex (1,5,8),true,(230909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[206, 249, 13, 19, 260, 252],⟨areaIndex (4,5,8),true,(25011/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[237, 0, 14, 8, 290, 32, 288],⟨areaIndex (0,1,8),true,(180171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 20, 256, 259, 262, 9],⟨areaIndex (2,4,7),true,(70801/500000)⟩⟩,
   .regular ⟨.polynomial 48,[251, 20],⟨areaIndex (0,4,9),true,(694943/1000000)⟩⟩, .regular ⟨.polynomial 49,[269, 22],⟨areaIndex (1,3,5),true,(13911/20000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(13911/20000)⟩, ⟨areaIndex (0,4,9),true,(694943/1000000)⟩, ⟨areaIndex (2,4,7),true,(70801/500000)⟩,
   ⟨areaIndex (0,1,8),true,(180171/1000000)⟩, ⟨areaIndex (4,5,8),true,(25011/250000)⟩, ⟨areaIndex (1,5,8),true,(230909/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(68721/125000)⟩, ⟨areaIndex (3,4,7),true,(8057/62500)⟩, ⟨areaIndex (1,2,7),true,(125461/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(25971/250000)⟩, ⟨areaIndex (4,7,9),true,(5077/25000)⟩, ⟨areaIndex (4,8,9),true,(150049/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 30,[259, 21],⟨areaIndex (2,3,5),true,(69593/100000)⟩⟩, .regular ⟨.polynomial 31,[4, 284, 272],⟨areaIndex (0,1,4),true,(366171/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 283, 261],⟨areaIndex (0,2,8),true,(72471/250000)⟩⟩, .regular ⟨.polynomial 33,[11, 275, 5],⟨areaIndex (1,2,4),true,(360063/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 274, 263],⟨areaIndex (1,2,8),true,(311461/1000000)⟩⟩, .regular ⟨.polynomial 35,[278, 277, 12],⟨areaIndex (1,3,4),true,(9841/31250)⟩⟩,
   .regular ⟨.polynomial 36,[277, 11, 10],⟨areaIndex (1,4,5),true,(423953/1000000)⟩⟩, .regular ⟨.polynomial 4,[301, 8, 5, 36, 254],⟨areaIndex (0,1,9),true,(1771/15625)⟩⟩,
   .regular ⟨.polynomial 40,[4, 274, 284, 276, 220],⟨areaIndex (1,2,3),true,(72711/500000)⟩⟩, .regular ⟨.polynomial 11,[25, 263, 9, 27, 220],⟨areaIndex (1,5,8),true,(28867/125000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 281, 264, 6, 28, 4, 253],⟨areaIndex (2,3,8),true,(106013/500000)⟩⟩, .regular ⟨.polynomial 45,[273, 282, 270, 4, 29, 283, 256],⟨areaIndex (5,7,8),true,(95729/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(95729/1000000)⟩, ⟨areaIndex (2,3,8),true,(106013/500000)⟩, ⟨areaIndex (1,5,8),true,(28867/125000)⟩,
   ⟨areaIndex (1,2,3),true,(72711/500000)⟩, ⟨areaIndex (0,1,9),true,(1771/15625)⟩, ⟨areaIndex (1,4,5),true,(423953/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(9841/31250)⟩, ⟨areaIndex (1,2,8),true,(311461/1000000)⟩, ⟨areaIndex (1,2,4),true,(360063/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(72471/250000)⟩, ⟨areaIndex (0,1,4),true,(366171/1000000)⟩, ⟨areaIndex (2,3,5),true,(69593/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[39, 293, 13, 271, 41, 265, 259],⟨areaIndex (7,8,9),true,(47547/500000)⟩⟩, .regular ⟨.polynomial 18,[281, 1, 270, 272, 12, 266, 254],⟨areaIndex (3,7,8),true,(19217/200000)⟩⟩,
   .regular ⟨.polynomial 22,[287, 284, 0],⟨areaIndex (1,3,8),true,(56417/200000)⟩⟩, .regular ⟨.polynomial 46,[277, 274, 3],⟨areaIndex (2,5,8),true,(281729/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[10],⟨areaIndex (0,1,4),false,(21409/31250)⟩⟩, .regular ⟨.polynomial 47,[8],⟨areaIndex (1,2,5),true,(72711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[1, 289, 301, 21, 10, 264],⟨areaIndex (0,8,9),false,(156449/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[2, 290, 302, 22, 268, 264],⟨areaIndex (1,2,8),false,(320229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 291, 303, 23, 311, 16],⟨areaIndex (2,4,8),true,(143087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 8, 301, 302, 315, 16, 297],⟨areaIndex (1,2,7),true,(25093/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[2, 281, 292, 0, 16, 290, 278],⟨areaIndex (3,4,7),true,(25783/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[267, 277, 13, 8, 5, 234],⟨areaIndex (2,5,8),false,(549763/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(549763/1000000)⟩, ⟨areaIndex (3,4,7),true,(25783/200000)⟩, ⟨areaIndex (1,2,7),true,(25093/200000)⟩,
   ⟨areaIndex (2,4,8),true,(143087/1000000)⟩, ⟨areaIndex (1,2,8),false,(320229/500000)⟩, ⟨areaIndex (0,8,9),false,(156449/250000)⟩,
   ⟨areaIndex (1,2,5),true,(72711/500000)⟩, ⟨areaIndex (0,1,4),false,(21409/31250)⟩, ⟨areaIndex (2,5,8),true,(281729/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(56417/200000)⟩, ⟨areaIndex (3,7,8),true,(19217/200000)⟩, ⟨areaIndex (7,8,9),true,(47547/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[235, 278, 8, 13, 6, 24],⟨areaIndex (1,5,8),true,(2887/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[236, 279, 9, 14, 290, 282],⟨areaIndex (4,5,8),true,(100047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[267, 0, 10, 5, 320, 24, 318],⟨areaIndex (0,1,8),true,(90149/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 15, 286, 289, 292, 6],⟨areaIndex (2,4,7),true,(35401/250000)⟩⟩,
   .regular ⟨.polynomial 48,[281, 15],⟨areaIndex (0,4,9),true,(21717/31250)⟩⟩, .regular ⟨.polynomial 49,[299, 17],⟨areaIndex (1,3,5),true,(695579/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[289, 16],⟨areaIndex (2,3,5),true,(139187/200000)⟩⟩, .regular ⟨.polynomial 31,[4, 314, 302],⟨areaIndex (0,1,4),true,(183149/500000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 304, 4],⟨areaIndex (1,2,4),true,(360069/1000000)⟩⟩, .regular ⟨.polynomial 34,[11, 303, 292],⟨areaIndex (1,2,8),true,(62293/200000)⟩⟩,
   .regular ⟨.polynomial 35,[307, 306, 11],⟨areaIndex (1,3,4),true,(62983/200000)⟩⟩, .regular ⟨.polynomial 36,[306, 10, 9],⟨areaIndex (1,4,5),true,(424007/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(424007/1000000)⟩, ⟨areaIndex (1,3,4),true,(62983/200000)⟩, ⟨areaIndex (1,2,8),true,(62293/200000)⟩,
   ⟨areaIndex (1,2,4),true,(360069/1000000)⟩, ⟨areaIndex (0,1,4),true,(183149/500000)⟩, ⟨areaIndex (2,3,5),true,(139187/200000)⟩,
   ⟨areaIndex (1,3,5),true,(695579/1000000)⟩, ⟨areaIndex (0,4,9),true,(21717/31250)⟩, ⟨areaIndex (2,4,7),true,(35401/250000)⟩,
   ⟨areaIndex (0,1,8),true,(90149/500000)⟩, ⟨areaIndex (4,5,8),true,(100047/1000000)⟩, ⟨areaIndex (1,5,8),true,(2887/12500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 4,[330, 7, 4, 65, 283],⟨areaIndex (0,1,9),true,(56679/500000)⟩⟩, .regular ⟨.polynomial 40,[4, 303, 313, 305, 249],⟨areaIndex (1,2,3),true,(9089/62500)⟩⟩,
   .regular ⟨.polynomial 11,[20, 292, 8, 22, 249],⟨areaIndex (1,5,8),true,(230969/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 310, 293, 6, 23, 4, 282],⟨areaIndex (2,3,8),true,(212039/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[302, 311, 299, 4, 24, 312, 285],⟨areaIndex (5,7,8),true,(95739/1000000)⟩⟩, .regular ⟨.polynomial 18,[309, 0, 298, 300, 10, 294, 282],⟨areaIndex (3,7,8),true,(96087/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[315, 312, 0],⟨areaIndex (1,3,8),true,(282087/1000000)⟩⟩, .regular ⟨.polynomial 46,[305, 302, 2],⟨areaIndex (2,5,8),true,(281739/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (0,1,4),false,(137017/200000)⟩⟩, .regular ⟨.polynomial 47,[7],⟨areaIndex (1,2,5),true,(9089/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[1, 317, 329, 19, 9, 292],⟨areaIndex (0,8,9),false,(625793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 318, 330, 20, 338, 14],⟨areaIndex (2,4,8),true,(143089/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(143089/1000000)⟩, ⟨areaIndex (0,8,9),false,(625793/1000000)⟩, ⟨areaIndex (1,2,5),true,(9089/62500)⟩,
   ⟨areaIndex (0,1,4),false,(137017/200000)⟩, ⟨areaIndex (2,5,8),true,(281739/1000000)⟩, ⟨areaIndex (1,3,8),true,(282087/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(96087/1000000)⟩, ⟨areaIndex (5,7,8),true,(95739/1000000)⟩, ⟨areaIndex (2,3,8),true,(212039/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(230969/1000000)⟩, ⟨areaIndex (1,2,3),true,(9089/62500)⟩, ⟨areaIndex (0,1,9),true,(56679/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[1, 35, 328, 329, 342, 14, 324],⟨areaIndex (1,2,7),true,(62733/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[293, 303, 10, 6, 3, 260],⟨areaIndex (2,5,8),false,(549761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[261, 304, 6, 10, 4, 20],⟨areaIndex (1,5,8),true,(230977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[262, 305, 7, 11, 316, 308],⟨areaIndex (4,5,8),true,(6253/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 11, 311, 314, 317, 4],⟨areaIndex (2,4,7),true,(28321/200000)⟩⟩, .regular ⟨.polynomial 49,[323, 12],⟨areaIndex (1,3,5),true,(695589/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[313, 12],⟨areaIndex (2,3,5),true,(695937/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 327, 2],⟨areaIndex (1,2,4),true,(360071/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[327, 5, 4],⟨areaIndex (1,4,5),true,(16961/40000)⟩⟩, .regular ⟨.polynomial 50,[2, 328, 311, 1, 13, 22, 300],⟨areaIndex (2,3,8),true,(212043/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[320, 329, 317, 1, 14, 330, 303],⟨areaIndex (5,7,8),true,(47871/500000)⟩⟩, .regular ⟨.polynomial 18,[327, 0, 316, 318, 4, 312, 300],⟨areaIndex (3,7,8),true,(12011/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(12011/125000)⟩, ⟨areaIndex (5,7,8),true,(47871/500000)⟩, ⟨areaIndex (2,3,8),true,(212043/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(16961/40000)⟩, ⟨areaIndex (1,2,4),true,(360071/1000000)⟩, ⟨areaIndex (2,3,5),true,(695937/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(695589/1000000)⟩, ⟨areaIndex (2,4,7),true,(28321/200000)⟩, ⟨areaIndex (4,5,8),true,(6253/62500)⟩,
   ⟨areaIndex (1,5,8),true,(230977/1000000)⟩, ⟨areaIndex (2,5,8),false,(549761/1000000)⟩, ⟨areaIndex (1,2,7),true,(62733/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 46,[322, 319, 1],⟨areaIndex (2,5,8),true,(140871/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[272, 315, 0, 3, 23, 305],⟨areaIndex (1,3,8),false,(283077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[273, 316, 1, 4, 16, 8],⟨areaIndex (1,5,8),true,(115491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[274, 317, 2, 5, 274],⟨areaIndex (2,3,8),false,(266129/500000)⟩⟩,
   .regular ⟨.polynomial 30,[323, 4],⟨areaIndex (2,3,5),true,(347969/500000)⟩⟩, .regular ⟨.polynomial 36,[336, 2, 13],⟨areaIndex (1,4,5),true,(42403/100000)⟩⟩,
   .regular ⟨.polynomial 52,[63, 320, 353, 5, 2],⟨areaIndex (0,5,8),true,(49939/500000)⟩⟩, .regular ⟨.polynomial 50,[2, 338, 321, 11, 6, 32, 310],⟨areaIndex (2,3,8),true,(53011/250000)⟩⟩,
   .regular ⟨.polynomial 45,[330, 339, 327, 2, 7, 340, 313],⟨areaIndex (5,7,8),true,(95743/1000000)⟩⟩, .regular ⟨.polynomial 53,[356, 2, 323],⟨areaIndex (0,3,5),true,(142939/500000)⟩⟩,
   .regular ⟨.polynomial 46,[332, 329, 1],⟨areaIndex (2,5,8),true,(281743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[9, 11, 341, 344, 363, 1, 4],⟨areaIndex (0,5,7),true,(125813/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(125813/1000000)⟩, ⟨areaIndex (2,5,8),true,(281743/1000000)⟩, ⟨areaIndex (0,3,5),true,(142939/500000)⟩,
   ⟨areaIndex (5,7,8),true,(95743/1000000)⟩, ⟨areaIndex (2,3,8),true,(53011/250000)⟩, ⟨areaIndex (0,5,8),true,(49939/500000)⟩,
   ⟨areaIndex (1,4,5),true,(42403/100000)⟩, ⟨areaIndex (2,3,5),true,(347969/500000)⟩, ⟨areaIndex (2,3,8),false,(266129/500000)⟩,
   ⟨areaIndex (1,5,8),true,(115491/500000)⟩, ⟨areaIndex (1,3,8),false,(283077/500000)⟩, ⟨areaIndex (2,5,8),true,(140871/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[283, 326, 1, 4, 283],⟨areaIndex (2,3,8),false,(532257/1000000)⟩⟩, .regular ⟨.polynomial 54,[1, 353, 323],⟨areaIndex (0,5,9),true,(311813/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[71, 328, 361, 3, 1],⟨areaIndex (0,5,8),true,(99879/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(99879/1000000)⟩, ⟨areaIndex (0,5,9),true,(311813/1000000)⟩, ⟨areaIndex (2,3,8),false,(532257/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(21717/31250)⟩, ⟨areaIndex (0,5,8),true,(99879/1000000)⟩, ⟨areaIndex (0,5,9),true,(311813/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmmppStage0
