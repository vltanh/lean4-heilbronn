module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(788577/1000000)), ((119863/1000000),(800329/1000000)), ((21133/200000),(602577/1000000)), ((4883/20000),(907/1000)), ((71/100),(1)), ((119863/1000000),(45073/62500))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(6874422017/7812500000)⟩, ⟨areaIndex (2,4,9),false,(71171/125000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(71171/125000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(151828516159/200000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(47039125221/62500000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (6874422017/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (71171/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (71171/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (151828516159/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (47039125221/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 7 2 3 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 5 7 0 2 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (4,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,1,9) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,2,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,5,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,8,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (3,5,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 0 8 2 3 4 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 9 2 4 7 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 7 0 3 4 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 8 2 3 5 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 8 0 2 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,2,3,4)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,2,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,4,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,4,8,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,4,5,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-1023/1000),[(0,3,4)]), ((1023/1000),[(3,4,7)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation47 : Relation := .fan (0,4,9) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 8 1 2 3 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,2,3,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   clause51_holds S hs,
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 48, 25],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 43, 25],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 49, 44],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 28, 26],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[55, 46, 54, 48, 11],⟨areaIndex (0,2,8),true,(120231/1000000)⟩⟩, .regular ⟨.polynomial 4,[55, 26, 0, 30, 2],⟨areaIndex (0,2,7),true,(1701/15625)⟩⟩,
   .regular ⟨.polynomial 5,[32, 27, 31, 28, 3],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 6,[37, 24, 34, 25, 10],⟨areaIndex (3,5,9),true,(128547/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[51, 32, 50, 34, 17],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 8,[53, 33, 51, 37, 7],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 52, 22, 60, 31, 53, 9],⟨areaIndex (2,5,8),true,(119291/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 50, 3, 5, 38, 52, 11],⟨areaIndex (0,3,7),true,(49541/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(49541/500000)⟩, ⟨areaIndex (2,5,8),true,(119291/1000000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(25661/250000)⟩, ⟨areaIndex (3,5,9),true,(128547/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1701/15625)⟩, ⟨areaIndex (0,2,8),true,(120231/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[62, 24, 36, 53, 54, 5, 8],⟨areaIndex (0,2,8),true,(901/6250)⟩⟩, .regular ⟨.polynomial 12,[48, 52, 58, 45, 67, 28, 24],⟨areaIndex (5,7,9),true,(22519/200000)⟩⟩,
   .regular ⟨.polynomial 13,[45, 53, 60, 34, 64, 29, 24],⟨areaIndex (4,7,9),true,(56431/500000)⟩⟩, .regular ⟨.polynomial 14,[68, 3, 49],⟨areaIndex (0,1,3),true,(142541/500000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 3, 58],⟨areaIndex (2,4,8),false,(644417/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 56, 37],⟨areaIndex (0,2,9),true,(18429/62500)⟩⟩,
   .regular ⟨.polynomial 17,[62, 60, 8],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 32, 31],⟨areaIndex (4,5,7),true,(72161/250000)⟩⟩,
   .regular ⟨.polynomial 19,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 19,[51],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 20,[48],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[34, 57, 11, 76, 5, 59, 50],⟨areaIndex (2,7,9),true,(114321/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(114321/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,5,7),true,(72161/250000)⟩, ⟨areaIndex (0,3,4),true,(287837/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(18429/62500)⟩, ⟨areaIndex (2,4,8),false,(644417/1000000)⟩, ⟨areaIndex (0,1,3),true,(142541/500000)⟩,
   ⟨areaIndex (4,7,9),true,(56431/500000)⟩, ⟨areaIndex (5,7,9),true,(22519/200000)⟩, ⟨areaIndex (0,2,8),true,(901/6250)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[33, 48, 66, 11, 32, 25],⟨areaIndex (2,8,9),false,(75051/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[34, 49, 67, 12, 6, 56],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[34, 2, 65, 20, 70, 54, 40],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[34, 1, 69, 71, 38, 32],⟨areaIndex (1,3,8),false,(756687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[35, 2, 70, 72, 67, 43, 13],⟨areaIndex (7,8,9),true,(47727/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 2, 62, 63, 65, 56, 48],⟨areaIndex (2,7,9),true,(5793/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 46, 19, 58, 85, 14, 84],⟨areaIndex (0,1,8),true,(118263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[10, 47, 20, 59, 68, 66],⟨areaIndex (1,5,8),true,(25203/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 48, 21, 60, 11],⟨areaIndex (2,3,8),false,(694709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[0, 6, 54, 62, 82, 78, 73],⟨areaIndex (0,5,7),true,(117899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[1, 7, 55, 63, 71, 69, 2],⟨areaIndex (1,5,7),true,(174501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 8, 56, 64, 65, 24],⟨areaIndex (2,5,7),true,(54437/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(54437/500000)⟩, ⟨areaIndex (1,5,7),true,(174501/1000000)⟩, ⟨areaIndex (0,5,7),true,(117899/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(694709/1000000)⟩, ⟨areaIndex (1,5,8),true,(25203/250000)⟩, ⟨areaIndex (0,1,8),true,(118263/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(5793/50000)⟩, ⟨areaIndex (7,8,9),true,(47727/500000)⟩, ⟨areaIndex (1,3,8),false,(756687/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩, ⟨areaIndex (2,8,9),false,(75051/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[38, 16, 0, 61, 15, 54],⟨areaIndex (3,5,7),false,(687819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[39, 17, 1, 62, 64, 54, 29],⟨areaIndex (3,7,9),true,(96749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[40, 18, 2, 63, 40],⟨areaIndex (4,5,7),false,(679703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[41, 30, 28, 63, 16, 17],⟨areaIndex (3,4,8),false,(132297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[23, 53, 61, 65, 90, 27],⟨areaIndex (0,2,7),true,(378/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[24, 54, 62, 66, 67, 30],⟨areaIndex (2,5,7),true,(117371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[25, 55, 63, 67, 19, 2],⟨areaIndex (3,4,7),false,(31983/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[18, 14, 13, 64, 98, 12, 95],⟨areaIndex (0,1,7),true,(25337/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 56, 17, 60, 79, 9],⟨areaIndex (1,5,8),true,(11743/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 57, 58, 36, 95, 94, 4],⟨areaIndex (0,2,8),true,(179453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[7, 58, 59, 37, 24, 3],⟨areaIndex (3,4,8),false,(256561/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 86, 79],⟨areaIndex (0,1,9),true,(62537/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(62537/200000)⟩, ⟨areaIndex (3,4,8),false,(256561/1000000)⟩, ⟨areaIndex (0,2,8),true,(179453/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(11743/100000)⟩, ⟨areaIndex (0,1,7),true,(25337/200000)⟩, ⟨areaIndex (3,4,7),false,(31983/125000)⟩,
   ⟨areaIndex (2,5,7),true,(117371/1000000)⟩, ⟨areaIndex (0,2,7),true,(378/3125)⟩, ⟨areaIndex (3,4,8),false,(132297/500000)⟩,
   ⟨areaIndex (4,5,7),false,(679703/1000000)⟩, ⟨areaIndex (3,7,9),true,(96749/1000000)⟩, ⟨areaIndex (3,5,7),false,(687819/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 22,[7, 36, 77],⟨areaIndex (0,2,3),true,(156521/500000)⟩⟩, .regular ⟨.polynomial 0,[58, 8, 74],⟨areaIndex (0,4,7),false,(667617/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[59, 4, 92],⟨areaIndex (2,4,8),false,(152281/250000)⟩⟩, .regular ⟨.polynomial 23,[95, 93, 25],⟨areaIndex (0,3,4),true,(144793/500000)⟩⟩,
   .regular ⟨.polynomial 24,[81, 73, 25],⟨areaIndex (2,3,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 25,[11, 23, 39],⟨areaIndex (2,5,9),true,(172913/500000)⟩⟩,
   .regular ⟨.polynomial 26,[75, 24, 25],⟨areaIndex (2,8,9),true,(152157/500000)⟩⟩, .regular ⟨.polynomial 27,[71, 28, 67],⟨areaIndex (3,5,7),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 4,[106, 77, 10, 81, 5],⟨areaIndex (0,2,7),true,(133357/1000000)⟩⟩, .regular ⟨.polynomial 28,[88, 3, 84, 83, 36],⟨areaIndex (2,4,9),true,(14539/125000)⟩⟩,
   .regular ⟨.polynomial 5,[84, 79, 83, 47, 7],⟨areaIndex (2,5,7),true,(124171/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 76, 7, 86, 36],⟨areaIndex (0,3,9),true,(183151/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(183151/1000000)⟩, ⟨areaIndex (2,5,7),true,(124171/1000000)⟩, ⟨areaIndex (2,4,9),true,(14539/125000)⟩,
   ⟨areaIndex (0,2,7),true,(133357/1000000)⟩, ⟨areaIndex (3,5,7),true,(12157/40000)⟩, ⟨areaIndex (2,8,9),true,(152157/500000)⟩,
   ⟨areaIndex (2,5,9),true,(172913/500000)⟩, ⟨areaIndex (2,3,8),true,(12157/40000)⟩, ⟨areaIndex (0,3,4),true,(144793/500000)⟩,
   ⟨areaIndex (2,4,8),false,(152281/250000)⟩, ⟨areaIndex (0,4,7),false,(667617/1000000)⟩, ⟨areaIndex (0,2,3),true,(156521/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 30,[98, 4, 94, 90, 64],⟨areaIndex (2,3,7),true,(2929/31250)⟩⟩, .regular ⟨.polynomial 6,[91, 78, 88, 79, 38],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 79, 89, 36, 39],⟨areaIndex (3,8,9),true,(123851/1000000)⟩⟩, .regular ⟨.polynomial 32,[113, 80, 11, 5, 40],⟨areaIndex (0,4,9),true,(160497/500000)⟩⟩,
   .regular ⟨.polynomial 8,[108, 88, 106, 11, 17],⟨areaIndex (0,2,8),true,(105651/500000)⟩⟩, .regular ⟨.polynomial 8,[109, 89, 107, 12, 63],⟨areaIndex (3,4,8),true,(53193/500000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 108, 78, 116, 87, 109, 16],⟨areaIndex (2,5,8),true,(126927/1000000)⟩⟩, .regular ⟨.polynomial 10,[97, 106, 5, 10, 94, 33, 67],⟨areaIndex (0,3,7),true,(122059/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[85, 3, 10, 112, 95, 110, 45],⟨areaIndex (0,8,9),true,(127833/1000000)⟩⟩, .regular ⟨.polynomial 34,[94, 0, 90, 5, 93, 108, 77],⟨areaIndex (4,7,8),true,(97533/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 91, 112, 9, 114, 95, 23],⟨areaIndex (0,2,7),true,(172657/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 95, 17, 5, 98, 62, 50],⟨areaIndex (4,8,9),true,(124663/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(124663/1000000)⟩, ⟨areaIndex (0,2,7),true,(172657/1000000)⟩, ⟨areaIndex (4,7,8),true,(97533/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(127833/1000000)⟩, ⟨areaIndex (0,3,7),true,(122059/1000000)⟩, ⟨areaIndex (2,5,8),true,(126927/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(53193/500000)⟩, ⟨areaIndex (0,2,8),true,(105651/500000)⟩, ⟨areaIndex (0,4,9),true,(160497/500000)⟩,
   ⟨areaIndex (3,8,9),true,(123851/1000000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (2,3,7),true,(2929/31250)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 37,[122, 84, 115, 93, 121, 2, 74],⟨areaIndex (0,7,8),true,(93311/1000000)⟩⟩, .regular ⟨.polynomial 13,[104, 112, 21, 43, 123, 35, 83],⟨areaIndex (4,7,9),true,(124211/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 6, 108],⟨areaIndex (0,1,3),true,(21359/62500)⟩⟩, .regular ⟨.polynomial 38,[84, 23, 52],⟨areaIndex (0,2,3),false,(897991/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[85, 5, 101],⟨areaIndex (0,4,7),false,(7699/12500)⟩⟩, .regular ⟨.polynomial 15,[86, 12, 119],⟨areaIndex (2,4,8),false,(23091/40000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 117, 48],⟨areaIndex (0,2,9),true,(381517/1000000)⟩⟩, .regular ⟨.polynomial 17,[123, 121, 13],⟨areaIndex (0,3,4),true,(146193/500000)⟩⟩,
   .regular ⟨.polynomial 40,[122, 7, 10],⟨areaIndex (0,4,7),true,(70961/250000)⟩⟩, .regular ⟨.polynomial 41,[123, 12, 9],⟨areaIndex (0,4,9),true,(43187/125000)⟩⟩,
   .regular ⟨.polynomial 42,[21, 103, 55],⟨areaIndex (2,3,8),true,(304653/1000000)⟩⟩, .regular ⟨.polynomial 43,[85, 108, 24],⟨areaIndex (4,5,7),false,(332203/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(332203/500000)⟩, ⟨areaIndex (2,3,8),true,(304653/1000000)⟩, ⟨areaIndex (0,4,9),true,(43187/125000)⟩,
   ⟨areaIndex (0,4,7),true,(70961/250000)⟩, ⟨areaIndex (0,3,4),true,(146193/500000)⟩, ⟨areaIndex (0,2,9),true,(381517/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(23091/40000)⟩, ⟨areaIndex (0,4,7),false,(7699/12500)⟩, ⟨areaIndex (0,2,3),false,(897991/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(21359/62500)⟩, ⟨areaIndex (4,7,9),true,(124211/1000000)⟩, ⟨areaIndex (0,7,8),true,(93311/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 44,[109, 105, 14],⟨areaIndex (2,4,8),true,(283533/1000000)⟩⟩, .regular ⟨.polynomial 18,[76, 15, 97],⟨areaIndex (4,5,7),true,(293177/1000000)⟩⟩,
   .support 45 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [43, 9] ⟨areaIndex (0,3,4),false,(40187/62500)⟩, .support 46 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [32, 9] ⟨areaIndex (2,4,9),true,(13259/100000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[99, 122, 20, 44, 9, 124, 115],⟨areaIndex (2,7,9),true,(61737/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[98, 114, 8, 18, 29, 116, 106],⟨areaIndex (3,7,9),true,(10251/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[99, 5, 132, 25, 99],⟨areaIndex (0,2,8),false,(126261/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[100, 6, 133, 26, 15, 68],⟨areaIndex (2,3,8),false,(82671/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[101, 7, 134, 27, 100, 93],⟨areaIndex (2,8,9),false,(147729/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[102, 8, 135, 28, 13, 124],⟨areaIndex (3,4,8),true,(10653/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[103, 9, 136, 29, 137, 120],⟨areaIndex (4,5,8),true,(51561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[104, 10, 137, 30, 13, 7],⟨areaIndex (4,8,9),true,(25021/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(25021/200000)⟩, ⟨areaIndex (4,5,8),true,(51561/500000)⟩, ⟨areaIndex (3,4,8),true,(10653/100000)⟩,
   ⟨areaIndex (2,8,9),false,(147729/250000)⟩, ⟨areaIndex (2,3,8),false,(82671/125000)⟩, ⟨areaIndex (0,2,8),false,(126261/250000)⟩,
   ⟨areaIndex (3,7,9),true,(10251/100000)⟩, ⟨areaIndex (2,7,9),true,(61737/500000)⟩, ⟨areaIndex (2,4,9),true,(13259/100000)⟩,
   ⟨areaIndex (0,3,4),false,(40187/62500)⟩, ⟨areaIndex (4,5,7),true,(293177/1000000)⟩, ⟨areaIndex (2,4,8),true,(283533/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[104, 7, 135, 25, 141, 126, 34],⟨areaIndex (3,5,7),true,(307217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[105, 8, 136, 26, 141, 14, 34],⟨areaIndex (3,7,8),true,(129037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 4, 140, 142, 137, 8, 24],⟨areaIndex (7,8,9),true,(98889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[103, 2, 64, 133, 137, 129],⟨areaIndex (2,3,7),true,(94037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[79, 116, 33, 17, 155, 25, 154],⟨areaIndex (0,1,8),true,(127809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[9, 3, 122, 1, 150, 146, 141],⟨areaIndex (0,5,7),true,(59577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[10, 4, 123, 2, 139, 137, 57],⟨areaIndex (1,5,7),true,(22623/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[105, 17, 44, 128, 82, 121],⟨areaIndex (3,5,7),false,(167617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[106, 18, 45, 129, 131, 121, 42],⟨areaIndex (3,7,9),true,(108421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[107, 10, 38, 20, 132, 122, 43],⟨areaIndex (3,8,9),true,(8751/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[28, 36, 127, 131, 132, 39],⟨areaIndex (2,5,7),true,(33063/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[29, 37, 128, 132, 84, 60],⟨areaIndex (3,4,7),false,(248739/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(248739/1000000)⟩, ⟨areaIndex (2,5,7),true,(33063/250000)⟩, ⟨areaIndex (3,8,9),true,(8751/62500)⟩,
   ⟨areaIndex (3,7,9),true,(108421/1000000)⟩, ⟨areaIndex (3,5,7),false,(167617/250000)⟩, ⟨areaIndex (1,5,7),true,(22623/125000)⟩,
   ⟨areaIndex (0,5,7),true,(59577/500000)⟩, ⟨areaIndex (0,1,8),true,(127809/1000000)⟩, ⟨areaIndex (2,3,7),true,(94037/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(98889/1000000)⟩, ⟨areaIndex (3,7,8),true,(129037/1000000)⟩, ⟨areaIndex (3,5,7),true,(307217/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[15, 9, 19, 129, 163, 7, 60],⟨areaIndex (0,1,7),true,(2107/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 121, 11, 125, 144, 6],⟨areaIndex (1,5,8),true,(15171/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[26, 122, 40, 15, 88, 2],⟨areaIndex (3,4,8),false,(254281/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 150, 143],⟨areaIndex (0,1,9),true,(20053/62500)⟩⟩,
   .regular ⟨.polynomial 23,[156, 154, 18],⟨areaIndex (0,3,4),true,(29253/100000)⟩⟩, .regular ⟨.polynomial 47,[155, 44, 17],⟨areaIndex (0,4,9),true,(172969/500000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 135, 16],⟨areaIndex (2,3,8),true,(158037/500000)⟩⟩, .regular ⟨.polynomial 2,[117, 140, 8],⟨areaIndex (4,5,7),false,(26253/40000)⟩⟩,
   .regular ⟨.polynomial 26,[137, 27, 17],⟨areaIndex (2,8,9),true,(315363/1000000)⟩⟩, .regular ⟨.polynomial 27,[133, 19, 129],⟨areaIndex (3,5,7),true,(315037/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[156, 0, 152, 148, 122],⟨areaIndex (2,3,7),true,(23693/250000)⟩⟩, .regular ⟨.polynomial 48,[6, 34, 161, 150, 128],⟨areaIndex (3,4,8),true,(6661/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(6661/62500)⟩, ⟨areaIndex (2,3,7),true,(23693/250000)⟩, ⟨areaIndex (3,5,7),true,(315037/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(315363/1000000)⟩, ⟨areaIndex (4,5,7),false,(26253/40000)⟩, ⟨areaIndex (2,3,8),true,(158037/500000)⟩,
   ⟨areaIndex (0,4,9),true,(172969/500000)⟩, ⟨areaIndex (0,3,4),true,(29253/100000)⟩, ⟨areaIndex (0,1,9),true,(20053/62500)⟩,
   ⟨areaIndex (3,4,8),false,(254281/1000000)⟩, ⟨areaIndex (1,5,8),true,(15171/125000)⟩, ⟨areaIndex (0,1,7),true,(2107/15625)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 49,[35, 137, 32, 0, 97],⟨areaIndex (4,8,9),true,(132351/1000000)⟩⟩, .regular ⟨.polynomial 8,[165, 36, 163, 6, 10],⟨areaIndex (0,2,8),true,(109649/500000)⟩⟩,
   .regular ⟨.polynomial 8,[166, 37, 164, 7, 31],⟨areaIndex (3,4,8),true,(110413/1000000)⟩⟩, .regular ⟨.polynomial 9,[16, 165, 135, 173, 144, 166, 46],⟨areaIndex (2,5,8),true,(138801/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[154, 163, 62, 53, 151, 22, 124],⟨areaIndex (0,3,7),true,(1063/8000)⟩⟩, .regular ⟨.polynomial 33,[142, 3, 37, 169, 152, 167, 102],⟨areaIndex (0,8,9),true,(135211/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[151, 0, 147, 12, 41, 165, 134],⟨areaIndex (4,7,8),true,(102471/1000000)⟩⟩, .regular ⟨.polynomial 35,[14, 148, 169, 8, 171, 152, 16],⟨areaIndex (0,2,7),true,(10979/62500)⟩⟩,
   .regular ⟨.polynomial 13,[159, 167, 15, 39, 178, 23, 52],⟨areaIndex (4,7,9),true,(136279/1000000)⟩⟩, .regular ⟨.polynomial 14,[20, 4, 163],⟨areaIndex (0,1,3),true,(360723/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[139, 17, 107],⟨areaIndex (0,2,3),false,(895047/1000000)⟩⟩, .regular ⟨.polynomial 39,[140, 3, 156],⟨areaIndex (0,4,7),false,(612913/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(612913/1000000)⟩, ⟨areaIndex (0,2,3),false,(895047/1000000)⟩, ⟨areaIndex (0,1,3),true,(360723/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(136279/1000000)⟩, ⟨areaIndex (0,2,7),true,(10979/62500)⟩, ⟨areaIndex (4,7,8),true,(102471/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(135211/1000000)⟩, ⟨areaIndex (0,3,7),true,(1063/8000)⟩, ⟨areaIndex (2,5,8),true,(138801/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(110413/1000000)⟩, ⟨areaIndex (0,2,8),true,(109649/500000)⟩, ⟨areaIndex (4,8,9),true,(132351/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[141, 10, 174],⟨areaIndex (2,4,8),false,(569279/1000000)⟩⟩, .regular ⟨.polynomial 16,[5, 172, 44],⟨areaIndex (0,2,9),true,(196069/500000)⟩⟩,
   .regular ⟨.polynomial 17,[178, 176, 11],⟨areaIndex (0,3,4),true,(296413/1000000)⟩⟩, .regular ⟨.polynomial 41,[177, 9, 14],⟨areaIndex (0,4,9),true,(180281/500000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 157, 38],⟨areaIndex (2,3,8),true,(316809/1000000)⟩⟩, .regular ⟨.polynomial 44,[162, 158, 10],⟨areaIndex (2,4,8),true,(288471/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 11, 150],⟨areaIndex (4,5,7),true,(298593/1000000)⟩⟩, .support 45 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [31, 7] ⟨areaIndex (0,3,4),false,(620503/1000000)⟩,
   .support 46 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [23, 7] ⟨areaIndex (2,4,9),true,(139869/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[152, 175, 16, 32, 7, 177, 168],⟨areaIndex (2,7,9),true,(31149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[151, 4, 184, 20, 151],⟨areaIndex (0,2,8),false,(250053/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[152, 5, 185, 21, 12, 120],⟨areaIndex (2,3,8),false,(654097/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(654097/1000000)⟩, ⟨areaIndex (0,2,8),false,(250053/500000)⟩, ⟨areaIndex (2,7,9),true,(31149/250000)⟩,
   ⟨areaIndex (2,4,9),true,(139869/1000000)⟩, ⟨areaIndex (0,3,4),false,(620503/1000000)⟩, ⟨areaIndex (4,5,7),true,(298593/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(288471/1000000)⟩, ⟨areaIndex (2,3,8),true,(316809/1000000)⟩, ⟨areaIndex (0,4,9),true,(180281/500000)⟩,
   ⟨areaIndex (0,3,4),true,(296413/1000000)⟩, ⟨areaIndex (0,2,9),true,(196069/500000)⟩, ⟨areaIndex (2,4,8),false,(569279/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[153, 6, 186, 22, 152, 145],⟨areaIndex (2,8,9),false,(117957/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[154, 7, 187, 23, 188, 171],⟨areaIndex (4,5,8),true,(103643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[155, 8, 188, 24, 10, 5],⟨areaIndex (4,8,9),true,(66369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[155, 5, 186, 19, 191, 10, 41],⟨areaIndex (3,7,8),true,(33723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 25, 190, 192, 187, 43, 19],⟨areaIndex (7,8,9),true,(101797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[128, 165, 25, 12, 204, 19, 203],⟨areaIndex (0,1,8),true,(13397/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[6, 2, 171, 31, 199, 195, 190],⟨areaIndex (0,5,7),true,(23889/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[7, 3, 172, 32, 188, 186, 41],⟨areaIndex (1,5,7),true,(1141/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[154, 13, 45, 177, 131, 170],⟨areaIndex (3,5,7),false,(661301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[155, 7, 29, 15, 180, 170, 91],⟨areaIndex (3,8,9),true,(28167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[21, 27, 175, 179, 180, 30],⟨areaIndex (2,5,7),true,(2721/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[22, 28, 176, 180, 132, 44],⟨areaIndex (3,4,7),false,(123781/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(123781/500000)⟩, ⟨areaIndex (2,5,7),true,(2721/20000)⟩, ⟨areaIndex (3,8,9),true,(28167/200000)⟩,
   ⟨areaIndex (3,5,7),false,(661301/1000000)⟩, ⟨areaIndex (1,5,7),true,(1141/6250)⟩, ⟨areaIndex (0,5,7),true,(23889/200000)⟩,
   ⟨areaIndex (0,1,8),true,(13397/100000)⟩, ⟨areaIndex (7,8,9),true,(101797/1000000)⟩, ⟨areaIndex (3,7,8),true,(33723/250000)⟩,
   ⟨areaIndex (4,8,9),true,(66369/500000)⟩, ⟨areaIndex (4,5,8),true,(103643/1000000)⟩, ⟨areaIndex (2,8,9),false,(117957/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[11, 7, 14, 177, 211, 6, 44],⟨areaIndex (0,1,7),true,(137583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 169, 9, 173, 27, 211, 0],⟨areaIndex (0,1,8),true,(3423/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 170, 10, 174, 193, 6],⟨areaIndex (1,5,8),true,(15409/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[43, 171, 32, 13, 137, 3],⟨areaIndex (3,4,8),false,(253413/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 199, 192],⟨areaIndex (0,1,9),true,(323583/1000000)⟩⟩, .regular ⟨.polynomial 47,[203, 35, 14],⟨areaIndex (0,4,9),true,(360949/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[43, 183, 14],⟨areaIndex (2,3,8),true,(40333/125000)⟩⟩, .regular ⟨.polynomial 26,[184, 21, 14],⟨areaIndex (2,8,9),true,(319393/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[180, 16, 176],⟨areaIndex (3,5,7),true,(80223/250000)⟩⟩, .regular ⟨.polynomial 30,[203, 0, 199, 195, 169],⟨areaIndex (2,3,7),true,(95321/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[216, 183, 31, 25, 172],⟨areaIndex (2,3,4),true,(30109/250000)⟩⟩, .regular ⟨.polynomial 49,[29, 184, 26, 44, 144],⟨areaIndex (4,8,9),true,(138141/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(138141/1000000)⟩, ⟨areaIndex (2,3,4),true,(30109/250000)⟩, ⟨areaIndex (2,3,7),true,(95321/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(80223/250000)⟩, ⟨areaIndex (2,8,9),true,(319393/1000000)⟩, ⟨areaIndex (2,3,8),true,(40333/125000)⟩,
   ⟨areaIndex (0,4,9),true,(360949/1000000)⟩, ⟨areaIndex (0,1,9),true,(323583/1000000)⟩, ⟨areaIndex (3,4,8),false,(253413/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(15409/125000)⟩, ⟨areaIndex (0,1,8),true,(3423/25000)⟩, ⟨areaIndex (0,1,7),true,(137583/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 8,[212, 30, 210, 5, 8],⟨areaIndex (0,2,8),true,(5607/25000)⟩⟩, .regular ⟨.polynomial 8,[213, 31, 211, 6, 26],⟨areaIndex (3,4,8),true,(113647/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 212, 182, 220, 191, 213, 38],⟨areaIndex (2,5,8),true,(70029/500000)⟩⟩, .regular ⟨.polynomial 10,[201, 210, 109, 43, 198, 20, 171],⟨areaIndex (0,3,7),true,(133723/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[189, 3, 31, 216, 199, 214, 149],⟨areaIndex (0,8,9),true,(138937/1000000)⟩⟩, .regular ⟨.polynomial 34,[198, 0, 194, 11, 35, 212, 181],⟨areaIndex (4,7,8),true,(26411/250000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 195, 216, 8, 218, 199, 14],⟨areaIndex (0,2,7),true,(44473/250000)⟩⟩, .regular ⟨.polynomial 37,[225, 187, 218, 196, 224, 1, 177],⟨areaIndex (0,7,8),true,(94167/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[214, 188, 211, 197, 213, 28, 155],⟨areaIndex (1,7,8),true,(47263/500000)⟩⟩, .regular ⟨.polynomial 13,[10, 216, 42, 35, 227, 72, 46],⟨areaIndex (4,7,9),true,(137843/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 6, 212],⟨areaIndex (0,1,3),true,(182153/500000)⟩⟩, .regular ⟨.polynomial 38,[188, 44, 156],⟨areaIndex (0,2,3),false,(222791/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(222791/250000)⟩, ⟨areaIndex (0,1,3),true,(182153/500000)⟩, ⟨areaIndex (4,7,9),true,(137843/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(47263/500000)⟩, ⟨areaIndex (0,7,8),true,(94167/1000000)⟩, ⟨areaIndex (0,2,7),true,(44473/250000)⟩,
   ⟨areaIndex (4,7,8),true,(26411/250000)⟩, ⟨areaIndex (0,8,9),true,(138937/1000000)⟩, ⟨areaIndex (0,3,7),true,(133723/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(70029/500000)⟩, ⟨areaIndex (3,4,8),true,(113647/1000000)⟩, ⟨areaIndex (0,2,8),true,(5607/25000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[189, 5, 205],⟨areaIndex (0,4,7),false,(122137/200000)⟩⟩, .regular ⟨.polynomial 15,[190, 12, 223],⟨areaIndex (2,4,8),false,(564297/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 221, 40],⟨areaIndex (0,2,9),true,(12359/31250)⟩⟩, .regular ⟨.polynomial 17,[227, 225, 13],⟨areaIndex (0,3,4),true,(299647/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[226, 11, 16],⟨areaIndex (0,4,9),true,(185039/500000)⟩⟩, .regular ⟨.polynomial 42,[19, 206, 37],⟨areaIndex (2,3,8),true,(323213/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[211, 207, 12],⟨areaIndex (2,4,8),true,(72911/250000)⟩⟩, .regular ⟨.polynomial 18,[41, 13, 199],⟨areaIndex (4,5,7),true,(302287/1000000)⟩⟩,
   .support 45 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [32, 7] ⟨areaIndex (0,3,4),false,(61423/100000)⟩, .support 46 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [25, 7] ⟨areaIndex (2,4,9),true,(35803/250000)⟩,
   .regular ⟨.polynomial 20,[23],⟨areaIndex (2,4,5),false,(219891/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[202, 225, 19, 34, 8, 227, 218],⟨areaIndex (2,7,9),true,(2499/20000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(2499/20000)⟩, ⟨areaIndex (2,4,5),false,(219891/250000)⟩, ⟨areaIndex (2,4,9),true,(35803/250000)⟩,
   ⟨areaIndex (0,3,4),false,(61423/100000)⟩, ⟨areaIndex (4,5,7),true,(302287/1000000)⟩, ⟨areaIndex (2,4,8),true,(72911/250000)⟩,
   ⟨areaIndex (2,3,8),true,(323213/1000000)⟩, ⟨areaIndex (0,4,9),true,(185039/500000)⟩, ⟨areaIndex (0,3,4),true,(299647/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(12359/31250)⟩, ⟨areaIndex (2,4,8),false,(564297/1000000)⟩, ⟨areaIndex (0,4,7),false,(122137/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[201, 5, 234, 23, 201],⟨areaIndex (0,2,8),false,(496933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[202, 6, 235, 24, 13, 170],⟨areaIndex (2,3,8),false,(648283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[203, 7, 236, 25, 202, 195],⟨areaIndex (2,8,9),false,(589081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[204, 8, 237, 26, 238, 221],⟨areaIndex (4,5,8),true,(51989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[204, 4, 235, 21, 240, 10, 42],⟨areaIndex (3,7,8),true,(136111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 27, 239, 241, 236, 92, 19],⟨areaIndex (7,8,9),true,(25531/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[4, 1, 219, 32, 247, 243, 238],⟨areaIndex (0,5,7),true,(59841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[5, 2, 220, 33, 236, 234, 40],⟨areaIndex (1,5,7),true,(45917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 12, 45, 225, 179, 218],⟨areaIndex (3,5,7),false,(656421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 13, 46, 226, 228, 218, 139],⟨areaIndex (3,7,9),true,(13557/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 14, 47, 227, 11],⟨areaIndex (4,5,7),false,(325257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[12, 7, 32, 16, 230, 220, 141],⟨areaIndex (3,8,9),true,(4421/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(4421/31250)⟩, ⟨areaIndex (4,5,7),false,(325257/500000)⟩, ⟨areaIndex (3,7,9),true,(13557/125000)⟩,
   ⟨areaIndex (3,5,7),false,(656421/1000000)⟩, ⟨areaIndex (1,5,7),true,(45917/250000)⟩, ⟨areaIndex (0,5,7),true,(59841/500000)⟩,
   ⟨areaIndex (7,8,9),true,(25531/250000)⟩, ⟨areaIndex (3,7,8),true,(136111/1000000)⟩, ⟨areaIndex (4,5,8),true,(51989/500000)⟩,
   ⟨areaIndex (2,8,9),false,(589081/1000000)⟩, ⟨areaIndex (2,3,8),false,(648283/1000000)⟩, ⟨areaIndex (0,2,8),false,(496933/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[22, 30, 225, 229, 230, 33],⟨areaIndex (2,5,7),true,(68729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[23, 31, 226, 230, 182, 45],⟨areaIndex (3,4,7),false,(246903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[11, 8, 14, 227, 261, 48, 45],⟨areaIndex (0,1,7),true,(69359/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 219, 10, 223, 28, 261, 0],⟨areaIndex (0,1,8),true,(27583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 220, 34, 12, 186, 2],⟨areaIndex (3,4,8),false,(31601/125000)⟩⟩, .regular ⟨.polynomial 51,[33, 230],⟨areaIndex (0,2,4),true,(694017/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[33, 222],⟨areaIndex (1,3,5),true,(86797/125000)⟩⟩, .regular ⟨.polynomial 21,[4, 250, 243],⟨areaIndex (0,1,9),true,(162359/500000)⟩⟩,
   .regular ⟨.polynomial 24,[46, 233, 15],⟨areaIndex (2,3,8),true,(20277/62500)⟩⟩, .regular ⟨.polynomial 26,[234, 21, 15],⟨areaIndex (2,8,9),true,(160037/500000)⟩⟩,
   .regular ⟨.polynomial 27,[230, 17, 226],⟨areaIndex (3,5,7),true,(322111/1000000)⟩⟩, .regular ⟨.polynomial 30,[253, 0, 249, 245, 219],⟨areaIndex (2,3,7),true,(23859/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(23859/250000)⟩, ⟨areaIndex (3,5,7),true,(322111/1000000)⟩, ⟨areaIndex (2,8,9),true,(160037/500000)⟩,
   ⟨areaIndex (2,3,8),true,(20277/62500)⟩, ⟨areaIndex (0,1,9),true,(162359/500000)⟩, ⟨areaIndex (1,3,5),true,(86797/125000)⟩,
   ⟨areaIndex (0,2,4),true,(694017/1000000)⟩, ⟨areaIndex (3,4,8),false,(31601/125000)⟩, ⟨areaIndex (0,1,8),true,(27583/200000)⟩,
   ⟨areaIndex (0,1,7),true,(69359/500000)⟩, ⟨areaIndex (3,4,7),false,(246903/1000000)⟩, ⟨areaIndex (2,5,7),true,(68729/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 32,[6, 233, 32, 26, 222],⟨areaIndex (2,3,4),true,(12209/100000)⟩⟩, .regular ⟨.polynomial 49,[30, 234, 27, 47, 194],⟨areaIndex (4,8,9),true,(5673/40000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 230, 18, 234, 17],⟨areaIndex (1,5,8),true,(62199/500000)⟩⟩, .regular ⟨.polynomial 8,[263, 32, 261, 6, 10],⟨areaIndex (0,2,8),true,(113317/500000)⟩⟩,
   .regular ⟨.polynomial 8,[264, 33, 262, 7, 27],⟨areaIndex (3,4,8),true,(115297/1000000)⟩⟩, .regular ⟨.polynomial 9,[16, 263, 233, 11, 242, 264, 40],⟨areaIndex (2,5,8),true,(70393/500000)⟩⟩,
   .regular ⟨.polynomial 10,[252, 261, 160, 47, 249, 23, 222],⟨areaIndex (0,3,7),true,(67177/500000)⟩⟩, .regular ⟨.polynomial 33,[240, 3, 33, 267, 250, 265, 200],⟨areaIndex (0,8,9),true,(35167/250000)⟩⟩,
   .regular ⟨.polynomial 34,[249, 0, 245, 39, 37, 263, 232],⟨areaIndex (4,7,8),true,(26881/250000)⟩⟩, .regular ⟨.polynomial 35,[41, 246, 267, 9, 269, 250, 16],⟨areaIndex (0,2,7),true,(3591/20000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 238, 269, 247, 275, 1, 35],⟨areaIndex (0,7,8),true,(94583/1000000)⟩⟩, .regular ⟨.polynomial 50,[265, 239, 16, 248, 264, 30, 206],⟨areaIndex (1,7,8),true,(9469/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(9469/100000)⟩, ⟨areaIndex (0,7,8),true,(94583/1000000)⟩, ⟨areaIndex (0,2,7),true,(3591/20000)⟩,
   ⟨areaIndex (4,7,8),true,(26881/250000)⟩, ⟨areaIndex (0,8,9),true,(35167/250000)⟩, ⟨areaIndex (0,3,7),true,(67177/500000)⟩,
   ⟨areaIndex (2,5,8),true,(70393/500000)⟩, ⟨areaIndex (3,4,8),true,(115297/1000000)⟩, ⟨areaIndex (0,2,8),true,(113317/500000)⟩,
   ⟨areaIndex (1,5,8),true,(62199/500000)⟩, ⟨areaIndex (4,8,9),true,(5673/40000)⟩, ⟨areaIndex (2,3,4),true,(12209/100000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 13,[11, 267, 44, 36, 18, 26, 48],⟨areaIndex (4,7,9),true,(139217/1000000)⟩⟩, .regular ⟨.polynomial 14,[22, 6, 263],⟨areaIndex (0,1,3),true,(45759/125000)⟩⟩,
   .regular ⟨.polynomial 38,[239, 46, 207],⟨areaIndex (0,2,3),false,(88793/100000)⟩⟩, .regular ⟨.polynomial 39,[240, 5, 256],⟨areaIndex (0,4,7),false,(609027/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[241, 12, 274],⟨areaIndex (2,4,8),false,(561943/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 272, 41],⟨areaIndex (0,2,9),true,(159/400)⟩⟩,
   .regular ⟨.polynomial 17,[278, 276, 13],⟨areaIndex (0,3,4),true,(301297/1000000)⟩⟩, .regular ⟨.polynomial 41,[277, 11, 17],⟨areaIndex (0,4,9),true,(375493/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 257, 39],⟨areaIndex (2,3,8),true,(324547/1000000)⟩⟩, .regular ⟨.polynomial 44,[262, 258, 12],⟨areaIndex (2,4,8),true,(73381/250000)⟩⟩,
   .regular ⟨.polynomial 18,[42, 13, 250],⟨areaIndex (4,5,7),true,(152251/500000)⟩⟩, .support 45 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [33, 7] ⟨areaIndex (0,3,4),false,(610141/1000000)⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(610141/1000000)⟩, ⟨areaIndex (4,5,7),true,(152251/500000)⟩, ⟨areaIndex (2,4,8),true,(73381/250000)⟩,
   ⟨areaIndex (2,3,8),true,(324547/1000000)⟩, ⟨areaIndex (0,4,9),true,(375493/1000000)⟩, ⟨areaIndex (0,3,4),true,(301297/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(159/400)⟩, ⟨areaIndex (2,4,8),false,(561943/1000000)⟩, ⟨areaIndex (0,4,7),false,(609027/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(88793/100000)⟩, ⟨areaIndex (0,1,3),true,(45759/125000)⟩, ⟨areaIndex (4,7,9),true,(139217/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.support 46 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [26, 7] ⟨areaIndex (2,4,9),true,(72127/500000)⟩, .regular ⟨.polynomial 20,[24],⟨areaIndex (2,4,5),false,(87791/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[253, 276, 19, 35, 8, 278, 269],⟨areaIndex (2,7,9),true,(62581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[252, 5, 285, 23, 252],⟨areaIndex (0,2,8),false,(495053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[253, 6, 286, 24, 13, 221],⟨areaIndex (2,3,8),false,(644659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[254, 7, 287, 25, 253, 246],⟨areaIndex (2,8,9),false,(147187/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[255, 8, 288, 26, 289, 272],⟨areaIndex (4,5,8),true,(6511/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[255, 4, 286, 21, 291, 10, 43],⟨areaIndex (3,7,8),true,(136569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 27, 290, 292, 287, 46, 19],⟨areaIndex (7,8,9),true,(64/625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[4, 1, 270, 33, 298, 294, 289],⟨areaIndex (0,5,7),true,(14979/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[5, 2, 271, 34, 287, 39, 31],⟨areaIndex (1,5,7),true,(46101/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 12, 46, 276, 230, 269],⟨areaIndex (3,5,7),false,(130869/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(130869/200000)⟩, ⟨areaIndex (1,5,7),true,(46101/250000)⟩, ⟨areaIndex (0,5,7),true,(14979/125000)⟩,
   ⟨areaIndex (7,8,9),true,(64/625)⟩, ⟨areaIndex (3,7,8),true,(136569/1000000)⟩, ⟨areaIndex (4,5,8),true,(6511/62500)⟩,
   ⟨areaIndex (2,8,9),false,(147187/250000)⟩, ⟨areaIndex (2,3,8),false,(644659/1000000)⟩, ⟨areaIndex (0,2,8),false,(495053/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(62581/500000)⟩, ⟨areaIndex (2,4,5),false,(87791/100000)⟩, ⟨areaIndex (2,4,9),true,(72127/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 13, 47, 277, 279, 269, 190],⟨areaIndex (3,7,9),true,(21697/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 14, 48, 278, 11],⟨areaIndex (4,5,7),false,(161863/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[12, 7, 32, 16, 281, 271, 192],⟨areaIndex (3,8,9),true,(35469/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[22, 30, 276, 280, 281, 33],⟨areaIndex (2,5,7),true,(69077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[23, 31, 277, 281, 233, 47],⟨areaIndex (3,4,7),false,(49311/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[11, 8, 14, 278, 312, 49, 45],⟨areaIndex (0,1,7),true,(139151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 270, 10, 274, 28, 312, 0],⟨areaIndex (0,1,8),true,(13837/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 271, 34, 12, 237, 2],⟨areaIndex (3,4,8),false,(126241/500000)⟩⟩,
   .regular ⟨.polynomial 51,[33, 281],⟨areaIndex (0,2,4),true,(694433/1000000)⟩⟩, .regular ⟨.polynomial 52,[33, 273],⟨areaIndex (1,3,5),true,(34727/50000)⟩⟩,
   .regular ⟨.polynomial 24,[46, 283, 14],⟨areaIndex (2,3,8),true,(65001/200000)⟩⟩, .regular ⟨.polynomial 26,[284, 20, 14],⟨areaIndex (2,8,9),true,(160281/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(160281/500000)⟩, ⟨areaIndex (2,3,8),true,(65001/200000)⟩, ⟨areaIndex (1,3,5),true,(34727/50000)⟩,
   ⟨areaIndex (0,2,4),true,(694433/1000000)⟩, ⟨areaIndex (3,4,8),false,(126241/500000)⟩, ⟨areaIndex (0,1,8),true,(13837/100000)⟩,
   ⟨areaIndex (0,1,7),true,(139151/1000000)⟩, ⟨areaIndex (3,4,7),false,(49311/200000)⟩, ⟨areaIndex (2,5,7),true,(69077/500000)⟩,
   ⟨areaIndex (3,8,9),true,(35469/250000)⟩, ⟨areaIndex (4,5,7),false,(161863/250000)⟩, ⟨areaIndex (3,7,9),true,(21697/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 27,[280, 16, 276],⟨areaIndex (3,5,7),true,(322569/1000000)⟩⟩, .regular ⟨.polynomial 30,[303, 0, 299, 295, 269],⟨areaIndex (2,3,7),true,(95479/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 283, 31, 25, 272],⟨areaIndex (2,3,4),true,(122759/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 279, 16, 283, 15],⟨areaIndex (1,5,8),true,(124921/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[312, 30, 310, 5, 8],⟨areaIndex (0,2,8),true,(22783/100000)⟩⟩, .regular ⟨.polynomial 8,[313, 31, 311, 6, 25],⟨areaIndex (3,4,8),true,(29049/250000)⟩⟩,
   .regular ⟨.polynomial 54,[312, 6, 46, 32, 26],⟨areaIndex (4,8,9),true,(17953/125000)⟩⟩, .regular ⟨.polynomial 9,[15, 313, 283, 10, 292, 314, 39],⟨areaIndex (2,5,8),true,(141339/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[302, 311, 210, 46, 299, 22, 272],⟨areaIndex (0,3,7),true,(6741/50000)⟩⟩, .regular ⟨.polynomial 33,[290, 4, 32, 317, 300, 315, 250],⟨areaIndex (0,8,9),true,(141349/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[299, 0, 295, 38, 36, 313, 282],⟨areaIndex (4,7,8),true,(108593/1000000)⟩⟩, .regular ⟨.polynomial 35,[40, 296, 317, 9, 319, 300, 15],⟨areaIndex (0,2,7),true,(36081/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(36081/200000)⟩, ⟨areaIndex (4,7,8),true,(108593/1000000)⟩, ⟨areaIndex (0,8,9),true,(141349/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(6741/50000)⟩, ⟨areaIndex (2,5,8),true,(141339/1000000)⟩, ⟨areaIndex (4,8,9),true,(17953/125000)⟩,
   ⟨areaIndex (3,4,8),true,(29049/250000)⟩, ⟨areaIndex (0,2,8),true,(22783/100000)⟩, ⟨areaIndex (1,5,8),true,(124921/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(122759/1000000)⟩, ⟨areaIndex (2,3,7),true,(95479/1000000)⟩, ⟨areaIndex (3,5,7),true,(322569/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[15, 288, 319, 297, 325, 1, 34],⟨areaIndex (0,7,8),true,(94919/1000000)⟩⟩, .regular ⟨.polynomial 50,[315, 289, 15, 298, 314, 29, 256],⟨areaIndex (1,7,8),true,(47377/500000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 317, 43, 35, 17, 25, 47],⟨areaIndex (4,7,9),true,(35043/250000)⟩⟩, .regular ⟨.polynomial 14,[21, 6, 313],⟨areaIndex (0,1,3),true,(366971/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[289, 45, 257],⟨areaIndex (0,2,3),false,(22157/25000)⟩⟩, .regular ⟨.polynomial 39,[290, 5, 306],⟨areaIndex (0,4,7),false,(152043/250000)⟩⟩,
   .regular ⟨.polynomial 15,[291, 13, 324],⟨areaIndex (2,4,8),false,(560747/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 322, 40],⟨areaIndex (0,2,9),true,(398567/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[328, 326, 14],⟨areaIndex (0,3,4),true,(75549/250000)⟩⟩, .regular ⟨.polynomial 41,[327, 11, 14],⟨areaIndex (0,4,9),true,(377973/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 307, 38],⟨areaIndex (2,3,8),true,(40631/125000)⟩⟩, .regular ⟨.polynomial 44,[312, 308, 12],⟨areaIndex (2,4,8),true,(294593/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(294593/1000000)⟩, ⟨areaIndex (2,3,8),true,(40631/125000)⟩, ⟨areaIndex (0,4,9),true,(377973/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(75549/250000)⟩, ⟨areaIndex (0,2,9),true,(398567/1000000)⟩, ⟨areaIndex (2,4,8),false,(560747/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(152043/250000)⟩, ⟨areaIndex (0,2,3),false,(22157/25000)⟩, ⟨areaIndex (0,1,3),true,(366971/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(35043/250000)⟩, ⟨areaIndex (1,7,8),true,(47377/500000)⟩, ⟨areaIndex (0,7,8),true,(94919/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 18,[41, 13, 300],⟨areaIndex (4,5,7),true,(305769/1000000)⟩⟩, .support 45 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [32, 7] ⟨areaIndex (0,3,4),false,(24321/40000)⟩,
   .support 46 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [26, 7] ⟨areaIndex (2,4,9),true,(144849/1000000)⟩, .regular ⟨.polynomial 20,[24],⟨areaIndex (2,4,5),false,(877241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[303, 326, 19, 34, 8, 328, 319],⟨areaIndex (2,7,9),true,(5011/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[302, 5, 335, 24, 302],⟨areaIndex (0,2,8),false,(15437/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[303, 6, 336, 25, 13, 271],⟨areaIndex (2,3,8),false,(32141/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[304, 7, 337, 26, 338, 321],⟨areaIndex (4,5,8),true,(104289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[304, 3, 335, 20, 340, 9, 41],⟨areaIndex (3,7,8),true,(136801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[7, 27, 339, 341, 336, 44, 18],⟨areaIndex (7,8,9),true,(102583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[3, 1, 319, 32, 353, 18, 39],⟨areaIndex (0,1,7),true,(223/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[4, 2, 320, 33, 348, 344, 339],⟨areaIndex (0,5,7),true,(119909/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(119909/1000000)⟩, ⟨areaIndex (0,1,7),true,(223/1600)⟩, ⟨areaIndex (7,8,9),true,(102583/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(136801/1000000)⟩, ⟨areaIndex (4,5,8),true,(104289/1000000)⟩, ⟨areaIndex (2,3,8),false,(32141/50000)⟩,
   ⟨areaIndex (0,2,8),false,(15437/31250)⟩, ⟨areaIndex (2,7,9),true,(5011/40000)⟩, ⟨areaIndex (2,4,5),false,(877241/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(144849/1000000)⟩, ⟨areaIndex (0,3,4),false,(24321/40000)⟩, ⟨areaIndex (4,5,7),true,(305769/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[5, 3, 321, 34, 337, 38, 32],⟨areaIndex (1,5,7),true,(184769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 12, 45, 326, 280, 319],⟨areaIndex (3,5,7),false,(653359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 13, 46, 327, 329, 319, 240],⟨areaIndex (3,7,9),true,(108497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 14, 47, 328, 11],⟨areaIndex (4,5,7),false,(646087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[12, 8, 32, 16, 331, 321, 242],⟨areaIndex (3,8,9),true,(142091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[22, 30, 326, 330, 331, 33],⟨areaIndex (2,5,7),true,(138541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[23, 31, 327, 331, 283, 46],⟨areaIndex (3,4,7),false,(123187/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 319, 10, 323, 27, 361, 8],⟨areaIndex (0,1,8),true,(69299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 320, 33, 12, 286, 1],⟨areaIndex (3,4,8),false,(252329/1000000)⟩⟩, .regular ⟨.polynomial 51,[32, 330],⟨areaIndex (0,2,4),true,(694769/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[32, 322],⟨areaIndex (1,3,5),true,(173651/250000)⟩⟩, .regular ⟨.polynomial 24,[45, 332, 14],⟨areaIndex (2,3,8),true,(2033/6250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(2033/6250)⟩, ⟨areaIndex (1,3,5),true,(173651/250000)⟩, ⟨areaIndex (0,2,4),true,(694769/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(252329/1000000)⟩, ⟨areaIndex (0,1,8),true,(69299/500000)⟩, ⟨areaIndex (3,4,7),false,(123187/500000)⟩,
   ⟨areaIndex (2,5,7),true,(138541/1000000)⟩, ⟨areaIndex (3,8,9),true,(142091/1000000)⟩, ⟨areaIndex (4,5,7),false,(646087/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(108497/1000000)⟩, ⟨areaIndex (3,5,7),false,(653359/1000000)⟩, ⟨areaIndex (1,5,7),true,(184769/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[333, 19, 14],⟨areaIndex (2,8,9),true,(160429/500000)⟩⟩, .regular ⟨.polynomial 27,[329, 16, 325],⟨areaIndex (3,5,7),true,(322801/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[352, 0, 348, 344, 318],⟨areaIndex (2,3,7),true,(95501/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 332, 30, 24, 321],⟨areaIndex (2,3,4),true,(123147/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 328, 15, 332, 14],⟨areaIndex (1,5,8),true,(125171/1000000)⟩⟩, .regular ⟨.polynomial 8,[361, 29, 359, 5, 8],⟨areaIndex (0,2,8),true,(14279/62500)⟩⟩,
   .regular ⟨.polynomial 8,[362, 30, 360, 6, 24],⟨areaIndex (3,4,8),true,(1167/10000)⟩⟩, .regular ⟨.polynomial 54,[361, 6, 45, 31, 25],⟨areaIndex (4,8,9),true,(144701/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 362, 332, 10, 341, 363, 38],⟨areaIndex (2,5,8),true,(8853/62500)⟩⟩, .regular ⟨.polynomial 10,[351, 360, 259, 45, 348, 21, 321],⟨areaIndex (0,3,7),true,(135061/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[339, 4, 31, 366, 349, 364, 299],⟨areaIndex (0,8,9),true,(70861/500000)⟩⟩, .regular ⟨.polynomial 34,[348, 0, 344, 37, 35, 362, 331],⟨areaIndex (4,7,8),true,(109119/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(109119/1000000)⟩, ⟨areaIndex (0,8,9),true,(70861/500000)⟩, ⟨areaIndex (0,3,7),true,(135061/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(8853/62500)⟩, ⟨areaIndex (4,8,9),true,(144701/1000000)⟩, ⟨areaIndex (3,4,8),true,(1167/10000)⟩,
   ⟨areaIndex (0,2,8),true,(14279/62500)⟩, ⟨areaIndex (1,5,8),true,(125171/1000000)⟩, ⟨areaIndex (2,3,4),true,(123147/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(95501/1000000)⟩, ⟨areaIndex (3,5,7),true,(322801/1000000)⟩, ⟨areaIndex (2,8,9),true,(160429/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 35,[39, 345, 366, 9, 368, 349, 15],⟨areaIndex (0,2,7),true,(90427/500000)⟩⟩, .regular ⟨.polynomial 37,[15, 337, 368, 346, 374, 1, 33],⟨areaIndex (0,7,8),true,(47541/500000)⟩⟩,
   .regular ⟨.polynomial 50,[364, 338, 15, 347, 363, 29, 305],⟨areaIndex (1,7,8),true,(1481/15625)⟩⟩, .regular ⟨.polynomial 13,[11, 366, 42, 34, 17, 24, 46],⟨areaIndex (4,7,9),true,(140689/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 6, 362],⟨areaIndex (0,1,3),true,(91859/250000)⟩⟩, .regular ⟨.polynomial 38,[338, 44, 306],⟨areaIndex (0,2,3),false,(885381/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[339, 5, 355],⟨areaIndex (0,4,7),false,(607723/1000000)⟩⟩, .regular ⟨.polynomial 15,[340, 13, 373],⟨areaIndex (2,4,8),false,(560113/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 371, 39],⟨areaIndex (0,2,9),true,(399129/1000000)⟩⟩, .regular ⟨.polynomial 17,[377, 375, 14],⟨areaIndex (0,3,4),true,(3027/10000)⟩⟩,
   .regular ⟨.polynomial 41,[376, 11, 14],⟨areaIndex (0,4,9),true,(379423/1000000)⟩⟩, .regular ⟨.polynomial 42,[20, 356, 38],⟨areaIndex (2,3,8),true,(162651/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(162651/500000)⟩, ⟨areaIndex (0,4,9),true,(379423/1000000)⟩, ⟨areaIndex (0,3,4),true,(3027/10000)⟩,
   ⟨areaIndex (0,2,9),true,(399129/1000000)⟩, ⟨areaIndex (2,4,8),false,(560113/1000000)⟩, ⟨areaIndex (0,4,7),false,(607723/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(885381/1000000)⟩, ⟨areaIndex (0,1,3),true,(91859/250000)⟩, ⟨areaIndex (4,7,9),true,(140689/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(1481/15625)⟩, ⟨areaIndex (0,7,8),true,(47541/500000)⟩, ⟨areaIndex (0,2,7),true,(90427/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 44,[361, 357, 12],⟨areaIndex (2,4,8),true,(295119/1000000)⟩⟩, .regular ⟨.polynomial 18,[41, 13, 349],⟨areaIndex (4,5,7),true,(38301/125000)⟩⟩,
   .support 45 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [31, 7] ⟨areaIndex (0,3,4),false,(303461/500000)⟩, .support 46 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [26, 7] ⟨areaIndex (2,4,9),true,(145181/1000000)⟩,
   .regular ⟨.polynomial 20,[24],⟨areaIndex (2,4,5),false,(876853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[352, 375, 19, 42, 8, 377, 368],⟨areaIndex (2,7,9),true,(62667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[351, 5, 384, 24, 351],⟨areaIndex (0,2,8),false,(246729/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[352, 6, 385, 25, 13, 320],⟨areaIndex (2,3,8),false,(641831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[353, 7, 386, 26, 387, 370],⟨areaIndex (4,5,8),true,(13043/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[353, 3, 384, 20, 389, 9, 40],⟨areaIndex (3,7,8),true,(68461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[7, 27, 388, 390, 385, 43, 18],⟨areaIndex (7,8,9),true,(51341/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[3, 1, 368, 32, 402, 18, 39],⟨areaIndex (0,1,7),true,(139549/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(139549/1000000)⟩, ⟨areaIndex (7,8,9),true,(51341/500000)⟩, ⟨areaIndex (3,7,8),true,(68461/500000)⟩,
   ⟨areaIndex (4,5,8),true,(13043/125000)⟩, ⟨areaIndex (2,3,8),false,(641831/1000000)⟩, ⟨areaIndex (0,2,8),false,(246729/500000)⟩,
   ⟨areaIndex (2,7,9),true,(62667/500000)⟩, ⟨areaIndex (2,4,5),false,(876853/1000000)⟩, ⟨areaIndex (2,4,9),true,(145181/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(303461/500000)⟩, ⟨areaIndex (4,5,7),true,(38301/125000)⟩, ⟨areaIndex (2,4,8),true,(295119/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[4, 2, 369, 33, 397, 393, 388],⟨areaIndex (0,5,7),true,(119951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[5, 3, 370, 34, 386, 38, 32],⟨areaIndex (1,5,7),true,(92479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 12, 44, 375, 329, 368],⟨areaIndex (3,5,7),false,(130561/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 13, 45, 376, 378, 368, 289],⟨areaIndex (3,7,9),true,(13563/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 14, 46, 377, 11],⟨areaIndex (4,5,7),false,(10083/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[12, 8, 32, 16, 380, 370, 291],⟨areaIndex (3,8,9),true,(142201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[22, 30, 375, 379, 380, 33],⟨areaIndex (2,5,7),true,(138749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[23, 31, 376, 380, 332, 46],⟨areaIndex (3,4,7),false,(246281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 368, 10, 372, 27, 410, 8],⟨areaIndex (0,1,8),true,(17341/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 369, 33, 12, 335, 1],⟨areaIndex (3,4,8),false,(50449/200000)⟩⟩,
   .regular ⟨.polynomial 51,[32, 379],⟨areaIndex (0,2,4),true,(173733/250000)⟩⟩, .regular ⟨.polynomial 52,[32, 371],⟨areaIndex (1,3,5),true,(347317/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(347317/500000)⟩, ⟨areaIndex (0,2,4),true,(173733/250000)⟩, ⟨areaIndex (3,4,8),false,(50449/200000)⟩,
   ⟨areaIndex (0,1,8),true,(17341/125000)⟩, ⟨areaIndex (3,4,7),false,(246281/1000000)⟩, ⟨areaIndex (2,5,7),true,(138749/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(142201/1000000)⟩, ⟨areaIndex (4,5,7),false,(10083/15625)⟩, ⟨areaIndex (3,7,9),true,(13563/125000)⟩,
   ⟨areaIndex (3,5,7),false,(130561/200000)⟩, ⟨areaIndex (1,5,7),true,(92479/500000)⟩, ⟨areaIndex (0,5,7),true,(119951/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 24,[45, 381, 14],⟨areaIndex (2,3,8),true,(325423/1000000)⟩⟩, .regular ⟨.polynomial 26,[382, 19, 14],⟨areaIndex (2,8,9),true,(40127/125000)⟩⟩,
   .regular ⟨.polynomial 27,[378, 16, 374],⟨areaIndex (3,5,7),true,(161461/500000)⟩⟩, .regular ⟨.polynomial 30,[401, 0, 397, 393, 367],⟨areaIndex (2,3,7),true,(11939/125000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 381, 30, 24, 370],⟨areaIndex (2,3,4),true,(123361/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 377, 15, 381, 14],⟨areaIndex (1,5,8),true,(31327/250000)⟩⟩,
   .regular ⟨.polynomial 8,[410, 29, 408, 5, 8],⟨areaIndex (0,2,8),true,(228787/1000000)⟩⟩, .regular ⟨.polynomial 8,[411, 30, 409, 6, 24],⟨areaIndex (3,4,8),true,(2339/20000)⟩⟩,
   .regular ⟨.polynomial 54,[410, 6, 45, 31, 25],⟨areaIndex (4,8,9),true,(145259/1000000)⟩⟩, .regular ⟨.polynomial 9,[14, 411, 381, 10, 390, 412, 38],⟨areaIndex (2,5,8),true,(14181/100000)⟩⟩,
   .regular ⟨.polynomial 10,[400, 409, 308, 45, 397, 21, 370],⟨areaIndex (0,3,7),true,(135187/1000000)⟩⟩, .regular ⟨.polynomial 33,[388, 4, 31, 415, 398, 413, 348],⟨areaIndex (0,8,9),true,(141921/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(141921/1000000)⟩, ⟨areaIndex (0,3,7),true,(135187/1000000)⟩, ⟨areaIndex (2,5,8),true,(14181/100000)⟩,
   ⟨areaIndex (4,8,9),true,(145259/1000000)⟩, ⟨areaIndex (3,4,8),true,(2339/20000)⟩, ⟨areaIndex (0,2,8),true,(228787/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(31327/250000)⟩, ⟨areaIndex (2,3,4),true,(123361/1000000)⟩, ⟨areaIndex (2,3,7),true,(11939/125000)⟩,
   ⟨areaIndex (3,5,7),true,(161461/500000)⟩, ⟨areaIndex (2,8,9),true,(40127/125000)⟩, ⟨areaIndex (2,3,8),true,(325423/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 34,[397, 0, 393, 37, 35, 411, 380],⟨areaIndex (4,7,8),true,(10941/100000)⟩⟩, .regular ⟨.polynomial 35,[39, 394, 415, 9, 417, 398, 15],⟨areaIndex (0,2,7),true,(11319/62500)⟩⟩,
   .regular ⟨.polynomial 37,[15, 386, 417, 395, 423, 1, 33],⟨areaIndex (0,7,8),true,(95173/1000000)⟩⟩, .regular ⟨.polynomial 50,[413, 387, 15, 396, 412, 29, 354],⟨areaIndex (1,7,8),true,(237/2500)⟩⟩,
   .regular ⟨.polynomial 13,[11, 415, 42, 34, 17, 24, 46],⟨areaIndex (4,7,9),true,(35243/250000)⟩⟩, .regular ⟨.polynomial 14,[29, 6, 411],⟨areaIndex (0,1,3),true,(45967/125000)⟩⟩,
   .regular ⟨.polynomial 38,[387, 44, 355],⟨areaIndex (0,2,3),false,(884877/1000000)⟩⟩, .regular ⟨.polynomial 39,[388, 5, 404],⟨areaIndex (0,4,7),false,(607473/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[389, 13, 422],⟨areaIndex (2,4,8),false,(55979/100000)⟩⟩, .regular ⟨.polynomial 16,[7, 420, 39],⟨areaIndex (0,2,9),true,(199719/500000)⟩⟩,
   .regular ⟨.polynomial 17,[426, 424, 14],⟨areaIndex (0,3,4),true,(6059/20000)⟩⟩, .regular ⟨.polynomial 41,[425, 11, 14],⟨areaIndex (0,4,9),true,(19009/50000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(19009/50000)⟩, ⟨areaIndex (0,3,4),true,(6059/20000)⟩, ⟨areaIndex (0,2,9),true,(199719/500000)⟩,
   ⟨areaIndex (2,4,8),false,(55979/100000)⟩, ⟨areaIndex (0,4,7),false,(607473/1000000)⟩, ⟨areaIndex (0,2,3),false,(884877/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(45967/125000)⟩, ⟨areaIndex (4,7,9),true,(35243/250000)⟩, ⟨areaIndex (1,7,8),true,(237/2500)⟩,
   ⟨areaIndex (0,7,8),true,(95173/1000000)⟩, ⟨areaIndex (0,2,7),true,(11319/62500)⟩, ⟨areaIndex (4,7,8),true,(10941/100000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 42,[20, 405, 38],⟨areaIndex (2,3,8),true,(162717/500000)⟩⟩, .regular ⟨.polynomial 44,[410, 406, 12],⟨areaIndex (2,4,8),true,(29541/100000)⟩⟩,
   .regular ⟨.polynomial 18,[41, 13, 398],⟨areaIndex (4,5,7),true,(153377/500000)⟩⟩, .support 45 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [31, 7] ⟨areaIndex (0,3,4),false,(75791/125000)⟩,
   .support 46 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [26, 7] ⟨areaIndex (2,4,9),true,(72677/500000)⟩, .regular ⟨.polynomial 20,[24],⟨areaIndex (2,4,5),false,(876639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[401, 424, 19, 42, 8, 426, 417],⟨areaIndex (2,7,9),true,(125367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[400, 5, 433, 24, 400],⟨areaIndex (0,2,8),false,(493167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[401, 6, 434, 25, 13, 369],⟨areaIndex (2,3,8),false,(641299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[402, 7, 435, 26, 436, 419],⟨areaIndex (4,5,8),true,(167/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[402, 3, 433, 20, 438, 9, 40],⟨areaIndex (3,7,8),true,(68493/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[7, 27, 437, 439, 434, 43, 18],⟨areaIndex (7,8,9),true,(6421/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(6421/62500)⟩, ⟨areaIndex (3,7,8),true,(68493/500000)⟩, ⟨areaIndex (4,5,8),true,(167/1600)⟩,
   ⟨areaIndex (2,3,8),false,(641299/1000000)⟩, ⟨areaIndex (0,2,8),false,(493167/1000000)⟩, ⟨areaIndex (2,7,9),true,(125367/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(876639/1000000)⟩, ⟨areaIndex (2,4,9),true,(72677/500000)⟩, ⟨areaIndex (0,3,4),false,(75791/125000)⟩,
   ⟨areaIndex (4,5,7),true,(153377/500000)⟩, ⟨areaIndex (2,4,8),true,(29541/100000)⟩, ⟨areaIndex (2,3,8),true,(162717/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[3, 1, 417, 32, 451, 18, 39],⟨areaIndex (0,1,7),true,(34913/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[4, 2, 418, 33, 446, 442, 437],⟨areaIndex (0,5,7),true,(119973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[5, 3, 419, 34, 435, 38, 32],⟨areaIndex (1,5,7),true,(185059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 12, 44, 424, 378, 417],⟨areaIndex (3,5,7),false,(326253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 13, 45, 425, 10],⟨areaIndex (4,5,7),false,(64489/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 7, 31, 15, 428, 418, 339],⟨areaIndex (3,8,9),true,(142261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[21, 29, 423, 427, 428, 32],⟨areaIndex (2,5,7),true,(17357/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[22, 30, 424, 428, 380, 45],⟨areaIndex (3,4,7),false,(246233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 416, 9, 420, 26, 458, 7],⟨areaIndex (0,1,8),true,(69403/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 417, 32, 11, 383, 1],⟨areaIndex (3,4,8),false,(252199/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 427],⟨areaIndex (0,2,4),true,(695023/1000000)⟩⟩, .regular ⟨.polynomial 52,[31, 419],⟨areaIndex (1,3,5),true,(13893/20000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(13893/20000)⟩, ⟨areaIndex (0,2,4),true,(695023/1000000)⟩, ⟨areaIndex (3,4,8),false,(252199/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(69403/500000)⟩, ⟨areaIndex (3,4,7),false,(246233/1000000)⟩, ⟨areaIndex (2,5,7),true,(17357/125000)⟩,
   ⟨areaIndex (3,8,9),true,(142261/1000000)⟩, ⟨areaIndex (4,5,7),false,(64489/100000)⟩, ⟨areaIndex (3,5,7),false,(326253/500000)⟩,
   ⟨areaIndex (1,5,7),true,(185059/1000000)⟩, ⟨areaIndex (0,5,7),true,(119973/1000000)⟩, ⟨areaIndex (0,1,7),true,(34913/250000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 24,[44, 429, 13],⟨areaIndex (2,3,8),true,(162749/500000)⟩⟩, .regular ⟨.polynomial 26,[430, 18, 13],⟨areaIndex (2,8,9),true,(321103/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[426, 15, 422],⟨areaIndex (3,5,7),true,(161493/500000)⟩⟩, .regular ⟨.polynomial 30,[449, 0, 445, 441, 415],⟨areaIndex (2,3,7),true,(47759/500000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 429, 29, 23, 418],⟨areaIndex (2,3,4),true,(123471/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 425, 14, 429, 13],⟨areaIndex (1,5,8),true,(62691/500000)⟩⟩,
   .regular ⟨.polynomial 8,[458, 28, 456, 5, 8],⟨areaIndex (0,2,8),true,(228963/1000000)⟩⟩, .regular ⟨.polynomial 8,[459, 29, 457, 6, 23],⟨areaIndex (3,4,8),true,(117089/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[458, 6, 44, 30, 24],⟨areaIndex (4,8,9),true,(36391/250000)⟩⟩, .regular ⟨.polynomial 9,[14, 459, 429, 10, 438, 460, 37],⟨areaIndex (2,5,8),true,(70949/500000)⟩⟩,
   .regular ⟨.polynomial 10,[448, 457, 356, 44, 445, 20, 418],⟨areaIndex (0,3,7),true,(135257/1000000)⟩⟩, .regular ⟨.polynomial 33,[436, 4, 30, 463, 446, 461, 396],⟨areaIndex (0,8,9),true,(142027/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(142027/1000000)⟩, ⟨areaIndex (0,3,7),true,(135257/1000000)⟩, ⟨areaIndex (2,5,8),true,(70949/500000)⟩,
   ⟨areaIndex (4,8,9),true,(36391/250000)⟩, ⟨areaIndex (3,4,8),true,(117089/1000000)⟩, ⟨areaIndex (0,2,8),true,(228963/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(62691/500000)⟩, ⟨areaIndex (2,3,4),true,(123471/1000000)⟩, ⟨areaIndex (2,3,7),true,(47759/500000)⟩,
   ⟨areaIndex (3,5,7),true,(161493/500000)⟩, ⟨areaIndex (2,8,9),true,(321103/1000000)⟩, ⟨areaIndex (2,3,8),true,(162749/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 34,[445, 0, 441, 36, 34, 459, 428],⟨areaIndex (4,7,8),true,(21913/200000)⟩⟩, .regular ⟨.polynomial 35,[38, 442, 463, 9, 465, 446, 15],⟨areaIndex (0,2,7),true,(181231/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[460, 434, 14, 443, 459, 27, 401],⟨areaIndex (1,7,8),true,(11851/125000)⟩⟩, .regular ⟨.polynomial 14,[26, 4, 457],⟨areaIndex (0,1,3),true,(367909/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[433, 41, 401],⟨areaIndex (0,2,3),false,(884627/1000000)⟩⟩, .regular ⟨.polynomial 55,[3, 6, 13],⟨areaIndex (0,2,3),true,(206003/500000)⟩⟩,
   .regular ⟨.polynomial 15,[435, 11, 468],⟨areaIndex (2,4,8),false,(279807/500000)⟩⟩, .regular ⟨.polynomial 16,[5, 466, 36],⟨areaIndex (0,2,9),true,(199799/500000)⟩⟩,
   .regular ⟨.polynomial 17,[472, 470, 12],⟨areaIndex (0,3,4),true,(303089/1000000)⟩⟩, .regular ⟨.polynomial 41,[471, 9, 12],⟨areaIndex (0,4,9),true,(380591/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 451, 35],⟨areaIndex (2,3,8),true,(5086/15625)⟩⟩, .regular ⟨.polynomial 44,[456, 452, 10],⟨areaIndex (2,4,8),true,(59113/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(59113/200000)⟩, ⟨areaIndex (2,3,8),true,(5086/15625)⟩, ⟨areaIndex (0,4,9),true,(380591/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(303089/1000000)⟩, ⟨areaIndex (0,2,9),true,(199799/500000)⟩, ⟨areaIndex (2,4,8),false,(279807/500000)⟩,
   ⟨areaIndex (0,2,3),true,(206003/500000)⟩, ⟨areaIndex (0,2,3),false,(884627/1000000)⟩, ⟨areaIndex (0,1,3),true,(367909/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(11851/125000)⟩, ⟨areaIndex (0,2,7),true,(181231/1000000)⟩, ⟨areaIndex (4,7,8),true,(21913/200000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 18,[38, 11, 444],⟨areaIndex (4,5,7),true,(15347/50000)⟩⟩, .support 46 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [23, 6] ⟨areaIndex (2,4,9),true,(145449/1000000)⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (2,4,5),false,(876529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[446, 469, 16, 38, 7, 471, 462],⟨areaIndex (2,7,9),true,(15673/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[445, 4, 478, 21, 11, 413],⟨areaIndex (2,3,8),false,(25641/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[446, 5, 479, 22, 480, 463],⟨areaIndex (4,5,8),true,(104391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[446, 2, 477, 16, 482, 7, 36],⟨areaIndex (3,7,8),true,(6851/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 0, 460, 27, 494, 15, 34],⟨areaIndex (0,1,7),true,(139709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 1, 461, 28, 489, 485, 480],⟨areaIndex (0,5,7),true,(7499/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[4, 2, 462, 29, 478, 33, 27],⟨areaIndex (1,5,7),true,(23139/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 9, 39, 467, 421, 460],⟨areaIndex (3,5,7),false,(10193/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 10, 40, 468, 8],⟨areaIndex (4,5,7),false,(644673/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(644673/1000000)⟩, ⟨areaIndex (3,5,7),false,(10193/15625)⟩, ⟨areaIndex (1,5,7),true,(23139/125000)⟩,
   ⟨areaIndex (0,5,7),true,(7499/62500)⟩, ⟨areaIndex (0,1,7),true,(139709/1000000)⟩, ⟨areaIndex (3,7,8),true,(6851/50000)⟩,
   ⟨areaIndex (4,5,8),true,(104391/1000000)⟩, ⟨areaIndex (2,3,8),false,(25641/40000)⟩, ⟨areaIndex (2,7,9),true,(15673/125000)⟩,
   ⟨areaIndex (2,4,5),false,(876529/1000000)⟩, ⟨areaIndex (2,4,9),true,(145449/1000000)⟩, ⟨areaIndex (4,5,7),true,(15347/50000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[9, 6, 26, 12, 471, 461, 382],⟨areaIndex (3,8,9),true,(142293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[18, 24, 466, 470, 422, 39],⟨areaIndex (3,4,7),false,(246207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 458, 25, 8, 424, 0],⟨areaIndex (3,4,8),false,(10087/40000)⟩⟩, .regular ⟨.polynomial 52,[24, 459],⟨areaIndex (1,3,5),true,(347329/500000)⟩⟩,
   .regular ⟨.polynomial 24,[36, 469, 9],⟨areaIndex (2,3,8),true,(162769/500000)⟩⟩, .regular ⟨.polynomial 27,[465, 10, 461],⟨areaIndex (3,5,7),true,(16151/50000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 467, 21, 477, 427],⟨areaIndex (0,3,9),true,(54333/250000)⟩⟩, .regular ⟨.polynomial 30,[489, 1, 485, 481, 455],⟨areaIndex (2,3,7),true,(95521/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 464, 10, 468, 9],⟨areaIndex (1,5,8),true,(6271/50000)⟩⟩, .regular ⟨.polynomial 8,[497, 21, 495, 4, 6],⟨areaIndex (0,2,8),true,(229057/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[484, 493, 392, 32, 481, 13, 454],⟨areaIndex (0,3,7),true,(135293/1000000)⟩⟩, .regular ⟨.polynomial 33,[472, 1, 21, 499, 482, 497, 432],⟨areaIndex (0,8,9),true,(28417/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(28417/200000)⟩, ⟨areaIndex (0,3,7),true,(135293/1000000)⟩, ⟨areaIndex (0,2,8),true,(229057/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(6271/50000)⟩, ⟨areaIndex (2,3,7),true,(95521/1000000)⟩, ⟨areaIndex (0,3,9),true,(54333/250000)⟩,
   ⟨areaIndex (3,5,7),true,(16151/50000)⟩, ⟨areaIndex (2,3,8),true,(162769/500000)⟩, ⟨areaIndex (1,3,5),true,(347329/500000)⟩,
   ⟨areaIndex (3,4,8),false,(10087/40000)⟩, ⟨areaIndex (3,4,7),false,(246207/1000000)⟩, ⟨areaIndex (3,8,9),true,(142293/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 34,[481, 0, 477, 26, 24, 495, 464],⟨areaIndex (4,7,8),true,(109649/1000000)⟩⟩, .regular ⟨.polynomial 35,[28, 478, 499, 5, 501, 482, 10],⟨areaIndex (0,2,7),true,(181301/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[467, 29, 435],⟨areaIndex (0,2,3),false,(110561/125000)⟩⟩, .regular ⟨.polynomial 16,[1, 498, 23],⟨areaIndex (0,2,9),true,(79937/200000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 481, 21],⟨areaIndex (2,3,8),true,(325541/1000000)⟩⟩, .regular ⟨.polynomial 44,[486, 482, 4],⟨areaIndex (2,4,8),true,(295649/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[24, 5, 474],⟨areaIndex (4,5,7),true,(1919/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[474, 497, 8, 23, 3, 499, 490],⟨areaIndex (2,7,9),true,(125393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[473, 2, 506, 10, 5, 441],⟨areaIndex (2,3,8),false,(5127/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[473, 1, 504, 7, 509, 4, 20],⟨areaIndex (3,7,8),true,(137039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[1, 0, 487, 14, 515, 511, 506],⟨areaIndex (0,5,7),true,(119991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 1, 488, 15, 504, 19, 14],⟨areaIndex (1,5,7),true,(185141/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(185141/1000000)⟩, ⟨areaIndex (0,5,7),true,(119991/1000000)⟩, ⟨areaIndex (3,7,8),true,(137039/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(5127/8000)⟩, ⟨areaIndex (2,7,9),true,(125393/1000000)⟩, ⟨areaIndex (4,5,7),true,(1919/6250)⟩,
   ⟨areaIndex (2,4,8),true,(295649/1000000)⟩, ⟨areaIndex (2,3,8),true,(325541/1000000)⟩, ⟨areaIndex (0,2,9),true,(79937/200000)⟩,
   ⟨areaIndex (0,2,3),false,(110561/125000)⟩, ⟨areaIndex (0,2,7),true,(181301/1000000)⟩, ⟨areaIndex (4,7,8),true,(109649/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(229057/1000000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(135293/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(54333/250000)⟩, ⟨areaIndex (0,5,7),true,(119991/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(28417/200000)⟩, ⟨areaIndex (1,5,7),true,(185141/1000000)⟩, ⟨areaIndex (2,4,8),true,(295649/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(1919/6250)⟩]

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
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppppStage0
