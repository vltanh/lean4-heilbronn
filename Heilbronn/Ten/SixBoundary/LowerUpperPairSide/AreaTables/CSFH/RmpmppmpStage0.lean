module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppmpStage0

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(71171/125000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(71171/125000)⟩, ⟨areaIndex (1,3,4),false,(151828516159/200000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(47039125221/62500000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(144642923631/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422535856427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4177914831/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (144642923631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 4 0 3 5 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 7 0 3 4 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 7 3 4 5 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 5 0 2 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 9 0 2 3 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 9 0 2 4 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,7,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (4,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,2,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,2,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,3,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,5,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 4 2 3 5 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 8 2 3 4 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 9 2 4 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 8 0 3 7 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 8 2 3 4 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 7 9 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,1,3,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,4,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,4,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 3 5 2 4 7 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,2,9) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,3,5) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,8,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 4 2 5 8 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 7 0 3 4 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 3 5 0 2 8 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 8 2 3 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,5,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,3,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (0,1,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,4,7) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (2,4,8) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (4,5,7) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 7 2 3 4 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 4 0 5 7 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 2 8 0 1 3 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 3 5 0 4 7 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 5 7 2 3 4 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,2,4,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-1023/1000),[(0,3,4)]), ((1023/1000),[(3,4,7)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation69 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 0 5 2 3 7 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 0 9 2 3 5 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 2 7 0 4 8 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 2 7 3 4 5 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 2 7 3 4 8 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 2 7 4 5 8 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 3 8 0 2 7 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 4 5 2 3 7 8

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 5 8 0 2 4 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 5 9 2 3 7 8

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (2,3,4,9)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (2,4,5,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (4,5,8,9)

def clause85 : Clause := [(relation85.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 25, 16],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 20, 17],⟨areaIndex (3,4,8),false,(79607/200000)⟩⟩,
   .regular ⟨.polynomial 2,[33, 22, 30, 23, 6],⟨areaIndex (3,5,9),true,(56757/500000)⟩⟩, .regular ⟨.polynomial 3,[45, 28, 43, 30, 12],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 0, 31, 23, 5],⟨areaIndex (2,5,8),true,(2869/15625)⟩⟩, .regular ⟨.polynomial 5,[34, 1, 30, 24, 4],⟨areaIndex (3,4,8),true,(107117/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 31, 25, 53, 44, 38, 9],⟨areaIndex (0,3,8),true,(115137/1000000)⟩⟩, .regular ⟨.polynomial 7,[52, 31, 47, 37, 0, 33, 5],⟨areaIndex (0,2,7),true,(56909/500000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 32, 4, 38, 27, 34, 6],⟨areaIndex (2,5,7),true,(110899/1000000)⟩⟩, .regular ⟨.polynomial 9,[56, 28, 34, 53, 49, 40, 10],⟨areaIndex (0,2,8),true,(110587/500000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 47, 55, 33, 57, 28, 20],⟨areaIndex (4,7,9),true,(56431/500000)⟩⟩, .regular ⟨.polynomial 11,[38, 48, 53, 34, 57, 0, 20],⟨areaIndex (5,7,9),true,(5933/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(5933/62500)⟩, ⟨areaIndex (4,7,9),true,(56431/500000)⟩, ⟨areaIndex (0,2,8),true,(110587/500000)⟩,
   ⟨areaIndex (2,5,7),true,(110899/1000000)⟩, ⟨areaIndex (0,2,7),true,(56909/500000)⟩, ⟨areaIndex (0,3,8),true,(115137/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(107117/1000000)⟩, ⟨areaIndex (2,5,8),true,(2869/15625)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩,
   ⟨areaIndex (3,5,9),true,(56757/500000)⟩, ⟨areaIndex (3,4,8),false,(79607/200000)⟩, ⟨areaIndex (2,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4, 55, 42],⟨areaIndex (0,2,3),true,(149909/500000)⟩⟩, .regular ⟨.polynomial 13,[22, 3, 53],⟨areaIndex (2,4,8),false,(567403/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 51, 37],⟨areaIndex (0,2,9),true,(149909/500000)⟩⟩, .regular ⟨.polynomial 15,[8, 55, 9],⟨areaIndex (0,3,4),true,(157627/500000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 35, 12],⟨areaIndex (3,4,5),true,(302761/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 32, 31],⟨areaIndex (4,5,7),true,(72161/250000)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,5),false,(697239/1000000)⟩⟩, .regular ⟨.polynomial 19,[46],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[32, 54, 63, 69, 5, 55, 48],⟨areaIndex (2,7,9),true,(22969/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[30, 46, 61, 11, 33, 57, 26],⟨areaIndex (1,3,8),false,(373671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[31, 47, 62, 12, 68, 25],⟨areaIndex (2,5,8),false,(96029/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[32, 48, 63, 13, 31, 25],⟨areaIndex (2,8,9),false,(7369/12500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(7369/12500)⟩, ⟨areaIndex (2,5,8),false,(96029/200000)⟩, ⟨areaIndex (1,3,8),false,(373671/500000)⟩,
   ⟨areaIndex (2,7,9),true,(22969/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(697239/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(72161/250000)⟩, ⟨areaIndex (3,4,5),true,(302761/1000000)⟩, ⟨areaIndex (0,3,4),true,(157627/500000)⟩,
   ⟨areaIndex (0,2,9),true,(149909/500000)⟩, ⟨areaIndex (2,4,8),false,(567403/1000000)⟩, ⟨areaIndex (0,2,3),true,(149909/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[33, 49, 64, 14, 8, 56],⟨areaIndex (3,4,8),true,(112263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[33, 4, 62, 17, 18, 54, 42],⟨areaIndex (3,7,8),true,(30397/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[34, 5, 63, 18, 64, 21, 39],⟨areaIndex (5,7,8),true,(105143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[34, 2, 67, 20, 64, 45, 16],⟨areaIndex (7,8,9),true,(48019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 2, 61, 62, 63, 56, 50],⟨areaIndex (2,7,9),true,(58073/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[32, 11, 20, 55, 57, 49, 26],⟨areaIndex (3,7,9),true,(23791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[33, 26, 25, 55, 82, 81, 80],⟨areaIndex (0,1,8),true,(25939/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[17, 46, 55, 57, 78, 21],⟨areaIndex (0,2,7),true,(150001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[18, 47, 56, 58, 59, 27],⟨areaIndex (2,5,7),true,(28769/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[9, 5, 4, 57, 85, 2, 81],⟨areaIndex (0,1,7),true,(124461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[35, 30, 53, 9, 21, 81, 80],⟨areaIndex (0,2,8),true,(225049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[36, 31, 54, 10, 78, 76, 74],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(61309/500000)⟩, ⟨areaIndex (0,2,8),true,(225049/1000000)⟩, ⟨areaIndex (0,1,7),true,(124461/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(28769/200000)⟩, ⟨areaIndex (0,2,7),true,(150001/1000000)⟩, ⟨areaIndex (0,1,8),true,(25939/250000)⟩,
   ⟨areaIndex (3,7,9),true,(23791/250000)⟩, ⟨areaIndex (2,7,9),true,(58073/500000)⟩, ⟨areaIndex (7,8,9),true,(48019/500000)⟩,
   ⟨areaIndex (5,7,8),true,(105143/1000000)⟩, ⟨areaIndex (3,7,8),true,(30397/250000)⟩, ⟨areaIndex (3,4,8),true,(112263/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[37, 32, 55, 11, 16, 17],⟨areaIndex (2,3,8),false,(1281/2500)⟩⟩, .regular ⟨.polynomial 20,[1, 61],⟨areaIndex (0,2,4),true,(180617/250000)⟩⟩,
   .regular ⟨.polynomial 21,[62, 11],⟨areaIndex (2,4,5),true,(704993/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 82, 69],⟨areaIndex (0,2,3),true,(336001/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[49, 5, 80],⟨areaIndex (2,4,8),false,(70441/125000)⟩⟩, .regular ⟨.polynomial 24,[34, 81, 16],⟨areaIndex (0,3,4),true,(801/2500)⟩⟩,
   .regular ⟨.polynomial 25,[72, 66, 16],⟨areaIndex (2,3,8),true,(76897/250000)⟩⟩, .regular ⟨.polynomial 26,[10, 14, 31],⟨areaIndex (2,5,9),true,(354919/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[19, 63, 40],⟨areaIndex (3,4,5),true,(307907/1000000)⟩⟩, .regular ⟨.polynomial 27,[54, 26, 91, 77, 6],⟨areaIndex (0,2,3),false,(856259/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 70, 11, 72, 5],⟨areaIndex (0,2,7),true,(15637/100000)⟩⟩, .regular ⟨.polynomial 29,[79, 3, 75, 8, 28],⟨areaIndex (2,4,9),true,(30863/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(30863/200000)⟩, ⟨areaIndex (0,2,7),true,(15637/100000)⟩, ⟨areaIndex (0,2,3),false,(856259/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(307907/1000000)⟩, ⟨areaIndex (2,5,9),true,(354919/1000000)⟩, ⟨areaIndex (2,3,8),true,(76897/250000)⟩,
   ⟨areaIndex (0,3,4),true,(801/2500)⟩, ⟨areaIndex (2,4,8),false,(70441/125000)⟩, ⟨areaIndex (0,2,3),true,(336001/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(704993/1000000)⟩, ⟨areaIndex (0,2,4),true,(180617/250000)⟩, ⟨areaIndex (2,3,8),false,(1281/2500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[9, 72, 74, 43, 7],⟨areaIndex (2,5,7),true,(18331/125000)⟩⟩, .regular ⟨.polynomial 31,[9, 69, 7, 77, 29],⟨areaIndex (0,3,9),true,(99747/500000)⟩⟩,
   .regular ⟨.polynomial 2,[81, 70, 78, 5, 30],⟨areaIndex (3,5,9),true,(11/50)⟩⟩, .regular ⟨.polynomial 3,[93, 76, 91, 12, 60],⟨areaIndex (4,5,8),true,(25951/250000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 72, 4, 7, 52],⟨areaIndex (2,3,4),true,(133809/1000000)⟩⟩, .regular ⟨.polynomial 33,[99, 72, 91, 84, 30],⟨areaIndex (0,3,5),true,(49291/500000)⟩⟩,
   .regular ⟨.polynomial 4,[85, 2, 15, 73, 55],⟨areaIndex (2,5,8),true,(11637/62500)⟩⟩, .regular ⟨.polynomial 5,[12, 3, 80, 74, 32],⟨areaIndex (3,4,8),true,(60269/500000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 18, 12, 14, 84, 98, 37],⟨areaIndex (0,4,9),true,(403459/1000000)⟩⟩, .regular ⟨.polynomial 35,[77, 22, 9, 50, 85, 97, 37],⟨areaIndex (0,8,9),true,(6189/40000)⟩⟩,
   .regular ⟨.polynomial 36,[84, 0, 82, 1, 83, 95, 66],⟨areaIndex (4,7,8),true,(112187/1000000)⟩⟩, .regular ⟨.polynomial 6,[5, 84, 78, 21, 97, 6, 62],⟨areaIndex (0,3,8),true,(12153/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(12153/100000)⟩, ⟨areaIndex (4,7,8),true,(112187/1000000)⟩, ⟨areaIndex (0,8,9),true,(6189/40000)⟩,
   ⟨areaIndex (0,4,9),true,(403459/1000000)⟩, ⟨areaIndex (3,4,8),true,(60269/500000)⟩, ⟨areaIndex (2,5,8),true,(11637/62500)⟩,
   ⟨areaIndex (0,3,5),true,(49291/500000)⟩, ⟨areaIndex (2,3,4),true,(133809/1000000)⟩, ⟨areaIndex (4,5,8),true,(25951/250000)⟩,
   ⟨areaIndex (3,5,9),true,(11/50)⟩, ⟨areaIndex (0,3,9),true,(99747/500000)⟩, ⟨areaIndex (2,5,7),true,(18331/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[30, 25, 97, 17, 10, 84, 36],⟨areaIndex (0,3,7),true,(116323/1000000)⟩⟩, .regular ⟨.polynomial 9,[23, 80, 86, 7, 101, 92, 62],⟨areaIndex (0,2,8),true,(114187/500000)⟩⟩,
   .regular ⟨.polynomial 38,[82, 7, 14, 81, 90, 10, 42],⟨areaIndex (5,8,9),true,(27007/200000)⟩⟩, .regular ⟨.polynomial 10,[10, 100, 21, 34, 25, 33, 17],⟨areaIndex (4,7,9),true,(8643/62500)⟩⟩,
   .regular ⟨.polynomial 11,[25, 101, 106, 35, 110, 0, 73],⟨areaIndex (5,7,9),true,(25303/250000)⟩⟩, .regular ⟨.polynomial 39,[12, 0, 20, 36, 26, 35, 46],⟨areaIndex (4,7,9),true,(166937/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[32, 5, 100],⟨areaIndex (0,1,3),true,(41723/125000)⟩⟩, .regular ⟨.polynomial 12,[20, 6, 97],⟨areaIndex (0,2,3),true,(365693/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[77, 6, 108],⟨areaIndex (2,4,8),false,(560203/1000000)⟩⟩, .regular ⟨.polynomial 14,[22, 106, 40],⟨areaIndex (0,2,9),true,(91379/250000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 110, 14],⟨areaIndex (0,3,4),true,(83767/250000)⟩⟩, .regular ⟨.polynomial 41,[111, 35, 12],⟨areaIndex (0,4,7),true,(65561/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(65561/200000)⟩, ⟨areaIndex (0,3,4),true,(83767/250000)⟩, ⟨areaIndex (0,2,9),true,(91379/250000)⟩,
   ⟨areaIndex (2,4,8),false,(560203/1000000)⟩, ⟨areaIndex (0,2,3),true,(365693/1000000)⟩, ⟨areaIndex (0,1,3),true,(41723/125000)⟩,
   ⟨areaIndex (4,7,9),true,(166937/1000000)⟩, ⟨areaIndex (5,7,9),true,(25303/250000)⟩, ⟨areaIndex (4,7,9),true,(8643/62500)⟩,
   ⟨areaIndex (5,8,9),true,(27007/200000)⟩, ⟨areaIndex (0,2,8),true,(114187/500000)⟩, ⟨areaIndex (0,3,7),true,(116323/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[98, 96, 13],⟨areaIndex (2,4,8),true,(298187/1000000)⟩⟩, .regular ⟨.polynomial 16,[17, 92, 21],⟨areaIndex (3,4,5),true,(158671/500000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 15, 47],⟨areaIndex (4,5,7),true,(160567/500000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,5),false,(341329/500000)⟩⟩,
   .regular ⟨.polynomial 19,[23],⟨areaIndex (2,4,5),false,(866191/1000000)⟩⟩, .regular ⟨.polynomial 19,[38],⟨areaIndex (2,3,4),false,(295007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[90, 112, 17, 44, 8, 113, 106],⟨areaIndex (2,7,9),true,(15223/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[88, 6, 119, 17, 125, 2],⟨areaIndex (2,5,8),false,(3603/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[89, 7, 120, 18, 88, 82],⟨areaIndex (2,8,9),false,(294251/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[90, 8, 121, 19, 10, 28],⟨areaIndex (3,4,8),true,(2549/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[91, 9, 122, 20, 32, 110, 102],⟨areaIndex (3,8,9),true,(6451/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[92, 10, 123, 21, 125, 44],⟨areaIndex (4,5,8),true,(26457/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(26457/250000)⟩, ⟨areaIndex (3,8,9),true,(6451/50000)⟩, ⟨areaIndex (3,4,8),true,(2549/20000)⟩,
   ⟨areaIndex (2,8,9),false,(294251/500000)⟩, ⟨areaIndex (2,5,8),false,(3603/8000)⟩, ⟨areaIndex (2,7,9),true,(15223/125000)⟩,
   ⟨areaIndex (2,3,4),false,(295007/1000000)⟩, ⟨areaIndex (2,4,5),false,(866191/1000000)⟩, ⟨areaIndex (2,3,5),false,(341329/500000)⟩,
   ⟨areaIndex (4,5,7),true,(160567/500000)⟩, ⟨areaIndex (3,4,5),true,(158671/500000)⟩, ⟨areaIndex (2,4,8),true,(298187/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[92, 5, 121, 37, 30, 115, 33],⟨areaIndex (3,5,7),true,(16847/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[93, 6, 122, 38, 25, 42, 2],⟨areaIndex (3,7,8),true,(2963/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[94, 7, 123, 39, 124, 31, 23],⟨areaIndex (5,7,8),true,(114959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 2, 38, 117, 139, 20, 137],⟨areaIndex (0,1,7),true,(5789/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[51, 2, 112, 118, 134, 34, 126],⟨areaIndex (0,5,7),true,(94013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 14, 40, 115, 117, 109, 38],⟨areaIndex (3,7,9),true,(21327/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[21, 31, 114, 116, 52, 28],⟨areaIndex (0,2,7),true,(3157/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[22, 32, 115, 117, 52, 36],⟨areaIndex (2,5,7),true,(73973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[93, 8, 111, 10, 24, 54, 138],⟨areaIndex (0,2,8),true,(121323/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[94, 9, 112, 11, 32, 21, 4],⟨areaIndex (0,7,8),true,(135283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[95, 10, 113, 12, 16, 18],⟨areaIndex (2,3,8),false,(497231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[96, 11, 114, 13, 126, 56],⟨areaIndex (2,5,8),true,(93817/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(93817/500000)⟩, ⟨areaIndex (2,3,8),false,(497231/1000000)⟩, ⟨areaIndex (0,7,8),true,(135283/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(121323/500000)⟩, ⟨areaIndex (2,5,7),true,(73973/500000)⟩, ⟨areaIndex (0,2,7),true,(3157/20000)⟩,
   ⟨areaIndex (3,7,9),true,(21327/200000)⟩, ⟨areaIndex (0,5,7),true,(94013/1000000)⟩, ⟨areaIndex (0,1,7),true,(5789/40000)⟩,
   ⟨areaIndex (5,7,8),true,(114959/1000000)⟩, ⟨areaIndex (3,7,8),true,(2963/20000)⟩, ⟨areaIndex (3,5,7),true,(16847/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[2, 120],⟨areaIndex (0,2,4),true,(735133/1000000)⟩⟩, .regular ⟨.polynomial 21,[121, 10],⟨areaIndex (2,4,5),true,(714809/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 37, 128],⟨areaIndex (0,2,3),true,(367173/1000000)⟩⟩, .regular ⟨.polynomial 23,[108, 6, 139],⟨areaIndex (2,4,8),false,(545931/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[40, 140, 18],⟨areaIndex (0,3,4),true,(17099/50000)⟩⟩, .regular ⟨.polynomial 25,[131, 125, 15],⟨areaIndex (2,3,8),true,(6683/20000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 23, 37],⟨areaIndex (2,5,9),true,(185471/500000)⟩⟩, .regular ⟨.polynomial 1,[21, 122, 19],⟨areaIndex (3,4,5),true,(163139/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 128, 11, 130, 4],⟨areaIndex (0,2,7),true,(33313/200000)⟩⟩, .regular ⟨.polynomial 29,[52, 2, 133, 7, 29],⟨areaIndex (2,4,9),true,(21261/125000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 130, 132, 10, 6],⟨areaIndex (2,5,7),true,(38433/250000)⟩⟩, .regular ⟨.polynomial 31,[8, 127, 6, 135, 29],⟨areaIndex (0,3,9),true,(111779/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(111779/500000)⟩, ⟨areaIndex (2,5,7),true,(38433/250000)⟩, ⟨areaIndex (2,4,9),true,(21261/125000)⟩,
   ⟨areaIndex (0,2,7),true,(33313/200000)⟩, ⟨areaIndex (3,4,5),true,(163139/500000)⟩, ⟨areaIndex (2,5,9),true,(185471/500000)⟩,
   ⟨areaIndex (2,3,8),true,(6683/20000)⟩, ⟨areaIndex (0,3,4),true,(17099/50000)⟩, ⟨areaIndex (2,4,8),false,(545931/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(367173/1000000)⟩, ⟨areaIndex (2,4,5),true,(714809/1000000)⟩, ⟨areaIndex (0,2,4),true,(735133/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 2,[139, 128, 136, 4, 30],⟨areaIndex (3,5,9),true,(233989/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 129, 137, 27, 31],⟨areaIndex (3,8,9),true,(145517/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[116, 32, 13, 130, 9],⟨areaIndex (2,4,9),false,(559329/1000000)⟩⟩, .regular ⟨.polynomial 3,[153, 38, 151, 13, 120],⟨areaIndex (4,5,8),true,(106863/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 132, 6, 8, 112],⟨areaIndex (2,3,4),true,(72167/500000)⟩⟩, .regular ⟨.polynomial 33,[159, 132, 151, 144, 33],⟨areaIndex (0,3,5),true,(52549/500000)⟩⟩,
   .regular ⟨.polynomial 4,[145, 2, 16, 133, 115],⟨areaIndex (2,5,8),true,(94967/500000)⟩⟩, .regular ⟨.polynomial 5,[13, 3, 42, 134, 35],⟨areaIndex (3,4,8),true,(140859/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 43, 135, 19, 154, 3, 39],⟨areaIndex (0,3,8),true,(26121/200000)⟩⟩, .regular ⟨.polynomial 37,[27, 24, 154, 15, 9, 141, 36],⟨areaIndex (0,3,7),true,(1321/10000)⟩⟩,
   .regular ⟨.polynomial 45,[144, 137, 142, 14, 45, 33, 42],⟨areaIndex (4,7,8),true,(130707/1000000)⟩⟩, .regular ⟨.polynomial 38,[139, 4, 13, 138, 147, 7, 41],⟨areaIndex (5,8,9),true,(147183/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(147183/1000000)⟩, ⟨areaIndex (4,7,8),true,(130707/1000000)⟩, ⟨areaIndex (0,3,7),true,(1321/10000)⟩,
   ⟨areaIndex (0,3,8),true,(26121/200000)⟩, ⟨areaIndex (3,4,8),true,(140859/1000000)⟩, ⟨areaIndex (2,5,8),true,(94967/500000)⟩,
   ⟨areaIndex (0,3,5),true,(52549/500000)⟩, ⟨areaIndex (2,3,4),true,(72167/500000)⟩, ⟨areaIndex (4,5,8),true,(106863/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(559329/1000000)⟩, ⟨areaIndex (3,8,9),true,(145517/1000000)⟩, ⟨areaIndex (3,5,9),true,(233989/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 11,[22, 157, 162, 41, 166, 54, 129],⟨areaIndex (5,7,9),true,(21173/200000)⟩⟩, .regular ⟨.polynomial 39,[8, 0, 17, 42, 23, 31, 45],⟨areaIndex (4,7,9),true,(192247/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 4, 156],⟨areaIndex (0,1,3),true,(14793/40000)⟩⟩, .regular ⟨.polynomial 12,[18, 5, 153],⟨areaIndex (0,2,3),true,(78333/200000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 161, 45],⟨areaIndex (0,2,9),true,(381349/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 165, 9],⟨areaIndex (0,3,4),true,(22779/62500)⟩⟩,
   .regular ⟨.polynomial 41,[166, 32, 7],⟨areaIndex (0,4,7),true,(35899/100000)⟩⟩, .regular ⟨.polynomial 42,[153, 151, 8],⟨areaIndex (2,4,8),true,(316707/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 147, 16],⟨areaIndex (3,4,5),true,(170361/500000)⟩⟩, .regular ⟨.polynomial 17,[17, 10, 42],⟨areaIndex (4,5,7),true,(352529/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,5),false,(329639/500000)⟩⟩, .regular ⟨.polynomial 19,[18],⟨areaIndex (2,4,5),false,(427833/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(427833/500000)⟩, ⟨areaIndex (2,3,5),false,(329639/500000)⟩, ⟨areaIndex (4,5,7),true,(352529/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(170361/500000)⟩, ⟨areaIndex (2,4,8),true,(316707/1000000)⟩, ⟨areaIndex (0,4,7),true,(35899/100000)⟩,
   ⟨areaIndex (0,3,4),true,(22779/62500)⟩, ⟨areaIndex (0,2,9),true,(381349/1000000)⟩, ⟨areaIndex (0,2,3),true,(78333/200000)⟩,
   ⟨areaIndex (0,1,3),true,(14793/40000)⟩, ⟨areaIndex (4,7,9),true,(192247/1000000)⟩, ⟨areaIndex (5,7,9),true,(21173/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 19,[34],⟨areaIndex (2,3,4),false,(285191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[145, 167, 15, 45, 8, 168, 161],⟨areaIndex (2,7,9),true,(1929/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[143, 6, 174, 41, 180, 2],⟨areaIndex (2,5,8),false,(424591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[144, 7, 175, 42, 143, 24],⟨areaIndex (2,8,9),false,(291861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[145, 8, 176, 43, 10, 23],⟨areaIndex (3,4,8),true,(1827/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[146, 9, 177, 44, 179, 39],⟨areaIndex (4,5,8),true,(108817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[146, 4, 175, 33, 24, 169, 29],⟨areaIndex (3,5,7),true,(17769/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[147, 5, 176, 34, 22, 37, 29],⟨areaIndex (3,7,8),true,(8073/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[148, 6, 177, 35, 178, 25, 20],⟨areaIndex (5,7,8),true,(59497/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 2, 34, 171, 193, 18, 191],⟨areaIndex (0,1,7),true,(3151/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[47, 2, 166, 172, 188, 28, 180],⟨areaIndex (0,5,7),true,(47631/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 13, 36, 169, 171, 163, 34],⟨areaIndex (3,7,9),true,(108323/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(108323/1000000)⟩, ⟨areaIndex (0,5,7),true,(47631/500000)⟩, ⟨areaIndex (0,1,7),true,(3151/20000)⟩,
   ⟨areaIndex (5,7,8),true,(59497/500000)⟩, ⟨areaIndex (3,7,8),true,(8073/50000)⟩, ⟨areaIndex (3,5,7),true,(17769/100000)⟩,
   ⟨areaIndex (4,5,8),true,(108817/1000000)⟩, ⟨areaIndex (3,4,8),true,(1827/12500)⟩, ⟨areaIndex (2,8,9),false,(291861/500000)⟩,
   ⟨areaIndex (2,5,8),false,(424591/1000000)⟩, ⟨areaIndex (2,7,9),true,(1929/15625)⟩, ⟨areaIndex (2,3,4),false,(285191/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[44, 25, 168, 170, 46, 29],⟨areaIndex (2,5,7),true,(38531/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[146, 7, 164, 8, 21, 48, 191],⟨areaIndex (0,2,8),true,(125449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[147, 8, 165, 9, 28, 19, 3],⟨areaIndex (0,7,8),true,(3603/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[148, 9, 166, 10, 14, 16],⟨areaIndex (2,3,8),false,(238437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[149, 10, 167, 11, 35, 16],⟨areaIndex (2,4,8),false,(533093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[150, 11, 168, 12, 180, 51],⟨areaIndex (2,5,8),true,(95663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[151, 12, 169, 13, 6, 28, 29],⟨areaIndex (7,8,9),true,(60039/500000)⟩⟩, .regular ⟨.polynomial 20,[4, 175],⟨areaIndex (0,2,4),true,(74397/100000)⟩⟩,
   .regular ⟨.polynomial 21,[176, 11],⟨areaIndex (2,4,5),true,(179711/250000)⟩⟩, .regular ⟨.polynomial 46,[48, 190, 19],⟨areaIndex (0,2,9),true,(383021/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[37, 194, 17],⟨areaIndex (0,3,4),true,(73953/200000)⟩⟩, .regular ⟨.polynomial 47,[185, 10, 16],⟨areaIndex (2,3,5),true,(212407/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(212407/500000)⟩, ⟨areaIndex (0,3,4),true,(73953/200000)⟩, ⟨areaIndex (0,2,9),true,(383021/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(179711/250000)⟩, ⟨areaIndex (0,2,4),true,(74397/100000)⟩, ⟨areaIndex (7,8,9),true,(60039/500000)⟩,
   ⟨areaIndex (2,5,8),true,(95663/500000)⟩, ⟨areaIndex (2,4,8),false,(533093/1000000)⟩, ⟨areaIndex (2,3,8),false,(238437/500000)⟩,
   ⟨areaIndex (0,7,8),true,(3603/25000)⟩, ⟨areaIndex (0,2,8),true,(125449/500000)⟩, ⟨areaIndex (2,5,7),true,(38531/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[186, 180, 16],⟨areaIndex (2,3,8),true,(17373/50000)⟩⟩, .regular ⟨.polynomial 26,[12, 23, 36],⟨areaIndex (2,5,9),true,(76689/200000)⟩⟩,
   .regular ⟨.polynomial 48,[182, 24, 7],⟨areaIndex (2,8,9),true,(168267/500000)⟩⟩, .regular ⟨.polynomial 1,[22, 178, 21],⟨areaIndex (3,4,5),true,(347977/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[212, 202, 210, 8, 171],⟨areaIndex (0,2,5),true,(46577/500000)⟩⟩, .regular ⟨.polynomial 50,[213, 55, 9, 196, 169],⟨areaIndex (1,2,4),true,(122489/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 186, 16, 188, 13],⟨areaIndex (0,2,7),true,(86779/500000)⟩⟩, .regular ⟨.polynomial 29,[50, 5, 191, 10, 32],⟨areaIndex (2,4,9),true,(185349/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 188, 190, 14, 15],⟨areaIndex (2,5,7),true,(79391/500000)⟩⟩, .regular ⟨.polynomial 31,[41, 185, 10, 193, 32],⟨areaIndex (0,3,9),true,(2483/10000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 186, 194, 6, 33],⟨areaIndex (3,5,9),true,(50401/200000)⟩⟩, .regular ⟨.polynomial 43,[10, 187, 195, 30, 34],⟨areaIndex (3,8,9),true,(20121/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(20121/125000)⟩, ⟨areaIndex (3,5,9),true,(50401/200000)⟩, ⟨areaIndex (0,3,9),true,(2483/10000)⟩,
   ⟨areaIndex (2,5,7),true,(79391/500000)⟩, ⟨areaIndex (2,4,9),true,(185349/1000000)⟩, ⟨areaIndex (0,2,7),true,(86779/500000)⟩,
   ⟨areaIndex (1,2,4),true,(122489/1000000)⟩, ⟨areaIndex (0,2,5),true,(46577/500000)⟩, ⟨areaIndex (3,4,5),true,(347977/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(168267/500000)⟩, ⟨areaIndex (2,5,9),true,(76689/200000)⟩, ⟨areaIndex (2,3,8),true,(17373/50000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 44,[16, 188, 13, 4, 174],⟨areaIndex (2,3,4),true,(156481/1000000)⟩⟩, .regular ⟨.polynomial 3,[211, 41, 209, 16, 178],⟨areaIndex (4,5,8),true,(109243/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 189, 208, 14, 35],⟨areaIndex (0,3,5),true,(28363/250000)⟩⟩, .regular ⟨.polynomial 5,[14, 1, 43, 190, 36],⟨areaIndex (3,4,8),true,(158767/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[52, 20, 13, 214, 14, 212, 178],⟨areaIndex (2,5,8),true,(25061/125000)⟩⟩, .regular ⟨.polynomial 6,[2, 45, 192, 21, 211, 4, 41],⟨areaIndex (0,3,8),true,(139859/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 40, 194, 11, 8, 200, 180],⟨areaIndex (2,3,7),true,(48221/500000)⟩⟩, .regular ⟨.polynomial 37,[31, 29, 212, 18, 9, 199, 39],⟨areaIndex (0,3,7),true,(141477/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[30, 9, 17, 5, 22, 195, 45],⟨areaIndex (0,8,9),true,(207847/1000000)⟩⟩, .regular ⟨.polynomial 45,[203, 196, 201, 17, 49, 38, 46],⟨areaIndex (4,7,8),true,(29513/200000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 50, 20, 6, 206, 8, 47],⟨areaIndex (4,8,9),true,(22881/100000)⟩⟩, .regular ⟨.polynomial 38,[199, 6, 15, 198, 207, 9, 46],⟨areaIndex (5,8,9),true,(40361/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(40361/250000)⟩, ⟨areaIndex (4,8,9),true,(22881/100000)⟩, ⟨areaIndex (4,7,8),true,(29513/200000)⟩,
   ⟨areaIndex (0,8,9),true,(207847/1000000)⟩, ⟨areaIndex (0,3,7),true,(141477/1000000)⟩, ⟨areaIndex (2,3,7),true,(48221/500000)⟩,
   ⟨areaIndex (0,3,8),true,(139859/1000000)⟩, ⟨areaIndex (2,5,8),true,(25061/125000)⟩, ⟨areaIndex (3,4,8),true,(158767/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(28363/250000)⟩, ⟨areaIndex (4,5,8),true,(109243/1000000)⟩, ⟨areaIndex (2,3,4),true,(156481/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[27, 217, 222, 46, 19, 58, 189],⟨areaIndex (5,7,9),true,(10917/100000)⟩⟩, .regular ⟨.polynomial 39,[12, 0, 21, 47, 28, 37, 50],⟨areaIndex (4,7,9),true,(209183/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[40, 6, 216],⟨areaIndex (0,1,3),true,(392027/1000000)⟩⟩, .regular ⟨.polynomial 12,[20, 7, 8],⟨areaIndex (0,2,3),true,(411477/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 221, 50],⟨areaIndex (0,2,9),true,(195007/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 225, 13],⟨areaIndex (0,3,4),true,(195813/500000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 21, 47],⟨areaIndex (2,3,5),true,(216457/500000)⟩⟩, .regular ⟨.polynomial 56,[12, 211, 47],⟨areaIndex (2,3,8),true,(175451/500000)⟩⟩,
   .regular ⟨.polynomial 42,[214, 212, 10],⟨areaIndex (2,4,8),true,(66713/200000)⟩⟩, .regular ⟨.polynomial 16,[17, 208, 19],⟨areaIndex (3,4,5),true,(36101/100000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,3,5),false,(63899/100000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (3,4,5),false,(283543/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(283543/500000)⟩, ⟨areaIndex (2,3,5),false,(63899/100000)⟩, ⟨areaIndex (3,4,5),true,(36101/100000)⟩,
   ⟨areaIndex (2,4,8),true,(66713/200000)⟩, ⟨areaIndex (2,3,8),true,(175451/500000)⟩, ⟨areaIndex (2,3,5),true,(216457/500000)⟩,
   ⟨areaIndex (0,3,4),true,(195813/500000)⟩, ⟨areaIndex (0,2,9),true,(195007/500000)⟩, ⟨areaIndex (0,2,3),true,(411477/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(392027/1000000)⟩, ⟨areaIndex (4,7,9),true,(209183/1000000)⟩, ⟨areaIndex (5,7,9),true,(10917/100000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 19,[23],⟨areaIndex (2,4,5),false,(843519/1000000)⟩⟩, .regular ⟨.polynomial 19,[40],⟨areaIndex (2,3,4),false,(70289/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[206, 228, 18, 52, 9, 229, 222],⟨areaIndex (2,7,9),true,(124371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[204, 6, 235, 49, 9, 26],⟨areaIndex (3,4,8),true,(10293/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[205, 7, 236, 50, 238, 43],⟨areaIndex (4,5,8),true,(111021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[205, 2, 234, 34, 26, 10, 30],⟨areaIndex (3,5,7),true,(190911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[206, 3, 235, 35, 24, 10, 30],⟨areaIndex (3,7,8),true,(86709/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[207, 4, 236, 36, 237, 26, 19],⟨areaIndex (5,7,8),true,(3113/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[206, 21, 23, 240, 252, 38, 235],⟨areaIndex (1,2,8),true,(99963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 3, 36, 26, 253, 18, 251],⟨areaIndex (0,1,7),true,(20913/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[54, 3, 226, 27, 50, 16, 242],⟨areaIndex (0,4,7),true,(387967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[55, 4, 227, 28, 42, 32, 241],⟨areaIndex (0,5,7),true,(24261/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(24261/250000)⟩, ⟨areaIndex (0,4,7),true,(387967/1000000)⟩, ⟨areaIndex (0,1,7),true,(20913/125000)⟩,
   ⟨areaIndex (1,2,8),true,(99963/1000000)⟩, ⟨areaIndex (5,7,8),true,(3113/25000)⟩, ⟨areaIndex (3,7,8),true,(86709/500000)⟩,
   ⟨areaIndex (3,5,7),true,(190911/1000000)⟩, ⟨areaIndex (4,5,8),true,(111021/1000000)⟩, ⟨areaIndex (3,4,8),true,(10293/62500)⟩,
   ⟨areaIndex (2,7,9),true,(124371/1000000)⟩, ⟨areaIndex (2,3,4),false,(70289/250000)⟩, ⟨areaIndex (2,4,5),false,(843519/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[56, 5, 228, 29, 51, 14, 7],⟨areaIndex (4,5,7),true,(95203/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,8, false⟩,[57, 6, 229, 30, 16, 9],⟨areaIndex (4,7,8),true,(7671/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 1, 41, 232, 234, 226, 39],⟨areaIndex (3,7,9),true,(11053/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[14, 10, 34, 18, 14],⟨areaIndex (2,4,8),false,(53201/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 11, 35, 19, 15],⟨areaIndex (2,5,8),false,(398933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 3, 233, 235, 57, 63],⟨areaIndex (0,2,7),true,(173911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 4, 234, 236, 57, 37],⟨areaIndex (2,5,7),true,(160707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[3, 5, 235, 237, 20, 21, 230],⟨areaIndex (3,5,7),false,(10507/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[20, 15, 231, 16, 28, 60, 51],⟨areaIndex (0,2,8),true,(65551/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[21, 16, 232, 17, 37, 10, 9],⟨areaIndex (0,7,8),true,(153453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[22, 17, 233, 18, 20, 23],⟨areaIndex (2,3,8),false,(455209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[23, 18, 234, 19, 46, 22],⟨areaIndex (2,4,8),false,(509411/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(509411/1000000)⟩, ⟨areaIndex (2,3,8),false,(455209/1000000)⟩, ⟨areaIndex (0,7,8),true,(153453/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(65551/250000)⟩, ⟨areaIndex (3,5,7),false,(10507/31250)⟩, ⟨areaIndex (2,5,7),true,(160707/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(173911/1000000)⟩, ⟨areaIndex (2,5,8),false,(398933/1000000)⟩, ⟨areaIndex (2,4,8),false,(53201/100000)⟩,
   ⟨areaIndex (3,7,9),true,(11053/100000)⟩, ⟨areaIndex (4,7,8),true,(7671/50000)⟩, ⟨areaIndex (4,5,7),true,(95203/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[24, 19, 235, 20, 29, 63],⟨areaIndex (2,5,8),true,(202641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[25, 20, 236, 21, 10, 35, 36],⟨areaIndex (7,8,9),true,(62919/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 242],⟨areaIndex (0,2,4),true,(753303/1000000)⟩⟩, .regular ⟨.polynomial 21,[243, 19],⟨areaIndex (2,4,5),true,(72437/100000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 44, 254],⟨areaIndex (0,1,3),true,(401781/1000000)⟩⟩, .regular ⟨.polynomial 22,[11, 45, 46],⟨areaIndex (0,2,3),true,(41183/100000)⟩⟩,
   .regular ⟨.polynomial 24,[48, 262, 26],⟨areaIndex (0,3,4),true,(397547/1000000)⟩⟩, .regular ⟨.polynomial 58,[263, 9, 17],⟨areaIndex (0,4,7),true,(399873/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[49, 13, 26],⟨areaIndex (2,3,5),true,(22403/50000)⟩⟩, .regular ⟨.polynomial 25,[50, 249, 26],⟨areaIndex (2,3,8),true,(18143/50000)⟩⟩,
   .regular ⟨.polynomial 59,[252, 250, 20],⟨areaIndex (2,4,8),true,(16971/50000)⟩⟩, .regular ⟨.polynomial 26,[16, 32, 46],⟨areaIndex (2,5,9),true,(49281/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(49281/125000)⟩, ⟨areaIndex (2,4,8),true,(16971/50000)⟩, ⟨areaIndex (2,3,8),true,(18143/50000)⟩,
   ⟨areaIndex (2,3,5),true,(22403/50000)⟩, ⟨areaIndex (0,4,7),true,(399873/1000000)⟩, ⟨areaIndex (0,3,4),true,(397547/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(41183/100000)⟩, ⟨areaIndex (0,1,3),true,(401781/1000000)⟩, ⟨areaIndex (2,4,5),true,(72437/100000)⟩,
   ⟨areaIndex (0,2,4),true,(753303/1000000)⟩, ⟨areaIndex (7,8,9),true,(62919/500000)⟩, ⟨areaIndex (2,5,8),true,(202641/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 48,[252, 33, 10],⟨areaIndex (2,8,9),true,(343209/1000000)⟩⟩, .regular ⟨.polynomial 1,[33, 248, 32],⟨areaIndex (3,4,5),true,(368709/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[33, 24, 30],⟨areaIndex (4,5,7),true,(388961/1000000)⟩⟩, .regular ⟨.polynomial 49,[283, 273, 281, 12, 242],⟨areaIndex (0,2,5),true,(94193/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 256, 19, 258, 16],⟨areaIndex (0,2,7),true,(92697/500000)⟩⟩, .regular ⟨.polynomial 29,[64, 5, 261, 13, 42],⟨areaIndex (2,4,9),true,(201973/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 258, 260, 17, 18],⟨areaIndex (2,5,7),true,(84619/500000)⟩⟩, .regular ⟨.polynomial 31,[13, 255, 12, 263, 41],⟨areaIndex (0,3,9),true,(267723/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 256, 264, 6, 42],⟨areaIndex (3,5,9),true,(33771/125000)⟩⟩, .regular ⟨.polynomial 43,[11, 257, 265, 41, 43],⟨areaIndex (3,8,9),true,(349/2000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 258, 15, 4, 244],⟨areaIndex (2,3,4),true,(85413/500000)⟩⟩, .regular ⟨.polynomial 44,[245, 45, 20, 259, 16],⟨areaIndex (2,4,9),false,(223117/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(223117/500000)⟩, ⟨areaIndex (2,3,4),true,(85413/500000)⟩, ⟨areaIndex (3,8,9),true,(349/2000)⟩,
   ⟨areaIndex (3,5,9),true,(33771/125000)⟩, ⟨areaIndex (0,3,9),true,(267723/1000000)⟩, ⟨areaIndex (2,5,7),true,(84619/500000)⟩,
   ⟨areaIndex (2,4,9),true,(201973/1000000)⟩, ⟨areaIndex (0,2,7),true,(92697/500000)⟩, ⟨areaIndex (0,2,5),true,(94193/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(388961/1000000)⟩, ⟨areaIndex (3,4,5),true,(368709/1000000)⟩, ⟨areaIndex (2,8,9),true,(343209/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 3,[282, 13, 280, 20, 249],⟨areaIndex (4,5,8),true,(56111/500000)⟩⟩, .regular ⟨.polynomial 33,[9, 260, 279, 16, 32],⟨areaIndex (0,3,5),true,(126411/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[10, 62, 280, 14, 33],⟨areaIndex (0,5,9),true,(65013/500000)⟩⟩, .regular ⟨.polynomial 5,[17, 2, 16, 262, 34],⟨areaIndex (3,4,8),true,(453/2500)⟩⟩,
   .regular ⟨.polynomial 51,[64, 25, 15, 286, 16, 284, 250],⟨areaIndex (2,5,8),true,(108051/500000)⟩⟩, .regular ⟨.polynomial 62,[6, 282, 265, 12, 273, 21, 5],⟨areaIndex (0,3,7),true,(157577/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 19, 265, 27, 284, 7, 53],⟨areaIndex (0,3,8),true,(152753/1000000)⟩⟩, .regular ⟨.polynomial 63,[43, 13, 284, 27, 4, 273, 256],⟨areaIndex (5,7,9),true,(22473/200000)⟩⟩,
   .regular ⟨.polynomial 52,[25, 53, 268, 15, 12, 274, 254],⟨areaIndex (2,3,7),true,(20811/200000)⟩⟩, .regular ⟨.polynomial 64,[28, 273, 283, 36, 3, 48, 34],⟨areaIndex (0,1,7),true,(10641/62500)⟩⟩,
   .regular ⟨.polynomial 9,[31, 269, 23, 8, 290, 25, 58],⟨areaIndex (0,2,8),true,(6817/25000)⟩⟩, .regular ⟨.polynomial 65,[27, 14, 69, 9, 288, 21, 257],⟨areaIndex (3,5,7),true,(191749/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(191749/1000000)⟩, ⟨areaIndex (0,2,8),true,(6817/25000)⟩, ⟨areaIndex (0,1,7),true,(10641/62500)⟩,
   ⟨areaIndex (2,3,7),true,(20811/200000)⟩, ⟨areaIndex (5,7,9),true,(22473/200000)⟩, ⟨areaIndex (0,3,8),true,(152753/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(157577/1000000)⟩, ⟨areaIndex (2,5,8),true,(108051/500000)⟩, ⟨areaIndex (3,4,8),true,(453/2500)⟩,
   ⟨areaIndex (0,5,9),true,(65013/500000)⟩, ⟨areaIndex (0,3,5),true,(126411/1000000)⟩, ⟨areaIndex (4,5,8),true,(56111/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[278, 271, 276, 22, 25, 0, 61],⟨areaIndex (4,7,8),true,(169051/1000000)⟩⟩, .regular ⟨.polynomial 66,[14, 5, 273, 18, 281, 22, 41],⟨areaIndex (2,4,9),true,(6609/31250)⟩⟩,
   .regular ⟨.polynomial 38,[274, 9, 0, 273, 282, 13, 60],⟨areaIndex (5,8,9),true,(178557/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 7, 25, 60, 35, 48, 64],⟨areaIndex (4,7,9),true,(113551/500000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 10, 7],⟨areaIndex (0,2,3),true,(223513/500000)⟩⟩, .regular ⟨.polynomial 67,[266, 24, 283],⟨areaIndex (0,4,7),false,(603183/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[25, 295, 63],⟨areaIndex (0,2,9),true,(80553/200000)⟩⟩, .regular ⟨.polynomial 15,[12, 299, 15],⟨areaIndex (0,3,4),true,(426953/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 25, 8],⟨areaIndex (2,3,5),true,(232521/500000)⟩⟩, .regular ⟨.polynomial 56,[12, 285, 62],⟨areaIndex (2,3,8),true,(370473/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[288, 286, 9],⟨areaIndex (2,4,8),true,(355051/1000000)⟩⟩, .regular ⟨.polynomial 16,[19, 282, 22],⟨areaIndex (3,4,5),true,(193211/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(193211/500000)⟩, ⟨areaIndex (2,4,8),true,(355051/1000000)⟩, ⟨areaIndex (2,3,8),true,(370473/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(232521/500000)⟩, ⟨areaIndex (0,3,4),true,(426953/1000000)⟩, ⟨areaIndex (0,2,9),true,(80553/200000)⟩,
   ⟨areaIndex (0,4,7),false,(603183/1000000)⟩, ⟨areaIndex (0,2,3),true,(223513/500000)⟩, ⟨areaIndex (4,7,9),true,(113551/500000)⟩,
   ⟨areaIndex (5,8,9),true,(178557/1000000)⟩, ⟨areaIndex (2,4,9),true,(6609/31250)⟩, ⟨areaIndex (4,7,8),true,(169051/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 16,[72, 283, 23],⟨areaIndex (3,4,8),false,(45233/125000)⟩⟩, .support 68 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [5, 7] ⟨areaIndex (3,4,7),true,(43803/250000)⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,5),false,(306789/500000)⟩⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (3,4,5),false,(267479/500000)⟩⟩,
   .regular ⟨.polynomial 19,[29],⟨areaIndex (2,4,5),false,(414587/500000)⟩⟩, .regular ⟨.polynomial 19,[49],⟨areaIndex (2,3,4),false,(27563/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[282, 304, 24, 20, 11, 305, 298],⟨areaIndex (2,7,9),true,(62859/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[280, 8, 311, 20, 280],⟨areaIndex (0,2,8),false,(216763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[281, 9, 312, 21, 12, 33],⟨areaIndex (3,4,8),true,(94987/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[282, 10, 313, 22, 315, 53],⟨areaIndex (4,5,8),true,(113871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[282, 3, 311, 41, 32, 13, 37],⟨areaIndex (3,5,7),true,(13137/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[283, 4, 312, 42, 28, 13, 37],⟨areaIndex (3,7,8),true,(93869/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(93869/500000)⟩, ⟨areaIndex (3,5,7),true,(13137/62500)⟩, ⟨areaIndex (4,5,8),true,(113871/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(94987/500000)⟩, ⟨areaIndex (0,2,8),false,(216763/500000)⟩, ⟨areaIndex (2,7,9),true,(62859/500000)⟩,
   ⟨areaIndex (2,3,4),false,(27563/100000)⟩, ⟨areaIndex (2,4,5),false,(414587/500000)⟩, ⟨areaIndex (3,4,5),false,(267479/500000)⟩,
   ⟨areaIndex (2,3,5),false,(306789/500000)⟩, ⟨areaIndex (3,4,7),true,(43803/250000)⟩, ⟨areaIndex (3,4,8),false,(45233/125000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[284, 5, 313, 43, 314, 31, 21],⟨areaIndex (5,7,8),true,(132351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[62, 1, 301, 28, 58, 17, 317],⟨areaIndex (0,4,7),true,(8671/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[63, 2, 302, 29, 46, 36, 316],⟨areaIndex (0,5,7),true,(100317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[64, 3, 303, 30, 9, 14],⟨areaIndex (3,4,7),false,(25237/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[65, 4, 304, 31, 60, 16, 6],⟨areaIndex (4,5,7),true,(52667/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,8, false⟩,[66, 5, 305, 32, 18, 8],⟨areaIndex (4,7,8),true,(92621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 1, 47, 308, 310, 302, 45],⟨areaIndex (3,7,9),true,(112871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[14, 9, 38, 20, 14],⟨areaIndex (2,4,8),false,(499201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 10, 39, 21, 15],⟨areaIndex (2,5,8),false,(90063/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 3, 309, 311, 66, 34],⟨areaIndex (0,2,7),true,(95569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[2, 4, 310, 312, 14, 326],⟨areaIndex (0,7,8),false,(254671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 5, 311, 313, 67, 42],⟨areaIndex (2,5,7),true,(175207/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(175207/1000000)⟩, ⟨areaIndex (0,7,8),false,(254671/1000000)⟩, ⟨areaIndex (0,2,7),true,(95569/500000)⟩,
   ⟨areaIndex (2,5,8),false,(90063/250000)⟩, ⟨areaIndex (2,4,8),false,(499201/1000000)⟩, ⟨areaIndex (3,7,9),true,(112871/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(92621/500000)⟩, ⟨areaIndex (4,5,7),true,(52667/125000)⟩, ⟨areaIndex (3,4,7),false,(25237/100000)⟩,
   ⟨areaIndex (0,5,7),true,(100317/1000000)⟩, ⟨areaIndex (0,4,7),true,(8671/20000)⟩, ⟨areaIndex (5,7,8),true,(132351/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[4, 6, 312, 314, 21, 24, 307],⟨areaIndex (3,5,7),false,(295647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[21, 15, 308, 16, 32, 70, 57],⟨areaIndex (0,2,8),true,(7097/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[22, 16, 309, 17, 44, 12, 11],⟨areaIndex (0,7,8),true,(42609/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[23, 17, 310, 18, 21, 24],⟨areaIndex (2,3,8),false,(212111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[24, 18, 311, 19, 53, 23],⟨areaIndex (2,4,8),false,(472167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[25, 19, 312, 20, 32, 73],⟨areaIndex (2,5,8),true,(224917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,4, true⟩,[26, 20, 313, 21, 26],⟨areaIndex (3,4,8),false,(328087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, false⟩,[27, 21, 314, 22, 15, 6],⟨areaIndex (3,7,8),false,(225193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[28, 22, 315, 23, 316, 296],⟨areaIndex (4,8,9),false,(498483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[29, 23, 316, 24, 14, 41, 49],⟨areaIndex (7,8,9),true,(132419/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 322],⟨areaIndex (0,2,4),true,(385143/500000)⟩⟩, .regular ⟨.polynomial 21,[323, 22],⟨areaIndex (2,4,5),true,(732201/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(732201/1000000)⟩, ⟨areaIndex (0,2,4),true,(385143/500000)⟩, ⟨areaIndex (7,8,9),true,(132419/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(498483/1000000)⟩, ⟨areaIndex (3,7,8),false,(225193/1000000)⟩, ⟨areaIndex (3,4,8),false,(328087/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(224917/1000000)⟩, ⟨areaIndex (2,4,8),false,(472167/1000000)⟩, ⟨areaIndex (2,3,8),false,(212111/500000)⟩,
   ⟨areaIndex (0,7,8),true,(42609/250000)⟩, ⟨areaIndex (0,2,8),true,(7097/25000)⟩, ⟨areaIndex (3,5,7),false,(295647/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 22,[14, 54, 51],⟨areaIndex (0,2,3),true,(45277/100000)⟩⟩, .regular ⟨.polynomial 46,[15, 338, 30],⟨areaIndex (0,2,9),true,(6404/15625)⟩⟩,
   .regular ⟨.polynomial 24,[55, 342, 29],⟨areaIndex (0,3,4),true,(435727/1000000)⟩⟩, .regular ⟨.polynomial 47,[54, 15, 28],⟨areaIndex (2,3,5),true,(244727/500000)⟩⟩,
   .regular ⟨.polynomial 25,[55, 328, 28],⟨areaIndex (2,3,8),true,(384793/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 329, 29],⟨areaIndex (2,3,7),false,(35871/250000)⟩⟩,
   .regular ⟨.polynomial 59,[332, 330, 24],⟨areaIndex (2,4,8),true,(185621/500000)⟩⟩, .regular ⟨.polynomial 59,[14, 333, 331],⟨areaIndex (4,7,8),false,(286167/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 37, 60],⟨areaIndex (2,5,9),true,(41329/100000)⟩⟩, .regular ⟨.polynomial 48,[333, 38, 11],⟨areaIndex (2,8,9),true,(351137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[37, 329, 36],⟨areaIndex (3,4,5),true,(79369/200000)⟩⟩, .regular ⟨.polynomial 49,[363, 353, 361, 12, 322],⟨areaIndex (0,2,5),true,(96083/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(96083/1000000)⟩, ⟨areaIndex (3,4,5),true,(79369/200000)⟩, ⟨areaIndex (2,8,9),true,(351137/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(41329/100000)⟩, ⟨areaIndex (4,7,8),false,(286167/1000000)⟩, ⟨areaIndex (2,4,8),true,(185621/500000)⟩,
   ⟨areaIndex (2,3,7),false,(35871/250000)⟩, ⟨areaIndex (2,3,8),true,(384793/1000000)⟩, ⟨areaIndex (2,3,5),true,(244727/500000)⟩,
   ⟨areaIndex (0,3,4),true,(435727/1000000)⟩, ⟨areaIndex (0,2,9),true,(6404/15625)⟩, ⟨areaIndex (0,2,3),true,(45277/100000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 28,[13, 336, 22, 338, 19],⟨areaIndex (0,2,7),true,(12977/62500)⟩⟩, .regular ⟨.polynomial 29,[74, 4, 341, 13, 46],⟨areaIndex (2,4,9),true,(226043/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 338, 340, 20, 21],⟨areaIndex (2,5,7),true,(188517/1000000)⟩⟩, .regular ⟨.polynomial 31,[14, 335, 12, 343, 45],⟨areaIndex (0,3,9),true,(149893/500000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 336, 344, 5, 46],⟨areaIndex (3,5,9),true,(59809/200000)⟩⟩, .regular ⟨.polynomial 43,[12, 337, 345, 44, 47],⟨areaIndex (3,8,9),true,(193931/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 338, 15, 4, 324],⟨areaIndex (2,3,4),true,(193299/1000000)⟩⟩, .regular ⟨.polynomial 44,[325, 49, 20, 339, 16],⟨areaIndex (2,4,9),false,(196173/500000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 339, 358, 16, 35],⟨areaIndex (0,3,5),true,(151157/1000000)⟩⟩, .regular ⟨.polynomial 69,[0, 73, 42, 4, 32],⟨areaIndex (0,5,9),true,(158919/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[348, 46, 346, 56, 14],⟨areaIndex (2,3,7),true,(117953/1000000)⟩⟩, .regular ⟨.polynomial 70,[349, 47, 347, 57, 17],⟨areaIndex (4,7,8),true,(14703/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(14703/62500)⟩, ⟨areaIndex (2,3,7),true,(117953/1000000)⟩, ⟨areaIndex (0,5,9),true,(158919/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(151157/1000000)⟩, ⟨areaIndex (2,4,9),false,(196173/500000)⟩, ⟨areaIndex (2,3,4),true,(193299/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(193931/1000000)⟩, ⟨areaIndex (3,5,9),true,(59809/200000)⟩, ⟨areaIndex (0,3,9),true,(149893/500000)⟩,
   ⟨areaIndex (2,5,7),true,(188517/1000000)⟩, ⟨areaIndex (2,4,9),true,(226043/1000000)⟩, ⟨areaIndex (0,2,7),true,(12977/62500)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 71,[364, 47, 362, 0, 37],⟨areaIndex (4,5,8),true,(67119/500000)⟩⟩, .regular ⟨.polynomial 5,[20, 0, 18, 344, 30],⟨areaIndex (2,5,8),true,(16417/62500)⟩⟩,
   .regular ⟨.polynomial 5,[21, 1, 19, 345, 41],⟨areaIndex (3,4,8),true,(239219/1000000)⟩⟩, .regular ⟨.polynomial 72,[1, 9, 17, 346, 35],⟨areaIndex (5,8,9),true,(197057/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[5, 366, 52, 16, 352, 7, 36],⟨areaIndex (0,5,7),true,(25379/250000)⟩⟩, .regular ⟨.polynomial 74,[348, 27, 3, 13, 24, 7, 62],⟨areaIndex (0,8,9),true,(145061/500000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 23, 349, 31, 368, 11, 61],⟨areaIndex (0,3,8),true,(21969/125000)⟩⟩, .regular ⟨.polynomial 63,[2, 17, 368, 31, 9, 357, 340],⟨areaIndex (5,7,9),true,(30009/250000)⟩⟩,
   .regular ⟨.polynomial 52,[29, 61, 352, 19, 16, 358, 26],⟨areaIndex (0,4,9),true,(710661/1000000)⟩⟩, .regular ⟨.polynomial 75,[373, 62, 3, 359, 0, 357, 36],⟨areaIndex (0,2,7),true,(105083/500000)⟩⟩,
   .regular ⟨.polynomial 76,[23, 63, 17, 360, 354, 19, 28],⟨areaIndex (4,5,9),true,(165931/250000)⟩⟩, .regular ⟨.polynomial 77,[8, 64, 17, 361, 355, 359, 29],⟨areaIndex (4,8,9),true,(15823/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(15823/40000)⟩, ⟨areaIndex (4,5,9),true,(165931/250000)⟩, ⟨areaIndex (0,2,7),true,(105083/500000)⟩,
   ⟨areaIndex (0,4,9),true,(710661/1000000)⟩, ⟨areaIndex (5,7,9),true,(30009/250000)⟩, ⟨areaIndex (0,3,8),true,(21969/125000)⟩,
   ⟨areaIndex (0,8,9),true,(145061/500000)⟩, ⟨areaIndex (0,5,7),true,(25379/250000)⟩, ⟨areaIndex (5,8,9),true,(197057/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(239219/1000000)⟩, ⟨areaIndex (2,5,8),true,(16417/62500)⟩, ⟨areaIndex (4,5,8),true,(67119/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 78,[11, 65, 8, 362, 1, 360, 39],⟨areaIndex (2,5,7),true,(194447/1000000)⟩⟩, .regular ⟨.polynomial 9,[38, 356, 30, 16, 377, 33, 65],⟨areaIndex (3,4,5),true,(399679/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[4, 20, 67, 7, 375, 33, 42],⟨areaIndex (0,2,9),true,(219009/500000)⟩⟩, .regular ⟨.polynomial 80,[16, 14, 63, 39, 363, 1, 47],⟨areaIndex (4,5,7),true,(28061/62500)⟩⟩,
   .regular ⟨.polynomial 66,[21, 8, 360, 3, 368, 0, 51],⟨areaIndex (2,4,9),true,(280879/1000000)⟩⟩, .regular ⟨.polynomial 66,[21, 52, 22, 9, 361, 4, 1],⟨areaIndex (2,3,9),false,(104/625)⟩⟩,
   .regular ⟨.polynomial 81,[43, 14, 1, 380, 3, 17, 348],⟨areaIndex (2,5,8),true,(268947/1000000)⟩⟩, .regular ⟨.polynomial 38,[363, 0, 2, 362, 371, 18, 73],⟨areaIndex (5,8,9),true,(230809/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[21, 0, 368, 27, 39, 12, 48],⟨areaIndex (2,5,9),true,(224751/500000)⟩⟩, .regular ⟨.polynomial 83,[75, 3, 365],⟨areaIndex (2,4,9),false,(34903/100000)⟩⟩,
   .regular ⟨.polynomial 84,[77, 0, 1],⟨areaIndex (4,5,9),false,(364351/500000)⟩⟩, .regular ⟨.polynomial 85,[0, 11, 3],⟨areaIndex (4,5,8),false,(51159/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(51159/500000)⟩, ⟨areaIndex (4,5,9),false,(364351/500000)⟩, ⟨areaIndex (2,4,9),false,(34903/100000)⟩,
   ⟨areaIndex (2,5,9),true,(224751/500000)⟩, ⟨areaIndex (5,8,9),true,(230809/1000000)⟩, ⟨areaIndex (2,5,8),true,(268947/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(104/625)⟩, ⟨areaIndex (2,4,9),true,(280879/1000000)⟩, ⟨areaIndex (4,5,7),true,(28061/62500)⟩,
   ⟨areaIndex (0,2,9),true,(219009/500000)⟩, ⟨areaIndex (3,4,5),true,(399679/1000000)⟩, ⟨areaIndex (2,5,7),true,(194447/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 23) (u := 0)
    (index := areaIndex (4,5,8)) (low := (67119/500000))
    (high := (51159/500000)) hb29
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppmpStage0
