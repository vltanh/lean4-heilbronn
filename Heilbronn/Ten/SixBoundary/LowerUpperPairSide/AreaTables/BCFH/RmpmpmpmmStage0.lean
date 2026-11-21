module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((118821/500000),(763437/1000000)), ((119863/1000000),(667273/1000000)), ((21133/200000),(763429/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(180689/250000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(71171/125000)⟩,
   ⟨areaIndex (1,4,9),false,(855357076369/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(151828516159/200000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(48171483841/200000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(144642923631/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (855357076369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (48171483841/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (144642923631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,3,4) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨4,1,3,7,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 7 1 3 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 7 3 4 5 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 3 2 4 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 4 3 5 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 4 0 3 5 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 4 0 3 5 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 5 1 4 7 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 1 2 3 4

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,1,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,2,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,4,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-105741/100000),[(1,2,4)]), ((105741/100000),[(1,2,3)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 1 2 9 3 4 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[(1,3,4),(1,2,4)]), ((-105741/100000),[(1,3,4)]), ((105741/100000),[(2,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 1 2 9 3 4 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[(1,3,8),(0,1,3)]), ((-1023/1000),[(1,3,8)]), ((1023/1000),[(0,3,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[(0,3,7),(3,7,8)]), ((1023/1000),[(0,3,7)]), ((1023/1000),[(0,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 0) (c := 5) (d := 8) (e := 3) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,3)]), ((-1),[(0,1,2)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[(0,1,2),(1,2,8)]), ((-20164/15625),[(0,1,2)]), ((20164/15625),[(0,1,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 8)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 8) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 8) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .fan (0,1,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,2,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,3,4) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,4,7) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,2,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,2,4,7,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hbox hs,
   clause36_holds S hbox hs,
   clause37_holds S hbox hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 10],⟨areaIndex (3,7,8),false,(159293/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 46, 22],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 30, 22],⟨areaIndex (1,2,8),false,(294941/500000)⟩⟩, .regular ⟨.polynomial 3,[8, 35, 18],⟨areaIndex (1,4,7),false,(573143/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 36, 33],⟨areaIndex (3,4,7),false,(387143/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 33, 19],⟨areaIndex (1,3,8),false,(573143/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[43, 35, 42, 38, 11],⟨areaIndex (1,2,7),true,(59599/500000)⟩⟩, .regular ⟨.polynomial 6,[43, 38, 42, 41, 10],⟨areaIndex (1,2,3),true,(2358/15625)⟩⟩,
   .regular ⟨.polynomial 7,[40, 35, 39, 37, 13],⟨areaIndex (1,7,9),true,(59599/500000)⟩⟩, .regular ⟨.polynomial 8,[45, 32, 44, 35, 16],⟨areaIndex (2,4,9),true,(108869/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 27, 3, 30, 7],⟨areaIndex (2,4,7),true,(128207/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 24, 45, 34, 13],⟨areaIndex (1,3,9),true,(138007/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(138007/1000000)⟩, ⟨areaIndex (2,4,7),true,(128207/1000000)⟩, ⟨areaIndex (2,4,9),true,(108869/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(59599/500000)⟩, ⟨areaIndex (1,2,3),true,(2358/15625)⟩, ⟨areaIndex (1,2,7),true,(59599/500000)⟩,
   ⟨areaIndex (1,3,8),false,(573143/1000000)⟩, ⟨areaIndex (3,4,7),false,(387143/1000000)⟩, ⟨areaIndex (1,4,7),false,(573143/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(294941/500000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩, ⟨areaIndex (3,7,8),false,(159293/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[37, 25, 35, 28, 14],⟨areaIndex (3,5,9),true,(56757/500000)⟩⟩, .regular ⟨.polynomial 12,[62, 33, 60, 41, 19],⟨areaIndex (0,4,8),true,(50261/500000)⟩⟩,
   .regular ⟨.polynomial 13,[61, 24, 0, 3, 12],⟨areaIndex (2,4,8),true,(111317/1000000)⟩⟩, .regular ⟨.polynomial 14,[49, 4, 44, 41, 21],⟨areaIndex (3,4,7),true,(7863/50000)⟩⟩,
   .regular ⟨.polynomial 15,[52, 29, 50, 6, 19],⟨areaIndex (2,3,4),true,(163787/1000000)⟩⟩, .regular ⟨.polynomial 16,[47, 2, 45, 39, 23],⟨areaIndex (4,5,8),true,(117741/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[52, 28, 46, 2, 14],⟨areaIndex (3,4,8),true,(8633/62500)⟩⟩, .regular ⟨.polynomial 18,[22, 14, 48, 32, 53],⟨areaIndex (4,7,9),false,(54971/125000)⟩⟩,
   .regular ⟨.polynomial 19,[61, 11, 58, 49, 0],⟨areaIndex (0,1,7),true,(134623/1000000)⟩⟩, .regular ⟨.polynomial 20,[45, 31, 38, 2, 20],⟨areaIndex (2,4,8),true,(134939/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[56, 60, 35, 1, 10, 63, 25],⟨areaIndex (0,3,7),true,(33777/250000)⟩⟩, .regular ⟨.polynomial 22,[5, 0, 35, 64, 4, 63, 23],⟨areaIndex (0,7,8),true,(93659/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(93659/1000000)⟩, ⟨areaIndex (0,3,7),true,(33777/250000)⟩, ⟨areaIndex (2,4,8),true,(134939/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(134623/1000000)⟩, ⟨areaIndex (4,7,9),false,(54971/125000)⟩, ⟨areaIndex (3,4,8),true,(8633/62500)⟩,
   ⟨areaIndex (4,5,8),true,(117741/1000000)⟩, ⟨areaIndex (2,3,4),true,(163787/1000000)⟩, ⟨areaIndex (3,4,7),true,(7863/50000)⟩,
   ⟨areaIndex (2,4,8),true,(111317/1000000)⟩, ⟨areaIndex (0,4,8),true,(50261/500000)⟩, ⟨areaIndex (3,5,9),true,(56757/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[34, 16, 41, 58, 2, 56, 18],⟨areaIndex (2,4,7),true,(158993/1000000)⟩⟩, .regular ⟨.polynomial 24,[37, 52, 36, 55, 12, 53, 30],⟨areaIndex (5,8,9),true,(8027/62500)⟩⟩,
   .regular ⟨.polynomial 25,[69, 1, 66, 9, 3, 48, 35],⟨areaIndex (3,5,7),true,(140411/1000000)⟩⟩, .regular ⟨.polynomial 26,[70, 5, 39, 74, 66, 10, 28],⟨areaIndex (0,3,8),true,(4189/40000)⟩⟩,
   .regular ⟨.polynomial 27,[57, 40, 38, 61, 56, 1, 28],⟨areaIndex (1,7,8),true,(66511/500000)⟩⟩, .regular ⟨.polynomial 28,[35, 28, 12, 0, 63, 46, 39],⟨areaIndex (1,2,3),false,(400681/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 40, 13, 1, 64, 47, 36],⟨areaIndex (3,7,8),true,(64677/500000)⟩⟩, .regular ⟨.polynomial 29,[10, 8, 63],⟨areaIndex (0,1,3),true,(362731/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 18, 13],⟨areaIndex (0,3,4),true,(2747/8000)⟩⟩, .regular ⟨.polynomial 31,[19, 9, 43],⟨areaIndex (0,4,7),true,(287181/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 5, 51],⟨areaIndex (1,2,8),true,(17261/50000)⟩⟩, .regular ⟨.polynomial 33,[67, 6, 4],⟨areaIndex (1,3,8),true,(22211/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(22211/62500)⟩, ⟨areaIndex (1,2,8),true,(17261/50000)⟩, ⟨areaIndex (0,4,7),true,(287181/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(2747/8000)⟩, ⟨areaIndex (0,1,3),true,(362731/1000000)⟩, ⟨areaIndex (3,7,8),true,(64677/500000)⟩,
   ⟨areaIndex (1,2,3),false,(400681/1000000)⟩, ⟨areaIndex (1,7,8),true,(66511/500000)⟩, ⟨areaIndex (0,3,8),true,(4189/40000)⟩,
   ⟨areaIndex (3,5,7),true,(140411/1000000)⟩, ⟨areaIndex (5,8,9),true,(8027/62500)⟩, ⟨areaIndex (2,4,7),true,(158993/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[64, 7, 46],⟨areaIndex (1,4,7),true,(159511/500000)⟩⟩, .regular ⟨.polynomial 35,[4],⟨areaIndex (0,1,3),false,(5253/8000)⟩⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (0,3,4),false,(637269/1000000)⟩⟩, .regular ⟨.polynomial 36,[73],⟨areaIndex (0,1,4),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 37,[62],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .support 38 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (105741/100000)⟩ [77, 46] ⟨areaIndex (1,2,3),true,(195759/1000000)⟩,
   .support 39 ⟨areaIndex (1,3,4), areaIndex (1,2,4), areaIndex (2,3,4), (105741/100000)⟩ [76, 48] ⟨areaIndex (2,3,4),true,(46193/250000)⟩, .support 40 ⟨areaIndex (1,3,8), areaIndex (0,1,3), areaIndex (0,3,8), (1023/1000)⟩ [7, 5] ⟨areaIndex (0,3,8),true,(127273/1000000)⟩,
   .support 41 ⟨areaIndex (0,3,7), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [21, 43] ⟨areaIndex (0,7,8),true,(11407/100000)⟩, .regular ⟨.polynomial 42,[15],⟨areaIndex (0,1,2),false,(400681/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4],⟨areaIndex (1,2,5),true,(195759/1000000)⟩⟩, .regular ⟨.polynomial 44,[4],⟨areaIndex (2,4,5),false,(203807/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(203807/250000)⟩, ⟨areaIndex (1,2,5),true,(195759/1000000)⟩, ⟨areaIndex (0,1,2),false,(400681/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(11407/100000)⟩, ⟨areaIndex (0,3,8),true,(127273/1000000)⟩, ⟨areaIndex (2,3,4),true,(46193/250000)⟩,
   ⟨areaIndex (1,2,3),true,(195759/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (0,3,4),false,(637269/1000000)⟩, ⟨areaIndex (0,1,3),false,(5253/8000)⟩, ⟨areaIndex (1,4,7),true,(159511/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 44,[70],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[11, 81, 26, 28, 9, 10],⟨areaIndex (0,4,7),false,(478849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[12, 82, 27, 29, 94, 85, 73],⟨areaIndex (2,7,9),true,(119343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,1, true⟩,[60, 26, 17, 96, 5, 11],⟨areaIndex (0,1,7),false,(31843/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[60, 1, 90, 97, 91, 70, 26],⟨areaIndex (5,7,8),true,(122673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[3, 63, 8, 39, 13, 1],⟨areaIndex (0,1,8),false,(2029/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[4, 64, 9, 40, 101, 29],⟨areaIndex (2,4,8),true,(84081/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,4, true⟩,[61, 30, 18, 48, 104, 102],⟨areaIndex (0,4,7),true,(157497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,4,5, false⟩,[62, 31, 19, 49, 86, 78],⟨areaIndex (4,5,7),true,(33471/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,4, true⟩,[63, 2, 85, 22, 106, 104],⟨areaIndex (0,4,8),true,(57267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,2, true⟩,[64, 3, 86, 23, 64],⟨areaIndex (1,2,8),false,(3217/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[65, 4, 87, 24, 12, 11],⟨areaIndex (2,5,8),false,(249197/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(249197/500000)⟩, ⟨areaIndex (1,2,8),false,(3217/6250)⟩, ⟨areaIndex (0,4,8),true,(57267/500000)⟩,
   ⟨areaIndex (4,5,7),true,(33471/100000)⟩, ⟨areaIndex (0,4,7),true,(157497/500000)⟩, ⟨areaIndex (2,4,8),true,(84081/500000)⟩,
   ⟨areaIndex (0,1,8),false,(2029/8000)⟩, ⟨areaIndex (5,7,8),true,(122673/1000000)⟩, ⟨areaIndex (0,1,7),false,(31843/100000)⟩,
   ⟨areaIndex (2,7,9),true,(119343/1000000)⟩, ⟨areaIndex (0,4,7),false,(478849/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[66, 5, 88, 25, 94, 17],⟨areaIndex (3,4,8),true,(86281/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[67, 6, 89, 26, 91, 83],⟨areaIndex (4,5,8),true,(135387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,1, true⟩,[3, 79, 33, 55, 16, 8],⟨areaIndex (0,1,7),false,(294231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,2, true⟩,[4, 80, 34, 56, 4],⟨areaIndex (1,2,7),false,(144349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[5, 81, 35, 57, 100, 9],⟨areaIndex (2,4,7),true,(32867/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[6, 82, 36, 58, 18, 5],⟨areaIndex (2,5,7),false,(61043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[7, 83, 37, 59, 100, 23, 5],⟨areaIndex (3,4,7),true,(269931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,1, false⟩,[72, 0, 30, 99, 35, 116],⟨areaIndex (0,1,7),true,(170153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[73, 1, 31, 100, 28, 29],⟨areaIndex (0,4,7),false,(441409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, false⟩,[74, 2, 32, 101, 27, 105],⟨areaIndex (1,2,7),true,(33457/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[75, 3, 33, 102, 75],⟨areaIndex (1,4,7),false,(99053/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[76, 4, 34, 103, 59, 98],⟨areaIndex (1,7,9),true,(28603/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(28603/200000)⟩, ⟨areaIndex (1,4,7),false,(99053/250000)⟩, ⟨areaIndex (1,2,7),true,(33457/200000)⟩,
   ⟨areaIndex (0,4,7),false,(441409/1000000)⟩, ⟨areaIndex (0,1,7),true,(170153/1000000)⟩, ⟨areaIndex (3,4,7),true,(269931/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(61043/250000)⟩, ⟨areaIndex (2,4,7),true,(32867/200000)⟩, ⟨areaIndex (1,2,7),false,(144349/500000)⟩,
   ⟨areaIndex (0,1,7),false,(294231/1000000)⟩, ⟨areaIndex (4,5,8),true,(135387/1000000)⟩, ⟨areaIndex (3,4,8),true,(86281/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[77, 5, 35, 104, 77],⟨areaIndex (3,4,7),false,(347121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[78, 6, 36, 105, 76, 86],⟨areaIndex (4,7,9),false,(352033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[3, 84, 45, 102, 34, 11],⟨areaIndex (0,1,8),false,(231413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,2, true⟩,[4, 85, 46, 103, 81, 11],⟨areaIndex (1,2,8),false,(119853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[5, 86, 47, 104, 112, 11],⟨areaIndex (2,4,8),true,(20147/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,5, false⟩,[6, 87, 48, 105, 30, 29, 11],⟨areaIndex (2,5,8),false,(443887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[7, 88, 49, 106, 112, 11],⟨areaIndex (3,4,8),true,(14141/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,7,9, true⟩,[8, 89, 50, 107, 7, 5],⟨areaIndex (7,8,9),false,(38301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[32, 23, 99, 15, 127, 126],⟨areaIndex (0,2,7),true,(97917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 28, 98, 100, 103, 4],⟨areaIndex (2,4,7),true,(46903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[82, 20, 94, 3, 59, 26, 122],⟨areaIndex (0,7,8),true,(13811/100000)⟩⟩, .support 45 ⟨areaIndex (0,1,2), areaIndex (1,2,8), areaIndex (0,1,8), (20164/15625)⟩ [8, 7] ⟨areaIndex (0,1,2),false,(92049/250000)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,2),false,(92049/250000)⟩, ⟨areaIndex (0,7,8),true,(13811/100000)⟩, ⟨areaIndex (2,4,7),true,(46903/250000)⟩,
   ⟨areaIndex (0,2,7),true,(97917/1000000)⟩, ⟨areaIndex (7,8,9),false,(38301/250000)⟩, ⟨areaIndex (3,4,8),true,(14141/62500)⟩,
   ⟨areaIndex (2,5,8),false,(443887/1000000)⟩, ⟨areaIndex (2,4,8),true,(20147/100000)⟩, ⟨areaIndex (1,2,8),false,(119853/250000)⟩,
   ⟨areaIndex (0,1,8),false,(231413/1000000)⟩, ⟨areaIndex (4,7,9),false,(352033/1000000)⟩, ⟨areaIndex (3,4,7),false,(347121/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 0,[53, 94],⟨areaIndex (1,3,4),true,(182301/250000)⟩⟩, .regular ⟨.polynomial 46,[17, 62, 117],⟨areaIndex (0,1,3),true,(398261/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 124, 35],⟨areaIndex (0,2,9),true,(15513/50000)⟩⟩, .regular ⟨.polynomial 48,[43, 29, 8],⟨areaIndex (0,3,4),true,(468063/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[30, 5, 98],⟨areaIndex (0,4,7),true,(86411/250000)⟩⟩, .regular ⟨.polynomial 50,[13, 60, 106],⟨areaIndex (1,2,7),false,(25339/100000)⟩⟩,
   .regular ⟨.polynomial 51,[140, 132, 138, 137, 50],⟨areaIndex (0,2,5),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 52,[7, 96, 51, 61, 127],⟨areaIndex (0,1,3),false,(579427/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 122, 140, 7, 96],⟨areaIndex (0,1,4),true,(33073/200000)⟩⟩, .regular ⟨.polynomial 54,[7, 56, 0, 125, 98],⟨areaIndex (0,1,7),true,(187623/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 99, 130, 126, 57],⟨areaIndex (1,2,3),false,(200327/500000)⟩⟩, .regular ⟨.polynomial 6,[0, 98, 130, 10, 131],⟨areaIndex (1,3,9),false,(39609/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,9),false,(39609/100000)⟩, ⟨areaIndex (1,2,3),false,(200327/500000)⟩, ⟨areaIndex (0,1,7),true,(187623/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(33073/200000)⟩, ⟨areaIndex (0,1,3),false,(579427/1000000)⟩, ⟨areaIndex (0,2,5),true,(119593/500000)⟩,
   ⟨areaIndex (1,2,7),false,(25339/100000)⟩, ⟨areaIndex (0,4,7),true,(86411/250000)⟩, ⟨areaIndex (0,3,4),true,(468063/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(15513/50000)⟩, ⟨areaIndex (0,1,3),true,(398261/1000000)⟩, ⟨areaIndex (1,3,4),true,(182301/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 55,[9, 132, 12, 55, 105],⟨areaIndex (1,2,9),true,(116441/1000000)⟩⟩, .regular ⟨.polynomial 56,[144, 116, 6, 15, 49],⟨areaIndex (0,2,7),true,(26843/200000)⟩⟩,
   .regular ⟨.polynomial 8,[134, 121, 1, 55, 57],⟨areaIndex (1,2,3),true,(17577/62500)⟩⟩, .regular ⟨.polynomial 9,[135, 116, 29, 22, 23],⟨areaIndex (2,4,7),true,(204927/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[57, 49, 123, 0, 59],⟨areaIndex (2,3,7),true,(16793/125000)⟩⟩, .regular ⟨.polynomial 58,[9, 28, 13, 133, 16],⟨areaIndex (0,3,7),false,(216129/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 115, 17, 125, 6],⟨areaIndex (2,3,4),true,(47449/200000)⟩⟩, .regular ⟨.polynomial 59,[2, 116, 126, 36, 54],⟨areaIndex (3,7,9),true,(122867/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 4, 67, 1, 110],⟨areaIndex (3,4,7),true,(290147/1000000)⟩⟩, .regular ⟨.polynomial 14,[111, 32, 68, 2, 20],⟨areaIndex (2,4,7),false,(66387/250000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 123, 8, 77, 16],⟨areaIndex (0,7,8),true,(3483/25000)⟩⟩, .regular ⟨.polynomial 61,[84, 70, 18, 139, 34],⟨areaIndex (0,1,7),true,(8671/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(8671/40000)⟩, ⟨areaIndex (0,7,8),true,(3483/25000)⟩, ⟨areaIndex (2,4,7),false,(66387/250000)⟩,
   ⟨areaIndex (3,4,7),true,(290147/1000000)⟩, ⟨areaIndex (3,7,9),true,(122867/1000000)⟩, ⟨areaIndex (2,3,4),true,(47449/200000)⟩,
   ⟨areaIndex (0,3,7),false,(216129/1000000)⟩, ⟨areaIndex (2,3,7),true,(16793/125000)⟩, ⟨areaIndex (2,4,7),true,(204927/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(17577/62500)⟩, ⟨areaIndex (0,2,7),true,(26843/200000)⟩, ⟨areaIndex (1,2,9),true,(116441/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 62,[0, 4, 146, 140, 6],⟨areaIndex (1,7,9),true,(40813/250000)⟩⟩, .regular ⟨.polynomial 63,[1, 119, 2, 72, 40],⟨areaIndex (1,7,8),true,(146363/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[47, 30, 148, 0, 1],⟨areaIndex (0,7,8),false,(192743/1000000)⟩⟩, .regular ⟨.polynomial 65,[13, 121, 22, 128, 5],⟨areaIndex (0,7,8),true,(33611/200000)⟩⟩,
   .regular ⟨.polynomial 65,[1, 6, 14, 122, 129],⟨areaIndex (0,4,7),false,(83227/200000)⟩⟩, .regular ⟨.polynomial 66,[90, 123, 1, 8, 112],⟨areaIndex (0,4,7),true,(192493/500000)⟩⟩,
   .regular ⟨.polynomial 66,[1, 113, 2, 9, 124],⟨areaIndex (0,3,7),false,(9423/50000)⟩⟩, .regular ⟨.polynomial 67,[1, 11, 153, 10, 41],⟨areaIndex (0,3,7),true,(211019/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(211019/1000000)⟩, ⟨areaIndex (0,3,7),false,(9423/50000)⟩, ⟨areaIndex (0,4,7),true,(192493/500000)⟩,
   ⟨areaIndex (0,4,7),false,(83227/200000)⟩, ⟨areaIndex (0,7,8),true,(33611/200000)⟩, ⟨areaIndex (0,7,8),false,(192743/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(146363/1000000)⟩, ⟨areaIndex (1,7,9),true,(40813/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,3,7)) (low := (211019/1000000))
    (high := (9423/50000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmpmmStage0
