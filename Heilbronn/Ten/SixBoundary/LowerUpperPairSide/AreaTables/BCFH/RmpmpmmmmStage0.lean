module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(824963/1000000)), ((21139/200000),(106263/200000)), ((455957/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((133931/500000),(747711/1000000)), ((212863/1000000),(667273/1000000)), ((21133/200000),(46729/62500)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(13507/25000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(22680511/40000000)⟩,
   ⟨areaIndex (1,4,9),false,(855357076369/1000000000000)⟩, ⟨areaIndex (1,4,7),false,(572848935369/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(151828516159/200000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(48171483841/200000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,4),true,(144642923631/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (22680511/40000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (572848935369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 7 1 2 4 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 9 1 2 4 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 2 4 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 4 0 3 5 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 4 0 3 5 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 3 5 1 4 7 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 1 2 3 4

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 1 2 4 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 1 3 4 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,1,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,2,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,4,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,2,7,8)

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

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,4,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨9,2,4,7,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 7 2 3 4 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 8 2 3 4 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 1 8 2 3 4 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 1 8 2 4 7 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 1 9 2 3 4 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 1 9 2 4 7 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 3 4 7 8 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 2 4 1 3 7 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 8 1 3 4 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 8 1 3 4 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 10],⟨areaIndex (3,7,8),false,(159293/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 26, 18],⟨areaIndex (1,2,8),false,(294941/500000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 31, 28],⟨areaIndex (3,4,7),false,(387143/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 28, 16],⟨areaIndex (1,3,8),false,(573143/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 28, 49, 36, 10],⟨areaIndex (0,1,9),true,(50261/500000)⟩⟩, .regular ⟨.polynomial 5,[39, 31, 38, 34, 10],⟨areaIndex (1,2,7),true,(59599/500000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 34, 38, 37, 9],⟨areaIndex (1,2,3),true,(2358/15625)⟩⟩, .regular ⟨.polynomial 7,[53, 23, 51, 39, 13],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 27, 40, 31, 15],⟨areaIndex (2,4,9),true,(108869/1000000)⟩⟩, .regular ⟨.polynomial 9,[42, 23, 3, 26, 7],⟨areaIndex (2,4,7),true,(128207/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 22, 41, 29, 12],⟨areaIndex (1,3,9),true,(6929/50000)⟩⟩, .regular ⟨.polynomial 11,[56, 28, 55, 36, 17],⟨areaIndex (0,4,8),true,(50261/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(50261/500000)⟩, ⟨areaIndex (1,3,9),true,(6929/50000)⟩, ⟨areaIndex (2,4,7),true,(128207/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(108869/1000000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,3),true,(2358/15625)⟩,
   ⟨areaIndex (1,2,7),true,(59599/500000)⟩, ⟨areaIndex (0,1,9),true,(50261/500000)⟩, ⟨areaIndex (1,3,8),false,(573143/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(387143/1000000)⟩, ⟨areaIndex (1,2,8),false,(294941/500000)⟩, ⟨areaIndex (3,7,8),false,(159293/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 2, 38, 35, 18],⟨areaIndex (3,4,7),true,(7863/50000)⟩⟩, .regular ⟨.polynomial 13,[46, 25, 44, 4, 16],⟨areaIndex (2,3,4),true,(163787/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[40, 5, 38, 4, 20],⟨areaIndex (4,7,9),true,(6153/40000)⟩⟩, .regular ⟨.polynomial 15,[46, 25, 40, 2, 19],⟨areaIndex (3,4,8),true,(138199/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 1, 40, 26, 20],⟨areaIndex (4,8,9),true,(137641/1000000)⟩⟩, .regular ⟨.polynomial 17,[59, 43, 57, 46, 14],⟨areaIndex (0,1,7),true,(134043/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 28, 32, 5, 17],⟨areaIndex (2,4,7),true,(146109/1000000)⟩⟩, .regular ⟨.polynomial 19,[39, 29, 33, 3, 18],⟨areaIndex (2,4,8),true,(6749/50000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 55, 11, 2, 52, 60, 23],⟨areaIndex (0,2,7),true,(122851/1000000)⟩⟩, .regular ⟨.polynomial 21,[54, 56, 2, 16, 47, 13, 29],⟨areaIndex (1,2,7),true,(59961/500000)⟩⟩,
   .regular ⟨.polynomial 22,[32, 15, 36, 53, 2, 51, 18],⟨areaIndex (2,4,7),true,(159/1000)⟩⟩, .regular ⟨.polynomial 23,[66, 0, 61, 9, 65, 41, 32],⟨areaIndex (3,5,7),true,(107263/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(107263/1000000)⟩, ⟨areaIndex (2,4,7),true,(159/1000)⟩, ⟨areaIndex (1,2,7),true,(59961/500000)⟩,
   ⟨areaIndex (0,2,7),true,(122851/1000000)⟩, ⟨areaIndex (2,4,8),true,(6749/50000)⟩, ⟨areaIndex (2,4,7),true,(146109/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(134043/1000000)⟩, ⟨areaIndex (4,8,9),true,(137641/1000000)⟩, ⟨areaIndex (3,4,8),true,(138199/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(6153/40000)⟩, ⟨areaIndex (2,3,4),true,(163787/1000000)⟩, ⟨areaIndex (3,4,7),true,(7863/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[67, 4, 35, 68, 61, 10, 25],⟨areaIndex (0,3,8),true,(104729/1000000)⟩⟩, .regular ⟨.polynomial 25,[51, 36, 35, 55, 50, 1, 25],⟨areaIndex (1,7,8),true,(1996/15625)⟩⟩,
   .regular ⟨.polynomial 26,[32, 25, 12, 0, 57, 40, 36],⟨areaIndex (1,2,3),false,(51247/125000)⟩⟩, .regular ⟨.polynomial 26,[20, 37, 13, 1, 58, 41, 33],⟨areaIndex (3,7,8),true,(1603/12500)⟩⟩,
   .regular ⟨.polynomial 27,[19, 2, 52, 42, 60, 38, 34],⟨areaIndex (7,8,9),true,(112257/1000000)⟩⟩, .regular ⟨.polynomial 28,[32, 28, 41, 3, 18, 39, 60],⟨areaIndex (7,8,9),false,(160641/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 72, 59],⟨areaIndex (0,1,3),true,(320043/1000000)⟩⟩, .regular ⟨.polynomial 30,[40, 19, 11],⟨areaIndex (0,2,8),false,(25843/40000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 20, 16],⟨areaIndex (0,3,4),true,(6869/20000)⟩⟩, .regular ⟨.polynomial 32,[21, 69, 43],⟨areaIndex (0,4,7),true,(143261/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 8, 48],⟨areaIndex (1,2,8),true,(170333/500000)⟩⟩, .regular ⟨.polynomial 34,[60, 9, 45],⟨areaIndex (1,4,7),true,(19609/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(19609/62500)⟩, ⟨areaIndex (1,2,8),true,(170333/500000)⟩, ⟨areaIndex (0,4,7),true,(143261/500000)⟩,
   ⟨areaIndex (0,3,4),true,(6869/20000)⟩, ⟨areaIndex (0,2,8),false,(25843/40000)⟩, ⟨areaIndex (0,1,3),true,(320043/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(160641/1000000)⟩, ⟨areaIndex (7,8,9),true,(112257/1000000)⟩, ⟨areaIndex (3,7,8),true,(1603/12500)⟩,
   ⟨areaIndex (1,2,3),false,(51247/125000)⟩, ⟨areaIndex (1,7,8),true,(1996/15625)⟩, ⟨areaIndex (0,3,8),true,(104729/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[3],⟨areaIndex (0,1,3),false,(13131/20000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (0,3,4),false,(679957/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[69],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 37,[57],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .support 38 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (105741/100000)⟩ [73, 45] ⟨areaIndex (1,2,3),true,(195759/1000000)⟩, .support 39 ⟨areaIndex (1,3,4), areaIndex (1,2,4), areaIndex (2,3,4), (105741/100000)⟩ [72, 47] ⟨areaIndex (2,3,4),true,(46193/250000)⟩,
   .regular ⟨.polynomial 40,[0],⟨areaIndex (2,4,5),false,(203807/250000)⟩⟩, .regular ⟨.polynomial 40,[61],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 73, 86, 26, 5, 6],⟨areaIndex (0,4,7),false,(530671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[54, 22, 11, 24, 86, 64, 57],⟨areaIndex (3,7,9),true,(63273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[14, 60, 82, 25, 85, 37, 29],⟨areaIndex (4,7,9),true,(198567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[2, 57, 83, 35, 91, 24],⟨areaIndex (2,4,8),true,(151741/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(151741/1000000)⟩, ⟨areaIndex (4,7,9),true,(198567/1000000)⟩, ⟨areaIndex (3,7,9),true,(63273/500000)⟩,
   ⟨areaIndex (0,4,7),false,(530671/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(203807/250000)⟩,
   ⟨areaIndex (2,3,4),true,(46193/250000)⟩, ⟨areaIndex (1,2,3),true,(195759/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(679957/1000000)⟩, ⟨areaIndex (0,1,3),false,(13131/20000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[3, 58, 84, 36, 89, 60, 2],⟨areaIndex (3,8,9),true,(2639/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[57, 2, 84, 15, 95, 82, 81],⟨areaIndex (1,2,7),true,(19563/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,4, true⟩,[56, 27, 14, 0, 95, 94],⟨areaIndex (0,4,7),true,(155137/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,9, true⟩,[57, 28, 15, 1, 83, 54],⟨areaIndex (1,7,9),false,(296583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,4, true⟩,[58, 4, 77, 17, 97, 96],⟨areaIndex (0,4,8),true,(111473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,2, true⟩,[59, 5, 78, 18, 59],⟨areaIndex (1,2,8),false,(531141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[60, 6, 79, 19, 85, 12],⟨areaIndex (3,4,8),true,(78937/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[61, 7, 80, 20, 82, 73],⟨areaIndex (4,5,8),true,(13029/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[2, 70, 30, 6, 89, 8],⟨areaIndex (2,4,7),true,(166227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[3, 71, 31, 7, 88, 15, 2],⟨areaIndex (3,4,7),true,(32277/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[63, 0, 22, 87, 19, 20],⟨areaIndex (0,4,7),false,(23473/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, false⟩,[64, 1, 23, 88, 18, 92],⟨areaIndex (1,2,7),true,(41481/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(41481/250000)⟩, ⟨areaIndex (0,4,7),false,(23473/50000)⟩, ⟨areaIndex (3,4,7),true,(32277/125000)⟩,
   ⟨areaIndex (2,4,7),true,(166227/1000000)⟩, ⟨areaIndex (4,5,8),true,(13029/100000)⟩, ⟨areaIndex (3,4,8),true,(78937/500000)⟩,
   ⟨areaIndex (1,2,8),false,(531141/1000000)⟩, ⟨areaIndex (0,4,8),true,(111473/1000000)⟩, ⟨areaIndex (1,7,9),false,(296583/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(155137/500000)⟩, ⟨areaIndex (1,2,7),true,(19563/125000)⟩, ⟨areaIndex (3,8,9),true,(2639/20000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[65, 2, 24, 89, 65],⟨areaIndex (1,4,7),false,(407927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[66, 3, 25, 90, 93, 80, 52],⟨areaIndex (2,7,9),true,(2967/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[67, 4, 26, 91, 67],⟨areaIndex (3,4,7),false,(352399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[68, 5, 27, 92, 66, 75],⟨areaIndex (4,7,9),false,(358627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[3, 74, 38, 89, 67, 12],⟨areaIndex (1,8,9),false,(532961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[4, 75, 39, 90, 98, 8],⟨areaIndex (2,4,8),true,(49029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[5, 76, 40, 91, 97, 8],⟨areaIndex (3,4,8),true,(3392/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[67, 11, 78, 0, 109, 16, 105],⟨areaIndex (0,7,8),true,(63799/500000)⟩⟩,
   .regular ⟨.polynomial 0,[40, 78],⟨areaIndex (1,3,4),true,(72809/100000)⟩⟩, .regular ⟨.polynomial 41,[79, 40],⟨areaIndex (1,4,9),true,(712107/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 2, 80],⟨areaIndex (0,4,7),true,(332071/1000000)⟩⟩, .regular ⟨.polynomial 1,[77, 96, 5],⟨areaIndex (1,2,8),false,(243383/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(243383/500000)⟩, ⟨areaIndex (0,4,7),true,(332071/1000000)⟩, ⟨areaIndex (1,4,9),true,(712107/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(72809/100000)⟩, ⟨areaIndex (0,7,8),true,(63799/500000)⟩, ⟨areaIndex (3,4,8),true,(3392/15625)⟩,
   ⟨areaIndex (2,4,8),true,(49029/250000)⟩, ⟨areaIndex (1,8,9),false,(532961/1000000)⟩, ⟨areaIndex (4,7,9),false,(358627/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(352399/1000000)⟩, ⟨areaIndex (2,7,9),true,(2967/31250)⟩, ⟨areaIndex (1,4,7),false,(407927/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 3,[77, 97, 5],⟨areaIndex (1,3,8),false,(89811/200000)⟩⟩, .regular ⟨.polynomial 6,[46, 76, 105, 4, 106],⟨areaIndex (1,3,9),false,(407729/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[107, 93, 106, 32, 34],⟨areaIndex (1,2,3),true,(267077/1000000)⟩⟩, .regular ⟨.polynomial 8,[108, 94, 107, 33, 48],⟨areaIndex (2,4,9),true,(99671/500000)⟩⟩,
   .regular ⟨.polynomial 9,[109, 90, 16, 10, 4],⟨areaIndex (2,4,7),true,(199443/1000000)⟩⟩, .regular ⟨.polynomial 43,[35, 92, 99, 0, 34],⟨areaIndex (2,3,7),true,(122843/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 90, 9, 97, 34],⟨areaIndex (1,3,9),true,(75613/250000)⟩⟩, .regular ⟨.polynomial 10,[4, 91, 10, 98, 5],⟨areaIndex (2,3,4),true,(22699/100000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 91, 102, 13, 80],⟨areaIndex (2,3,8),true,(4769/25000)⟩⟩, .regular ⟨.polynomial 12,[12, 4, 45, 1, 87],⟨areaIndex (3,4,7),true,(139473/500000)⟩⟩,
   .regular ⟨.polynomial 12,[88, 19, 46, 2, 13],⟨areaIndex (2,4,7),false,(138859/500000)⟩⟩, .regular ⟨.polynomial 13,[116, 95, 14, 7, 86],⟨areaIndex (2,3,4),true,(122569/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(122569/500000)⟩, ⟨areaIndex (2,4,7),false,(138859/500000)⟩, ⟨areaIndex (3,4,7),true,(139473/500000)⟩,
   ⟨areaIndex (2,3,8),true,(4769/25000)⟩, ⟨areaIndex (2,3,4),true,(22699/100000)⟩, ⟨areaIndex (1,3,9),true,(75613/250000)⟩,
   ⟨areaIndex (2,3,7),true,(122843/1000000)⟩, ⟨areaIndex (2,4,7),true,(199443/1000000)⟩, ⟨areaIndex (2,4,9),true,(99671/500000)⟩,
   ⟨areaIndex (1,2,3),true,(267077/1000000)⟩, ⟨areaIndex (1,3,9),false,(407729/1000000)⟩, ⟨areaIndex (1,3,8),false,(89811/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[48, 8, 14, 7, 90],⟨areaIndex (4,7,9),true,(263657/1000000)⟩⟩, .regular ⟨.polynomial 15,[16, 95, 110, 3, 24],⟨areaIndex (3,4,8),true,(114793/500000)⟩⟩,
   .regular ⟨.polynomial 17,[128, 50, 15, 115, 23],⟨areaIndex (0,1,7),true,(85217/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 2, 122, 51, 28],⟨areaIndex (1,7,9),true,(157871/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 98, 52, 102, 5],⟨areaIndex (1,7,8),true,(160627/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 27, 1, 103, 59],⟨areaIndex (1,2,7),true,(46583/250000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 100, 104, 8, 89],⟨areaIndex (2,4,7),true,(14661/62500)⟩⟩, .regular ⟨.polynomial 18,[8, 90, 105, 9, 101],⟨areaIndex (2,3,7),false,(98369/500000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 46, 30, 10, 28],⟨areaIndex (2,3,7),true,(78311/500000)⟩⟩, .regular ⟨.polynomial 48,[2, 47, 31, 11, 1],⟨areaIndex (4,7,9),true,(285501/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[108, 0, 32, 104, 11],⟨areaIndex (7,8,9),true,(637/5000)⟩⟩, .regular ⟨.polynomial 19,[14, 105, 109, 9, 94],⟨areaIndex (2,4,8),true,(24541/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(24541/100000)⟩, ⟨areaIndex (7,8,9),true,(637/5000)⟩, ⟨areaIndex (4,7,9),true,(285501/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(78311/500000)⟩, ⟨areaIndex (2,3,7),false,(98369/500000)⟩, ⟨areaIndex (2,4,7),true,(14661/62500)⟩,
   ⟨areaIndex (1,2,7),true,(46583/250000)⟩, ⟨areaIndex (1,7,8),true,(160627/1000000)⟩, ⟨areaIndex (1,7,9),true,(157871/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(85217/500000)⟩, ⟨areaIndex (3,4,8),true,(114793/500000)⟩, ⟨areaIndex (4,7,9),true,(263657/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 50,[10, 1, 47, 106, 95],⟨areaIndex (4,8,9),true,(52131/200000)⟩⟩, .regular ⟨.polynomial 51,[21, 2, 35, 0, 33],⟨areaIndex (2,8,9),true,(139821/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[108, 23, 112, 29, 2, 127, 25],⟨areaIndex (2,4,7),true,(10277/40000)⟩⟩, .regular ⟨.polynomial 22,[109, 24, 113, 30, 3, 128, 16],⟨areaIndex (1,3,8),true,(207717/500000)⟩⟩,
   .regular ⟨.polynomial 52,[112, 10, 24, 129, 119, 64, 56],⟨areaIndex (1,7,9),true,(26571/125000)⟩⟩, .regular ⟨.polynomial 53,[17, 12, 2, 1, 8, 126, 29],⟨areaIndex (3,4,7),true,(33009/100000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 13, 3, 2, 9, 127, 39],⟨areaIndex (1,2,8),true,(455951/1000000)⟩⟩, .regular ⟨.polynomial 54,[115, 0, 27, 3, 122, 128, 38],⟨areaIndex (2,3,4),true,(251173/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 32, 42, 129, 28, 15, 5],⟨areaIndex (1,8,9),false,(65057/125000)⟩⟩, .regular ⟨.polynomial 56,[1, 4, 3, 137, 6, 26, 108],⟨areaIndex (2,3,7),true,(189157/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 5, 4, 138, 7, 27, 14],⟨areaIndex (1,4,9),true,(822399/1000000)⟩⟩, .regular ⟨.polynomial 57,[117, 139, 121, 0, 11, 6, 2],⟨areaIndex (2,4,7),true,(65951/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(65951/250000)⟩, ⟨areaIndex (1,4,9),true,(822399/1000000)⟩, ⟨areaIndex (2,3,7),true,(189157/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(65057/125000)⟩, ⟨areaIndex (2,3,4),true,(251173/1000000)⟩, ⟨areaIndex (1,2,8),true,(455951/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(33009/100000)⟩, ⟨areaIndex (1,7,9),true,(26571/125000)⟩, ⟨areaIndex (1,3,8),true,(207717/500000)⟩,
   ⟨areaIndex (2,4,7),true,(10277/40000)⟩, ⟨areaIndex (2,8,9),true,(139821/1000000)⟩, ⟨areaIndex (4,8,9),true,(52131/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 57,[25, 3, 118, 140, 122, 1, 7],⟨areaIndex (2,4,8),false,(139739/500000)⟩⟩, .regular ⟨.polynomial 58,[119, 128, 14, 5, 12, 3, 45],⟨areaIndex (2,3,8),true,(125413/500000)⟩⟩,
   .regular ⟨.polynomial 59,[21, 6, 10, 2, 109, 116, 1],⟨areaIndex (1,3,7),true,(94267/1000000)⟩⟩, .regular ⟨.polynomial 60,[42, 125, 75, 1, 0, 15, 48],⟨areaIndex (1,2,8),true,(240553/500000)⟩⟩,
   .regular ⟨.polynomial 60,[49, 40, 43, 126, 1, 16, 76],⟨areaIndex (2,3,8),false,(257183/1000000)⟩⟩, .regular ⟨.polynomial 61,[116, 0, 125, 1, 34, 17, 15],⟨areaIndex (1,3,4),false,(144493/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(144493/200000)⟩, ⟨areaIndex (2,3,8),false,(257183/1000000)⟩, ⟨areaIndex (1,2,8),true,(240553/500000)⟩,
   ⟨areaIndex (1,3,7),true,(94267/1000000)⟩, ⟨areaIndex (2,3,8),true,(125413/500000)⟩, ⟨areaIndex (2,4,8),false,(139739/500000)⟩] ++ state8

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
  exact false_of_endpoints (l := 45) (u := 0)
    (index := areaIndex (1,3,4)) (low := (72809/100000))
    (high := (144493/200000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmmStage0
