module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rppmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(143563/500000)), ((21139/200000),(122873/250000)), ((24789/50000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((17659/40000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((26381/100000),(175733/250000)), ((290977/1000000),(329769/500000)), ((135227/500000),(907/1000)), ((538439/1000000),(907/1000)), ((13299/20000),(1)), ((119863/1000000),(294091/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,8) false, Bracket.fact (4,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,3,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(28675272069/50000000000)⟩, ⟨areaIndex (2,3,4),false,(171605419/200000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(74308510743/250000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(6666611239/25000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (28675272069/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (171605419/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (74308510743/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (6666611239/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 1 2 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 1 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 8 0 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 0 1 3 4

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (1,2,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,4,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,3,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,5) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,4,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,3,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,5) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,4,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 8 0 2 3 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 7 0 3 4 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def terms38 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation39 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 7 1 3 4 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 38, 16],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 32, 17],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 34, 36, 35, 5],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[53, 20, 44, 36, 11],⟨areaIndex (1,3,7),true,(125719/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 20, 44, 31, 12],⟨areaIndex (2,3,8),true,(60459/500000)⟩⟩, .regular ⟨.polynomial 5,[50, 20, 48, 31, 7],⟨areaIndex (0,3,9),true,(161931/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 21, 0, 22, 14],⟨areaIndex (3,8,9),true,(27361/250000)⟩⟩, .regular ⟨.polynomial 7,[4, 22, 40, 33, 9],⟨areaIndex (1,3,9),true,(54061/500000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 26, 47, 41, 16],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 9,[52, 18, 46, 25, 9],⟨areaIndex (0,4,8),true,(132831/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 19, 40, 26, 10],⟨areaIndex (1,4,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 11,[32, 61, 40, 56, 46, 52, 10],⟨areaIndex (1,2,7),true,(97767/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(97767/1000000)⟩, ⟨areaIndex (1,4,8),true,(130387/1000000)⟩, ⟨areaIndex (0,4,8),true,(132831/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (1,3,9),true,(54061/500000)⟩, ⟨areaIndex (3,8,9),true,(27361/250000)⟩,
   ⟨areaIndex (0,3,9),true,(161931/1000000)⟩, ⟨areaIndex (2,3,8),true,(60459/500000)⟩, ⟨areaIndex (1,3,7),true,(125719/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩, ⟨areaIndex (0,3,8),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[23, 62, 41, 55, 1, 53, 11],⟨areaIndex (1,4,7),true,(68437/500000)⟩⟩, .regular ⟨.polynomial 13,[56, 42, 30, 60, 54, 2, 11],⟨areaIndex (0,4,7),true,(72437/500000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 25, 57, 43, 63, 27, 18],⟨areaIndex (0,7,8),true,(309/3125)⟩⟩, .regular ⟨.polynomial 15,[23, 5, 31],⟨areaIndex (0,3,8),false,(62301/100000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 1, 29],⟨areaIndex (0,3,8),true,(3561/12500)⟩⟩, .regular ⟨.polynomial 17,[5, 46, 38],⟨areaIndex (1,2,8),true,(283767/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[22, 7, 34],⟨areaIndex (1,3,8),false,(335459/500000)⟩⟩, .regular ⟨.polynomial 19,[15, 48, 32],⟨areaIndex (1,3,8),true,(311719/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 43, 36],⟨areaIndex (2,3,4),true,(153459/500000)⟩⟩, .regular ⟨.polynomial 21,[37, 14, 30],⟨areaIndex (3,4,9),true,(73861/250000)⟩⟩,
   .regular ⟨.polynomial 22,[40],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[48],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,4,9),true,(73861/250000)⟩,
   ⟨areaIndex (2,3,4),true,(153459/500000)⟩, ⟨areaIndex (1,3,8),true,(311719/1000000)⟩, ⟨areaIndex (1,3,8),false,(335459/500000)⟩,
   ⟨areaIndex (1,2,8),true,(283767/1000000)⟩, ⟨areaIndex (0,3,8),true,(3561/12500)⟩, ⟨areaIndex (0,3,8),false,(62301/100000)⟩,
   ⟨areaIndex (0,7,8),true,(309/3125)⟩, ⟨areaIndex (0,4,7),true,(72437/500000)⟩, ⟨areaIndex (1,4,7),true,(68437/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[32, 41, 10, 65, 69, 3],⟨areaIndex (2,3,7),true,(60637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[33, 41, 15, 8, 70, 4],⟨areaIndex (2,3,8),true,(132221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[34, 42, 16, 9, 20, 4],⟨areaIndex (3,8,9),true,(23379/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[11, 40, 12, 68, 78, 24, 9],⟨areaIndex (1,2,7),true,(4911/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[12, 41, 13, 69, 74, 20, 56],⟨areaIndex (1,7,9),true,(24633/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[13, 42, 14, 70, 68, 47, 41],⟨areaIndex (4,5,7),true,(3063/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[35, 54, 17, 2, 58, 49, 39],⟨areaIndex (7,8,9),true,(57647/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[35, 47, 20, 11, 79, 73, 70],⟨areaIndex (0,5,8),true,(60059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[13, 45, 61, 28, 81, 75, 22],⟨areaIndex (0,4,7),true,(24041/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[14, 46, 62, 29, 81, 75, 1],⟨areaIndex (0,5,7),true,(15483/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 50, 57, 8, 79, 42],⟨areaIndex (0,3,8),false,(119093/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 51, 58, 9, 41, 40],⟨areaIndex (1,2,8),false,(332621/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(332621/500000)⟩, ⟨areaIndex (0,3,8),false,(119093/200000)⟩, ⟨areaIndex (0,5,7),true,(15483/125000)⟩,
   ⟨areaIndex (0,4,7),true,(24041/125000)⟩, ⟨areaIndex (0,5,8),true,(60059/500000)⟩, ⟨areaIndex (7,8,9),true,(57647/500000)⟩,
   ⟨areaIndex (4,5,7),true,(3063/25000)⟩, ⟨areaIndex (1,7,9),true,(24633/200000)⟩, ⟨areaIndex (1,2,7),true,(4911/40000)⟩,
   ⟨areaIndex (3,8,9),true,(23379/200000)⟩, ⟨areaIndex (2,3,8),true,(132221/1000000)⟩, ⟨areaIndex (2,3,7),true,(60637/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 50, 58, 11, 87, 86, 84],⟨areaIndex (0,1,7),true,(100501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[14, 51, 59, 12, 13, 38],⟨areaIndex (3,4,7),false,(75399/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[0, 49, 51, 54, 88, 87, 1],⟨areaIndex (0,1,8),true,(13639/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[39, 48, 12, 55, 43, 31],⟨areaIndex (1,3,8),false,(160033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[40, 49, 13, 56, 15, 64, 60],⟨areaIndex (2,7,8),true,(24197/250000)⟩⟩, .regular ⟨.polynomial 24,[26, 52],⟨areaIndex (0,3,4),true,(69873/100000)⟩⟩,
   .regular ⟨.polynomial 25,[50, 83, 9],⟨areaIndex (3,4,7),false,(563513/1000000)⟩⟩, .regular ⟨.polynomial 26,[84, 9, 57],⟨areaIndex (0,3,5),true,(38733/125000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 31, 68],⟨areaIndex (1,2,4),true,(352649/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 74, 4],⟨areaIndex (1,2,8),true,(312563/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[33, 17, 56],⟨areaIndex (1,4,9),true,(353039/1000000)⟩⟩, .regular ⟨.polynomial 30,[76, 18, 16],⟨areaIndex (1,8,9),true,(331459/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(331459/1000000)⟩, ⟨areaIndex (1,4,9),true,(353039/1000000)⟩, ⟨areaIndex (1,2,8),true,(312563/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(352649/1000000)⟩, ⟨areaIndex (0,3,5),true,(38733/125000)⟩, ⟨areaIndex (3,4,7),false,(563513/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(69873/100000)⟩, ⟨areaIndex (2,7,8),true,(24197/250000)⟩, ⟨areaIndex (1,3,8),false,(160033/250000)⟩,
   ⟨areaIndex (0,1,8),true,(13639/125000)⟩, ⟨areaIndex (3,4,7),false,(75399/125000)⟩, ⟨areaIndex (0,1,7),true,(100501/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[22, 71, 64],⟨areaIndex (2,3,4),true,(318221/1000000)⟩⟩, .regular ⟨.polynomial 32,[73, 71, 19],⟨areaIndex (2,4,5),true,(7713/25000)⟩⟩,
   .regular ⟨.polynomial 33,[66, 23, 59],⟨areaIndex (3,4,9),true,(60579/200000)⟩⟩, .regular ⟨.polynomial 2,[6, 43, 85, 84, 54],⟨areaIndex (1,2,3),true,(22961/200000)⟩⟩,
   .regular ⟨.polynomial 34,[97, 69, 93, 3, 60],⟨areaIndex (2,3,7),true,(7657/62500)⟩⟩, .regular ⟨.polynomial 4,[98, 69, 36, 4, 61],⟨areaIndex (2,3,8),true,(68007/500000)⟩⟩,
   .regular ⟨.polynomial 5,[99, 3, 12, 80, 30],⟨areaIndex (0,3,9),true,(101077/500000)⟩⟩, .regular ⟨.polynomial 6,[38, 4, 0, 71, 63],⟨areaIndex (3,8,9),true,(123803/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 5, 89, 82, 32],⟨areaIndex (1,3,9),true,(137747/1000000)⟩⟩, .regular ⟨.polynomial 35,[15, 68, 24, 73, 14],⟨areaIndex (0,4,8),true,(9191/62500)⟩⟩,
   .regular ⟨.polynomial 10,[91, 67, 11, 74, 58],⟨areaIndex (1,4,8),true,(140309/1000000)⟩⟩, .regular ⟨.polynomial 12,[70, 109, 88, 17, 0, 100, 24],⟨areaIndex (1,4,7),true,(154649/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(154649/1000000)⟩, ⟨areaIndex (1,4,8),true,(140309/1000000)⟩, ⟨areaIndex (0,4,8),true,(9191/62500)⟩,
   ⟨areaIndex (1,3,9),true,(137747/1000000)⟩, ⟨areaIndex (3,8,9),true,(123803/1000000)⟩, ⟨areaIndex (0,3,9),true,(101077/500000)⟩,
   ⟨areaIndex (2,3,8),true,(68007/500000)⟩, ⟨areaIndex (2,3,7),true,(7657/62500)⟩, ⟨areaIndex (1,2,3),true,(22961/200000)⟩,
   ⟨areaIndex (3,4,9),true,(60579/200000)⟩, ⟨areaIndex (2,4,5),true,(7713/25000)⟩, ⟨areaIndex (2,3,4),true,(318221/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[105, 89, 7, 21, 101, 14, 20],⟨areaIndex (0,2,7),true,(52517/500000)⟩⟩, .regular ⟨.polynomial 37,[19, 81, 10, 0, 6, 85, 68],⟨areaIndex (2,3,7),true,(131339/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[112, 73, 20, 91, 111, 75, 66],⟨areaIndex (0,7,8),true,(24843/250000)⟩⟩, .regular ⟨.polynomial 16,[104, 0, 76],⟨areaIndex (0,3,8),true,(71343/250000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 87, 80],⟨areaIndex (2,3,4),true,(161007/500000)⟩⟩, .regular ⟨.polynomial 21,[81, 9, 74],⟨areaIndex (3,4,9),true,(309803/1000000)⟩⟩,
   .support 38 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [20, 26] ⟨areaIndex (1,2,3),true,(116979/1000000)⟩, .regular ⟨.polynomial 23,[17],⟨areaIndex (2,3,4),false,(17287/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[76, 84, 10, 4, 113, 3],⟨areaIndex (2,3,8),true,(68737/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[77, 85, 11, 5, 14, 3],⟨areaIndex (3,8,9),true,(126301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[35, 83, 7, 111, 121, 3, 24],⟨areaIndex (1,2,7),true,(131293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[36, 84, 8, 112, 117, 14, 23],⟨areaIndex (1,7,9),true,(13771/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(13771/100000)⟩, ⟨areaIndex (1,2,7),true,(131293/1000000)⟩, ⟨areaIndex (3,8,9),true,(126301/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(68737/500000)⟩, ⟨areaIndex (2,3,4),false,(17287/25000)⟩, ⟨areaIndex (1,2,3),true,(116979/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(309803/1000000)⟩, ⟨areaIndex (2,3,4),true,(161007/500000)⟩, ⟨areaIndex (0,3,8),true,(71343/250000)⟩,
   ⟨areaIndex (0,7,8),true,(24843/250000)⟩, ⟨areaIndex (2,3,7),true,(131339/1000000)⟩, ⟨areaIndex (0,2,7),true,(52517/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[77, 96, 12, 1, 24, 91, 81],⟨areaIndex (7,8,9),true,(60791/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[37, 32, 102, 2, 64, 23, 85],⟨areaIndex (4,5,7),true,(25143/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[78, 90, 15, 54, 122, 30, 113],⟨areaIndex (0,5,8),true,(7939/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[35, 88, 104, 71, 124, 33, 17],⟨areaIndex (0,4,7),true,(7999/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[36, 89, 105, 72, 124, 32, 1],⟨areaIndex (0,5,7),true,(32797/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[9, 93, 100, 8, 122, 85],⟨areaIndex (0,3,8),false,(73081/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 94, 101, 9, 84, 83],⟨areaIndex (1,2,8),false,(330259/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[36, 90, 92, 95, 129, 128, 42],⟨areaIndex (0,1,8),true,(54859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[37, 91, 93, 96, 36, 119, 3],⟨areaIndex (0,5,8),true,(33773/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[81, 90, 11, 97, 85, 24],⟨areaIndex (1,3,8),false,(636163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[82, 91, 12, 98, 20, 106, 102],⟨areaIndex (2,7,8),true,(98137/1000000)⟩⟩, .regular ⟨.polynomial 24,[20, 94],⟨areaIndex (0,3,4),true,(349611/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(349611/500000)⟩, ⟨areaIndex (2,7,8),true,(98137/1000000)⟩, ⟨areaIndex (1,3,8),false,(636163/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(33773/250000)⟩, ⟨areaIndex (0,1,8),true,(54859/500000)⟩, ⟨areaIndex (1,2,8),false,(330259/500000)⟩,
   ⟨areaIndex (0,3,8),false,(73081/125000)⟩, ⟨areaIndex (0,5,7),true,(32797/250000)⟩, ⟨areaIndex (0,4,7),true,(7999/40000)⟩,
   ⟨areaIndex (0,5,8),true,(7939/62500)⟩, ⟨areaIndex (4,5,7),true,(25143/200000)⟩, ⟨areaIndex (7,8,9),true,(60791/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[92, 125, 8],⟨areaIndex (3,4,7),false,(277933/500000)⟩⟩, .regular ⟨.polynomial 26,[126, 8, 99],⟨areaIndex (0,3,5),true,(79297/250000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 26, 110],⟨areaIndex (1,2,4),true,(189471/500000)⟩⟩, .regular ⟨.polynomial 28,[16, 116, 4],⟨areaIndex (1,2,8),true,(32243/100000)⟩⟩,
   .regular ⟨.polynomial 29,[28, 16, 98],⟨areaIndex (1,4,9),true,(385359/1000000)⟩⟩, .regular ⟨.polynomial 30,[118, 17, 16],⟨areaIndex (1,8,9),true,(88073/250000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 113, 106],⟨areaIndex (2,3,4),true,(161737/500000)⟩⟩, .regular ⟨.polynomial 32,[115, 113, 17],⟨areaIndex (2,4,5),true,(62343/200000)⟩⟩,
   .regular ⟨.polynomial 33,[108, 22, 101],⟨areaIndex (3,4,9),true,(312301/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 36, 127, 126, 96],⟨areaIndex (1,2,3),true,(130537/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 120, 128, 3, 100],⟨areaIndex (2,4,9),true,(94127/1000000)⟩⟩, .regular ⟨.polynomial 4,[140, 111, 31, 4, 103],⟨areaIndex (2,3,8),true,(34491/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(34491/250000)⟩, ⟨areaIndex (2,4,9),true,(94127/1000000)⟩, ⟨areaIndex (1,2,3),true,(130537/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(312301/1000000)⟩, ⟨areaIndex (2,4,5),true,(62343/200000)⟩, ⟨areaIndex (2,3,4),true,(161737/500000)⟩,
   ⟨areaIndex (1,8,9),true,(88073/250000)⟩, ⟨areaIndex (1,4,9),true,(385359/1000000)⟩, ⟨areaIndex (1,2,8),true,(32243/100000)⟩,
   ⟨areaIndex (1,2,4),true,(189471/500000)⟩, ⟨areaIndex (0,3,5),true,(79297/250000)⟩, ⟨areaIndex (3,4,7),false,(277933/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 5,[141, 3, 12, 122, 28],⟨areaIndex (0,3,9),true,(214477/1000000)⟩⟩, .regular ⟨.polynomial 6,[33, 4, 0, 113, 105],⟨areaIndex (3,8,9),true,(12849/100000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 5, 131, 124, 30],⟨areaIndex (1,3,9),true,(76147/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 110, 23, 115, 14],⟨areaIndex (0,4,8),true,(150441/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[133, 109, 11, 116, 100],⟨areaIndex (1,4,8),true,(452/3125)⟩⟩, .regular ⟨.polynomial 12,[112, 151, 130, 17, 0, 142, 23],⟨areaIndex (1,4,7),true,(79139/500000)⟩⟩,
   .regular ⟨.polynomial 36,[147, 131, 40, 22, 143, 14, 20],⟨areaIndex (0,2,7),true,(10877/100000)⟩⟩, .regular ⟨.polynomial 37,[19, 123, 10, 0, 6, 127, 110],⟨areaIndex (2,3,7),true,(135141/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[154, 115, 20, 133, 153, 117, 108],⟨areaIndex (0,7,8),true,(99423/1000000)⟩⟩, .regular ⟨.polynomial 16,[146, 0, 118],⟨areaIndex (0,3,8),true,(285423/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 129, 122],⟨areaIndex (2,3,4),true,(80991/250000)⟩⟩, .regular ⟨.polynomial 21,[123, 9, 116],⟨areaIndex (3,4,9),true,(31449/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(31449/100000)⟩, ⟨areaIndex (2,3,4),true,(80991/250000)⟩, ⟨areaIndex (0,3,8),true,(285423/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(99423/1000000)⟩, ⟨areaIndex (2,3,7),true,(135141/1000000)⟩, ⟨areaIndex (0,2,7),true,(10877/100000)⟩,
   ⟨areaIndex (1,4,7),true,(79139/500000)⟩, ⟨areaIndex (1,4,8),true,(452/3125)⟩, ⟨areaIndex (0,4,8),true,(150441/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(76147/500000)⟩, ⟨areaIndex (3,8,9),true,(12849/100000)⟩, ⟨areaIndex (0,3,9),true,(214477/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[16],⟨areaIndex (2,3,4),false,(137657/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[117, 125, 9, 3, 154, 2],⟨areaIndex (2,3,8),true,(138149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[118, 126, 10, 4, 154, 136, 15],⟨areaIndex (2,8,9),true,(46689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[119, 127, 11, 5, 14, 3],⟨areaIndex (3,8,9),true,(25849/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[34, 125, 7, 153, 163, 18, 24],⟨areaIndex (1,2,7),true,(67939/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[35, 126, 8, 154, 159, 14, 23],⟨areaIndex (1,7,9),true,(18041/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[119, 138, 12, 1, 24, 3, 123],⟨areaIndex (7,8,9),true,(31039/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[36, 32, 144, 2, 106, 23, 127],⟨areaIndex (4,5,7),true,(25287/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[120, 133, 14, 112, 150, 142, 21],⟨areaIndex (2,7,9),true,(46579/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[35, 130, 146, 113, 166, 33, 17],⟨areaIndex (0,4,7),true,(25163/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[36, 131, 147, 114, 166, 32, 37],⟨areaIndex (0,5,7),true,(33523/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 135, 142, 9, 164, 127],⟨areaIndex (0,3,8),false,(291711/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(291711/500000)⟩, ⟨areaIndex (0,5,7),true,(33523/250000)⟩, ⟨areaIndex (0,4,7),true,(25163/125000)⟩,
   ⟨areaIndex (2,7,9),true,(46579/500000)⟩, ⟨areaIndex (4,5,7),true,(25287/200000)⟩, ⟨areaIndex (7,8,9),true,(31039/250000)⟩,
   ⟨areaIndex (1,7,9),true,(18041/125000)⟩, ⟨areaIndex (1,2,7),true,(67939/500000)⟩, ⟨areaIndex (3,8,9),true,(25849/200000)⟩,
   ⟨areaIndex (2,8,9),true,(46689/500000)⟩, ⟨areaIndex (2,3,8),true,(138149/1000000)⟩, ⟨areaIndex (2,3,4),false,(137657/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 136, 143, 10, 126, 125],⟨areaIndex (1,2,8),false,(659983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[36, 132, 134, 137, 35, 160, 2],⟨areaIndex (0,5,8),true,(137383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[122, 131, 10, 138, 126, 23],⟨areaIndex (1,3,8),false,(634213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[123, 132, 11, 139, 19, 147, 6],⟨areaIndex (2,7,8),true,(24667/250000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 135],⟨areaIndex (0,3,4),true,(699273/1000000)⟩⟩, .regular ⟨.polynomial 25,[133, 166, 7],⟨areaIndex (3,4,7),false,(554537/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[167, 7, 140],⟨areaIndex (0,3,5),true,(80023/250000)⟩⟩, .regular ⟨.polynomial 27,[14, 25, 151],⟨areaIndex (1,2,4),true,(96789/250000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 157, 4],⟨areaIndex (1,2,8),true,(163773/500000)⟩⟩, .regular ⟨.polynomial 30,[158, 15, 14],⟨areaIndex (1,8,9),true,(90371/250000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 153, 146],⟨areaIndex (2,3,4),true,(324149/1000000)⟩⟩, .regular ⟨.polynomial 32,[155, 153, 15],⟨areaIndex (2,4,5),true,(62487/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(62487/200000)⟩, ⟨areaIndex (2,3,4),true,(324149/1000000)⟩, ⟨areaIndex (1,8,9),true,(90371/250000)⟩,
   ⟨areaIndex (1,2,8),true,(163773/500000)⟩, ⟨areaIndex (1,2,4),true,(96789/250000)⟩, ⟨areaIndex (0,3,5),true,(80023/250000)⟩,
   ⟨areaIndex (3,4,7),false,(554537/1000000)⟩, ⟨areaIndex (0,3,4),true,(699273/1000000)⟩, ⟨areaIndex (2,7,8),true,(24667/250000)⟩,
   ⟨areaIndex (1,3,8),false,(634213/1000000)⟩, ⟨areaIndex (0,5,8),true,(137383/1000000)⟩, ⟨areaIndex (1,2,8),false,(659983/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[148, 20, 141],⟨areaIndex (3,4,9),true,(63049/200000)⟩⟩, .regular ⟨.polynomial 2,[5, 34, 167, 166, 136],⟨areaIndex (1,2,3),true,(1381/10000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 160, 168, 3, 140],⟨areaIndex (2,4,9),true,(47659/500000)⟩⟩, .regular ⟨.polynomial 4,[180, 151, 29, 4, 143],⟨areaIndex (2,3,8),true,(138211/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[181, 3, 11, 162, 27],⟨areaIndex (0,3,9),true,(216621/1000000)⟩⟩, .regular ⟨.polynomial 6,[31, 4, 0, 153, 145],⟨areaIndex (3,8,9),true,(64867/500000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 5, 171, 164, 29],⟨areaIndex (1,3,9),true,(4907/31250)⟩⟩, .regular ⟨.polynomial 35,[14, 150, 21, 155, 13],⟨areaIndex (0,4,8),true,(151033/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 156, 173, 163, 31],⟨areaIndex (1,4,8),true,(36521/250000)⟩⟩, .regular ⟨.polynomial 12,[152, 191, 170, 16, 0, 182, 21],⟨areaIndex (1,4,7),true,(158849/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[175, 25, 9, 29, 3, 166, 145],⟨areaIndex (2,3,7),true,(136519/1000000)⟩⟩, .regular ⟨.polynomial 14,[193, 154, 18, 172, 192, 156, 147],⟨areaIndex (0,7,8),true,(99429/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(99429/1000000)⟩, ⟨areaIndex (2,3,7),true,(136519/1000000)⟩, ⟨areaIndex (1,4,7),true,(158849/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(36521/250000)⟩, ⟨areaIndex (0,4,8),true,(151033/1000000)⟩, ⟨areaIndex (1,3,9),true,(4907/31250)⟩,
   ⟨areaIndex (3,8,9),true,(64867/500000)⟩, ⟨areaIndex (0,3,9),true,(216621/1000000)⟩, ⟨areaIndex (2,3,8),true,(138211/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(47659/500000)⟩, ⟨areaIndex (1,2,3),true,(1381/10000)⟩, ⟨areaIndex (3,4,9),true,(63049/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 16,[185, 0, 157],⟨areaIndex (0,3,8),true,(285429/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 168, 161],⟨areaIndex (2,3,4),true,(324211/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[162, 8, 155],⟨areaIndex (3,4,9),true,(157867/500000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (2,3,4),false,(137513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[156, 164, 8, 3, 197, 152],⟨areaIndex (1,4,8),false,(121007/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[157, 165, 9, 4, 194, 3],⟨areaIndex (2,3,8),true,(69117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[158, 166, 10, 5, 194, 176, 15],⟨areaIndex (2,8,9),true,(93779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[159, 167, 11, 6, 14, 4],⟨areaIndex (3,8,9),true,(129901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[32, 165, 8, 193, 203, 18, 23],⟨areaIndex (1,2,7),true,(138073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[33, 166, 9, 194, 199, 14, 23],⟨areaIndex (1,7,9),true,(36677/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[159, 178, 12, 1, 24, 3, 163],⟨areaIndex (7,8,9),true,(6267/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[34, 31, 184, 2, 146, 23, 167],⟨areaIndex (4,5,7),true,(63289/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(63289/500000)⟩, ⟨areaIndex (7,8,9),true,(6267/50000)⟩, ⟨areaIndex (1,7,9),true,(36677/250000)⟩,
   ⟨areaIndex (1,2,7),true,(138073/1000000)⟩, ⟨areaIndex (3,8,9),true,(129901/1000000)⟩, ⟨areaIndex (2,8,9),true,(93779/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(69117/500000)⟩, ⟨areaIndex (1,4,8),false,(121007/250000)⟩, ⟨areaIndex (2,3,4),false,(137513/200000)⟩,
   ⟨areaIndex (3,4,9),true,(157867/500000)⟩, ⟨areaIndex (2,3,4),true,(324211/1000000)⟩, ⟨areaIndex (0,3,8),true,(285429/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[160, 173, 14, 152, 190, 182, 21],⟨areaIndex (2,7,9),true,(3733/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[34, 170, 186, 153, 206, 32, 17],⟨areaIndex (0,4,7),true,(201723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[35, 171, 187, 154, 206, 31, 36],⟨areaIndex (0,5,7),true,(67549/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[11, 175, 182, 9, 204, 167],⟨areaIndex (0,3,8),false,(72893/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[12, 176, 183, 10, 166, 165],⟨areaIndex (1,2,8),false,(659861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[35, 172, 174, 177, 34, 200, 2],⟨areaIndex (0,5,8),true,(27629/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[162, 171, 10, 178, 166, 23],⟨areaIndex (1,3,8),false,(633579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[163, 172, 11, 179, 20, 187, 6],⟨areaIndex (2,7,8),true,(791/8000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 175],⟨areaIndex (0,3,4),true,(699279/1000000)⟩⟩, .regular ⟨.polynomial 25,[173, 206, 7],⟨areaIndex (3,4,7),false,(277059/500000)⟩⟩,
   .regular ⟨.polynomial 26,[207, 7, 180],⟨areaIndex (0,3,5),true,(160549/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 25, 191],⟨areaIndex (1,2,4),true,(194961/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(194961/500000)⟩, ⟨areaIndex (0,3,5),true,(160549/500000)⟩, ⟨areaIndex (3,4,7),false,(277059/500000)⟩,
   ⟨areaIndex (0,3,4),true,(699279/1000000)⟩, ⟨areaIndex (2,7,8),true,(791/8000)⟩, ⟨areaIndex (1,3,8),false,(633579/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(27629/200000)⟩, ⟨areaIndex (1,2,8),false,(659861/1000000)⟩, ⟨areaIndex (0,3,8),false,(72893/125000)⟩,
   ⟨areaIndex (0,5,7),true,(67549/500000)⟩, ⟨areaIndex (0,4,7),true,(201723/1000000)⟩, ⟨areaIndex (2,7,9),true,(3733/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[15, 197, 4],⟨areaIndex (1,2,8),true,(82487/250000)⟩⟩, .regular ⟨.polynomial 30,[198, 15, 14],⟨areaIndex (1,8,9),true,(45631/125000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 193, 186],⟨areaIndex (2,3,4),true,(162117/500000)⟩⟩, .regular ⟨.polynomial 32,[195, 193, 15],⟨areaIndex (2,4,5),true,(156289/500000)⟩⟩,
   .regular ⟨.polynomial 33,[188, 20, 181],⟨areaIndex (3,4,9),true,(315901/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 34, 207, 206, 176],⟨areaIndex (1,2,3),true,(140633/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 200, 208, 3, 180],⟨areaIndex (2,4,9),true,(95701/1000000)⟩⟩, .regular ⟨.polynomial 4,[220, 191, 30, 4, 183],⟨areaIndex (2,3,8),true,(69121/500000)⟩⟩,
   .regular ⟨.polynomial 5,[221, 3, 11, 202, 28],⟨areaIndex (0,3,9),true,(217103/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 4, 210, 203, 29],⟨areaIndex (1,3,9),true,(39621/250000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 189, 20, 194, 12],⟨areaIndex (0,4,8),true,(151219/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 195, 212, 202, 31],⟨areaIndex (1,4,8),true,(146611/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(146611/1000000)⟩, ⟨areaIndex (0,4,8),true,(151219/1000000)⟩, ⟨areaIndex (1,3,9),true,(39621/250000)⟩,
   ⟨areaIndex (0,3,9),true,(217103/1000000)⟩, ⟨areaIndex (2,3,8),true,(69121/500000)⟩, ⟨areaIndex (2,4,9),true,(95701/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(140633/1000000)⟩, ⟨areaIndex (3,4,9),true,(315901/1000000)⟩, ⟨areaIndex (2,4,5),true,(156289/500000)⟩,
   ⟨areaIndex (2,3,4),true,(162117/500000)⟩, ⟨areaIndex (1,8,9),true,(45631/125000)⟩, ⟨areaIndex (1,2,8),true,(82487/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[160, 189, 10, 196, 31],⟨areaIndex (3,8,9),true,(8127/62500)⟩⟩, .regular ⟨.polynomial 12,[192, 231, 210, 16, 1, 222, 21],⟨areaIndex (1,4,7),true,(159009/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[215, 25, 9, 29, 4, 206, 185],⟨areaIndex (2,3,7),true,(5507/40000)⟩⟩, .regular ⟨.polynomial 20,[7, 206, 199],⟨areaIndex (2,3,4),true,(162121/500000)⟩⟩,
   .regular ⟨.polynomial 21,[200, 3, 193],⟨areaIndex (3,4,9),true,(4938/15625)⟩⟩, .regular ⟨.polynomial 23,[13],⟨areaIndex (2,3,4),false,(343711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[194, 202, 7, 41, 231, 2],⟨areaIndex (2,3,8),true,(34561/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[195, 203, 8, 42, 231, 213, 12],⟨areaIndex (2,8,9),true,(23477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[196, 204, 9, 43, 11, 3],⟨areaIndex (3,8,9),true,(65027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[29, 202, 45, 230, 240, 15, 20],⟨areaIndex (1,2,7),true,(13891/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[30, 203, 46, 231, 236, 12, 20],⟨areaIndex (1,7,9),true,(147551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[196, 215, 9, 1, 21, 3, 200],⟨areaIndex (7,8,9),true,(62897/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(62897/500000)⟩, ⟨areaIndex (1,7,9),true,(147551/1000000)⟩, ⟨areaIndex (1,2,7),true,(13891/100000)⟩,
   ⟨areaIndex (3,8,9),true,(65027/500000)⟩, ⟨areaIndex (2,8,9),true,(23477/250000)⟩, ⟨areaIndex (2,3,8),true,(34561/250000)⟩,
   ⟨areaIndex (2,3,4),false,(343711/500000)⟩, ⟨areaIndex (3,4,9),true,(4938/15625)⟩, ⟨areaIndex (2,3,4),true,(162121/500000)⟩,
   ⟨areaIndex (2,3,7),true,(5507/40000)⟩, ⟨areaIndex (1,4,7),true,(159009/1000000)⟩, ⟨areaIndex (3,8,9),true,(8127/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 28, 221, 2, 183, 20, 204],⟨areaIndex (4,5,7),true,(12661/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[197, 210, 11, 189, 227, 219, 18],⟨areaIndex (2,7,9),true,(93379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[31, 207, 223, 190, 243, 29, 15],⟨areaIndex (0,4,7),true,(201857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[32, 208, 224, 191, 243, 28, 33],⟨areaIndex (0,5,7),true,(135439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 212, 219, 9, 241, 204],⟨areaIndex (0,3,8),false,(36443/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 213, 220, 10, 203, 202],⟨areaIndex (1,2,8),false,(659837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 214, 221, 11, 24, 202],⟨areaIndex (1,3,8),false,(316651/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[33, 210, 212, 215, 32, 238, 3],⟨areaIndex (0,5,8),true,(27681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[200, 209, 11, 216, 17, 224, 6],⟨areaIndex (2,7,8),true,(99037/1000000)⟩⟩, .regular ⟨.polynomial 25,[209, 242, 6],⟨areaIndex (3,4,7),false,(8656/15625)⟩⟩,
   .regular ⟨.polynomial 26,[243, 6, 216],⟨areaIndex (0,3,5),true,(321439/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 21, 227],⟨areaIndex (1,2,4),true,(390919/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(390919/1000000)⟩, ⟨areaIndex (0,3,5),true,(321439/1000000)⟩, ⟨areaIndex (3,4,7),false,(8656/15625)⟩,
   ⟨areaIndex (2,7,8),true,(99037/1000000)⟩, ⟨areaIndex (0,5,8),true,(27681/200000)⟩, ⟨areaIndex (1,3,8),false,(316651/500000)⟩,
   ⟨areaIndex (1,2,8),false,(659837/1000000)⟩, ⟨areaIndex (0,3,8),false,(36443/62500)⟩, ⟨areaIndex (0,5,7),true,(135439/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(201857/1000000)⟩, ⟨areaIndex (2,7,9),true,(93379/1000000)⟩, ⟨areaIndex (4,5,7),true,(12661/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[14, 233, 3],⟨areaIndex (1,2,8),true,(330947/1000000)⟩⟩, .regular ⟨.polynomial 30,[234, 14, 13],⟨areaIndex (1,8,9),true,(73269/200000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 229, 222],⟨areaIndex (2,3,4),true,(81061/250000)⟩⟩, .regular ⟨.polynomial 32,[231, 229, 14],⟨areaIndex (2,4,5),true,(31261/100000)⟩⟩,
   .regular ⟨.polynomial 33,[224, 19, 217],⟨areaIndex (3,4,9),true,(158027/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 31, 243, 242, 212],⟨areaIndex (1,2,3),true,(70723/500000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 236, 244, 3, 216],⟨areaIndex (2,4,9),true,(19167/200000)⟩⟩, .regular ⟨.polynomial 4,[256, 227, 66, 4, 219],⟨areaIndex (2,3,8),true,(27649/200000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 3, 245, 238, 26],⟨areaIndex (1,3,9),true,(79461/500000)⟩⟩, .regular ⟨.polynomial 35,[48, 224, 18, 229, 11],⟨areaIndex (0,4,8),true,(75639/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 230, 247, 237, 28],⟨areaIndex (1,4,8),true,(18347/125000)⟩⟩, .regular ⟨.polynomial 42,[195, 224, 9, 231, 66],⟨areaIndex (3,8,9),true,(130281/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(130281/1000000)⟩, ⟨areaIndex (1,4,8),true,(18347/125000)⟩, ⟨areaIndex (0,4,8),true,(75639/500000)⟩,
   ⟨areaIndex (1,3,9),true,(79461/500000)⟩, ⟨areaIndex (2,3,8),true,(27649/200000)⟩, ⟨areaIndex (2,4,9),true,(19167/200000)⟩,
   ⟨areaIndex (1,2,3),true,(70723/500000)⟩, ⟨areaIndex (3,4,9),true,(158027/500000)⟩, ⟨areaIndex (2,4,5),true,(31261/100000)⟩,
   ⟨areaIndex (2,3,4),true,(81061/250000)⟩, ⟨areaIndex (1,8,9),true,(73269/200000)⟩, ⟨areaIndex (1,2,8),true,(330947/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 12,[227, 266, 245, 51, 1, 257, 19],⟨areaIndex (1,4,7),true,(159051/1000000)⟩⟩, .regular ⟨.polynomial 41,[250, 23, 8, 27, 4, 241, 220],⟨areaIndex (2,3,7),true,(69041/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 241, 234],⟨areaIndex (2,3,4),true,(64849/200000)⟩⟩, .regular ⟨.polynomial 21,[235, 3, 228],⟨areaIndex (3,4,9),true,(316281/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[12],⟨areaIndex (2,3,4),false,(68739/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[229, 237, 7, 76, 265, 247, 10],⟨areaIndex (2,8,9),true,(93953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[25, 235, 78, 263, 273, 12, 17],⟨areaIndex (1,2,7),true,(34803/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[26, 236, 79, 264, 269, 10, 17],⟨areaIndex (1,7,9),true,(73919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[229, 248, 7, 1, 18, 2, 233],⟨areaIndex (7,8,9),true,(125959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[27, 24, 254, 2, 216, 17, 237],⟨areaIndex (4,5,7),true,(6331/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[230, 243, 9, 222, 260, 252, 15],⟨areaIndex (2,7,9),true,(46699/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[231, 243, 12, 207, 261, 253, 16],⟨areaIndex (2,8,9),true,(23497/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(23497/250000)⟩, ⟨areaIndex (2,7,9),true,(46699/500000)⟩, ⟨areaIndex (4,5,7),true,(6331/50000)⟩,
   ⟨areaIndex (7,8,9),true,(125959/1000000)⟩, ⟨areaIndex (1,7,9),true,(73919/500000)⟩, ⟨areaIndex (1,2,7),true,(34803/250000)⟩,
   ⟨areaIndex (2,8,9),true,(93953/1000000)⟩, ⟨areaIndex (2,3,4),false,(68739/100000)⟩, ⟨areaIndex (3,4,9),true,(316281/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(64849/200000)⟩, ⟨areaIndex (2,3,7),true,(69041/500000)⟩, ⟨areaIndex (1,4,7),true,(159051/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[29, 241, 257, 224, 277, 63, 14],⟨areaIndex (0,4,7),true,(201911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[30, 242, 258, 225, 277, 26, 29],⟨areaIndex (0,5,7),true,(135559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[9, 246, 253, 18, 275, 238],⟨areaIndex (0,3,8),false,(145769/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 247, 254, 19, 237, 236],⟨areaIndex (1,2,8),false,(82479/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[11, 248, 255, 20, 22, 236],⟨areaIndex (1,3,8),false,(31659/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[31, 244, 246, 249, 30, 272, 3],⟨areaIndex (0,5,8),true,(138493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[234, 243, 18, 250, 16, 258, 7],⟨areaIndex (2,7,8),true,(49547/500000)⟩⟩, .regular ⟨.polynomial 25,[243, 276, 6],⟨areaIndex (3,4,7),false,(55393/100000)⟩⟩,
   .regular ⟨.polynomial 26,[277, 6, 250],⟨areaIndex (0,3,5),true,(321559/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 20, 261],⟨areaIndex (1,2,4),true,(391263/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 267, 3],⟨areaIndex (1,2,8),true,(165653/500000)⟩⟩, .regular ⟨.polynomial 30,[268, 15, 14],⟨areaIndex (1,8,9),true,(366797/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(366797/1000000)⟩, ⟨areaIndex (1,2,8),true,(165653/500000)⟩, ⟨areaIndex (1,2,4),true,(391263/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(321559/1000000)⟩, ⟨areaIndex (3,4,7),false,(55393/100000)⟩, ⟨areaIndex (2,7,8),true,(49547/500000)⟩,
   ⟨areaIndex (0,5,8),true,(138493/1000000)⟩, ⟨areaIndex (1,3,8),false,(31659/50000)⟩, ⟨areaIndex (1,2,8),false,(82479/125000)⟩,
   ⟨areaIndex (0,3,8),false,(145769/250000)⟩, ⟨areaIndex (0,5,7),true,(135559/1000000)⟩, ⟨areaIndex (0,4,7),true,(201911/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 32,[264, 262, 14],⟨areaIndex (2,4,5),true,(15631/50000)⟩⟩, .regular ⟨.polynomial 2,[3, 28, 275, 274, 244],⟨areaIndex (1,2,3),true,(141699/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 268, 276, 23, 248],⟨areaIndex (2,4,9),true,(47941/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 23, 276, 269, 22],⟨areaIndex (1,3,9),true,(39773/250000)⟩⟩,
   .regular ⟨.polynomial 35,[79, 255, 15, 260, 8],⟨areaIndex (0,4,8),true,(151301/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 261, 278, 268, 24],⟨areaIndex (1,4,8),true,(146829/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[226, 255, 6, 262, 97],⟨areaIndex (3,8,9),true,(2037/15625)⟩⟩, .regular ⟨.polynomial 12,[258, 297, 276, 82, 1, 288, 16],⟨areaIndex (1,4,7),true,(159063/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[281, 21, 28, 25, 4, 272, 251],⟨areaIndex (2,3,7),true,(8641/62500)⟩⟩, .regular ⟨.polynomial 21,[265, 2, 258],⟨areaIndex (3,4,9),true,(19773/62500)⟩⟩,
   .regular ⟨.polynomial 23,[9],⟨areaIndex (2,3,4),false,(34369/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[20, 264, 107, 292, 302, 9, 12],⟨areaIndex (1,2,7),true,(139313/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(139313/1000000)⟩, ⟨areaIndex (2,3,4),false,(34369/50000)⟩, ⟨areaIndex (3,4,9),true,(19773/62500)⟩,
   ⟨areaIndex (2,3,7),true,(8641/62500)⟩, ⟨areaIndex (1,4,7),true,(159063/1000000)⟩, ⟨areaIndex (3,8,9),true,(2037/15625)⟩,
   ⟨areaIndex (1,4,8),true,(146829/1000000)⟩, ⟨areaIndex (0,4,8),true,(151301/1000000)⟩, ⟨areaIndex (1,3,9),true,(39773/250000)⟩,
   ⟨areaIndex (2,4,9),true,(47941/500000)⟩, ⟨areaIndex (1,2,3),true,(141699/1000000)⟩, ⟨areaIndex (2,4,5),true,(15631/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[21, 265, 108, 293, 298, 8, 12],⟨areaIndex (1,7,9),true,(7397/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[258, 277, 5, 1, 13, 25, 262],⟨areaIndex (7,8,9),true,(6301/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[22, 19, 283, 2, 245, 13, 266],⟨areaIndex (4,5,7),true,(126623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[259, 272, 7, 251, 289, 281, 12],⟨areaIndex (2,7,9),true,(18681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[260, 272, 10, 236, 290, 282, 13],⟨areaIndex (2,8,9),true,(23501/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[24, 270, 286, 253, 306, 92, 12],⟨areaIndex (0,4,7),true,(100967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[25, 271, 287, 254, 306, 21, 24],⟨areaIndex (0,5,7),true,(67801/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[8, 275, 282, 47, 304, 267],⟨areaIndex (0,3,8),false,(18221/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 276, 283, 48, 266, 265],⟨areaIndex (1,2,8),false,(65983/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[10, 277, 284, 49, 19, 265],⟨areaIndex (1,3,8),false,(316571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[26, 273, 275, 278, 25, 301, 3],⟨areaIndex (0,5,8),true,(5541/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[263, 272, 16, 279, 14, 287, 7],⟨areaIndex (2,7,8),true,(49559/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(49559/500000)⟩, ⟨areaIndex (0,5,8),true,(5541/40000)⟩, ⟨areaIndex (1,3,8),false,(316571/500000)⟩,
   ⟨areaIndex (1,2,8),false,(65983/100000)⟩, ⟨areaIndex (0,3,8),false,(18221/31250)⟩, ⟨areaIndex (0,5,7),true,(67801/500000)⟩,
   ⟨areaIndex (0,4,7),true,(100967/500000)⟩, ⟨areaIndex (2,8,9),true,(23501/250000)⟩, ⟨areaIndex (2,7,9),true,(18681/200000)⟩,
   ⟨areaIndex (4,5,7),true,(126623/1000000)⟩, ⟨areaIndex (7,8,9),true,(6301/50000)⟩, ⟨areaIndex (1,7,9),true,(7397/50000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 25,[272, 305, 6],⟨areaIndex (3,4,7),false,(553907/1000000)⟩⟩, .regular ⟨.polynomial 26,[306, 6, 279],⟨areaIndex (0,3,5),true,(160801/500000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 18, 290],⟨areaIndex (1,2,4),true,(24461/62500)⟩⟩, .regular ⟨.polynomial 28,[15, 296, 3],⟨areaIndex (1,2,8),true,(331431/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[297, 15, 14],⟨areaIndex (1,8,9),true,(4587/12500)⟩⟩, .regular ⟨.polynomial 32,[293, 291, 14],⟨areaIndex (2,4,5),true,(312623/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 26, 304, 303, 273],⟨areaIndex (1,2,3),true,(141793/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 297, 305, 52, 277],⟨areaIndex (2,4,9),true,(95897/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 22, 305, 298, 21],⟨areaIndex (1,3,9),true,(39789/250000)⟩⟩, .regular ⟨.polynomial 40,[6, 289, 306, 296, 22],⟨areaIndex (1,4,8),true,(146847/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[254, 283, 5, 290, 125],⟨areaIndex (3,8,9),true,(130399/1000000)⟩⟩, .regular ⟨.polynomial 12,[286, 325, 304, 110, 1, 316, 15],⟨areaIndex (1,4,7),true,(159067/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(159067/1000000)⟩, ⟨areaIndex (3,8,9),true,(130399/1000000)⟩, ⟨areaIndex (1,4,8),true,(146847/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(39789/250000)⟩, ⟨areaIndex (2,4,9),true,(95897/1000000)⟩, ⟨areaIndex (1,2,3),true,(141793/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(312623/1000000)⟩, ⟨areaIndex (1,8,9),true,(4587/12500)⟩, ⟨areaIndex (1,2,8),true,(331431/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(24461/62500)⟩, ⟨areaIndex (0,3,5),true,(160801/500000)⟩, ⟨areaIndex (3,4,7),false,(553907/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[309, 20, 26, 24, 3, 300, 279],⟨areaIndex (2,3,7),true,(69159/500000)⟩⟩, .regular ⟨.polynomial 21,[293, 2, 286],⟨areaIndex (3,4,9),true,(316399/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8],⟨areaIndex (2,3,4),false,(687377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[19, 292, 135, 320, 330, 8, 11],⟨areaIndex (1,2,7),true,(2787/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[20, 293, 136, 321, 326, 7, 11],⟨areaIndex (1,7,9),true,(147977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[286, 305, 5, 1, 12, 24, 290],⟨areaIndex (7,8,9),true,(126043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[21, 18, 311, 2, 273, 12, 294],⟨areaIndex (4,5,7),true,(3957/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[287, 300, 7, 279, 317, 309, 11],⟨areaIndex (2,7,9),true,(93407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[288, 300, 10, 264, 318, 310, 12],⟨areaIndex (2,8,9),true,(94009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[23, 298, 314, 281, 333, 19, 22],⟨areaIndex (0,5,7),true,(67809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[7, 302, 309, 74, 331, 294],⟨areaIndex (0,3,8),false,(583071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 303, 310, 75, 16, 291],⟨areaIndex (1,3,8),false,(79141/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(79141/125000)⟩, ⟨areaIndex (0,3,8),false,(583071/1000000)⟩, ⟨areaIndex (0,5,7),true,(67809/500000)⟩,
   ⟨areaIndex (2,8,9),true,(94009/1000000)⟩, ⟨areaIndex (2,7,9),true,(93407/1000000)⟩, ⟨areaIndex (4,5,7),true,(3957/31250)⟩,
   ⟨areaIndex (7,8,9),true,(126043/1000000)⟩, ⟨areaIndex (1,7,9),true,(147977/1000000)⟩, ⟨areaIndex (1,2,7),true,(2787/20000)⟩,
   ⟨areaIndex (2,3,4),false,(687377/1000000)⟩, ⟨areaIndex (3,4,9),true,(316399/1000000)⟩, ⟨areaIndex (2,3,7),true,(69159/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[23, 299, 301, 304, 22, 327, 2],⟨areaIndex (0,5,8),true,(138537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[289, 298, 14, 305, 12, 313, 5],⟨areaIndex (2,7,8),true,(99127/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[331, 4, 304],⟨areaIndex (0,3,5),true,(160809/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 15, 315],⟨areaIndex (1,2,4),true,(391417/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 321, 2],⟨areaIndex (1,2,8),true,(331477/1000000)⟩⟩, .regular ⟨.polynomial 30,[322, 12, 11],⟨areaIndex (1,8,9),true,(18351/50000)⟩⟩,
   .regular ⟨.polynomial 32,[318, 316, 11],⟨areaIndex (2,4,5),true,(19539/62500)⟩⟩, .regular ⟨.polynomial 2,[3, 22, 329, 328, 298],⟨areaIndex (1,2,3),true,(35457/250000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 18, 329, 322, 17],⟨areaIndex (1,3,9),true,(159179/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 313, 330, 320, 18],⟨areaIndex (1,4,8),true,(146853/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[278, 307, 4, 314, 149],⟨areaIndex (3,8,9),true,(130411/1000000)⟩⟩, .regular ⟨.polynomial 12,[310, 349, 328, 134, 1, 340, 12],⟨areaIndex (1,4,7),true,(39767/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(39767/250000)⟩, ⟨areaIndex (3,8,9),true,(130411/1000000)⟩, ⟨areaIndex (1,4,8),true,(146853/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(159179/1000000)⟩, ⟨areaIndex (1,2,3),true,(35457/250000)⟩, ⟨areaIndex (2,4,5),true,(19539/62500)⟩,
   ⟨areaIndex (1,8,9),true,(18351/50000)⟩, ⟨areaIndex (1,2,8),true,(331477/1000000)⟩, ⟨areaIndex (1,2,4),true,(391417/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(160809/500000)⟩, ⟨areaIndex (2,7,8),true,(99127/1000000)⟩, ⟨areaIndex (0,5,8),true,(138537/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 21,[316, 1, 309],⟨areaIndex (3,4,9),true,(316411/1000000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(42961/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[15, 315, 158, 343, 353, 6, 9],⟨areaIndex (1,2,7),true,(139363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[16, 316, 159, 344, 349, 6, 9],⟨areaIndex (1,7,9),true,(147991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[309, 328, 4, 1, 10, 19, 313],⟨areaIndex (7,8,9),true,(126051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[17, 318, 334, 301, 353, 14, 16],⟨areaIndex (0,5,7),true,(135623/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[347, 0, 320],⟨areaIndex (0,3,5),true,(321623/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 7, 331],⟨areaIndex (1,2,4),true,(391431/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[337, 4, 3],⟨areaIndex (1,8,9),true,(183521/500000)⟩⟩, .regular ⟨.polynomial 2,[1, 12, 343, 342, 312],⟨areaIndex (1,2,3),true,(141841/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 336, 344, 91, 316],⟨areaIndex (2,4,9),true,(2997/31250)⟩⟩, .regular ⟨.polynomial 7,[1, 10, 344, 337, 9],⟨areaIndex (1,3,9),true,(39797/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(39797/250000)⟩, ⟨areaIndex (2,4,9),true,(2997/31250)⟩, ⟨areaIndex (1,2,3),true,(141841/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(183521/500000)⟩, ⟨areaIndex (1,2,4),true,(391431/1000000)⟩, ⟨areaIndex (0,3,5),true,(321623/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(135623/1000000)⟩, ⟨areaIndex (7,8,9),true,(126051/1000000)⟩, ⟨areaIndex (1,7,9),true,(147991/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(139363/1000000)⟩, ⟨areaIndex (2,3,4),false,(42961/62500)⟩, ⟨areaIndex (3,4,9),true,(316411/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 42,[292, 321, 3, 328, 163],⟨areaIndex (3,8,9),true,(26083/200000)⟩⟩, .regular ⟨.polynomial 41,[346, 29, 12, 10, 1, 337, 316],⟨areaIndex (2,3,7),true,(138347/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[330, 1, 323],⟨areaIndex (3,4,9),true,(63283/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[319, 332, 15, 311, 349, 341, 4],⟨areaIndex (2,7,9),true,(2919/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[316, 325, 3, 332, 2, 340, 0],⟨areaIndex (2,7,8),true,(99131/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(99131/1000000)⟩, ⟨areaIndex (2,7,9),true,(2919/31250)⟩, ⟨areaIndex (3,4,9),true,(63283/200000)⟩,
   ⟨areaIndex (2,3,7),true,(138347/1000000)⟩, ⟨areaIndex (3,8,9),true,(26083/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(699279/1000000)⟩, ⟨areaIndex (0,3,5),true,(321623/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(391431/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,4,7),true,(39767/250000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(99131/1000000)⟩, ⟨areaIndex (3,4,9),true,(63283/200000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmmStage1
