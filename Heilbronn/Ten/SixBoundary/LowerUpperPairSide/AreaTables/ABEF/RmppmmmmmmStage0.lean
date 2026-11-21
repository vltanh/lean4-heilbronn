module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(419911/500000)), ((21139/200000),(580603/1000000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(181481/250000)), ((212863/1000000),(795589/1000000)), ((76939/200000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(291037/500000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(189479336569/250000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩,
   ⟨areaIndex (2,3,4),false,(433157209/500000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(293619/500000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (189479336569/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (433157209/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293619/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 7 1 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 3 4 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,3,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (3,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,3,9) 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (1,2,4) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,5,8) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (2,3,4) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,4,5) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (3,5,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (5,8,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨3,4,5,8,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 7 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 7 2 3 5 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,4,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (4,5,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,4,9) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 34, 19],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[3, 20, 18],⟨areaIndex (4,5,8),false,(79607/200000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 38, 41, 40, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 21, 41, 31, 6],⟨areaIndex (1,3,9),true,(6693/62500)⟩⟩,
   .regular ⟨.polynomial 4,[42, 21, 41, 23, 6],⟨areaIndex (1,3,8),true,(176747/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 22, 34, 24, 7],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 27, 50, 44, 15],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 7,[59, 28, 51, 44, 12],⟨areaIndex (0,3,5),true,(5503/50000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 25, 40, 27, 7],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 9,[47, 52, 30, 60, 2, 55, 15],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[31, 41, 27, 45, 29, 43, 8],⟨areaIndex (1,3,7),true,(54323/500000)⟩⟩, .regular ⟨.polynomial 11,[5, 36, 30],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(37083/125000)⟩, ⟨areaIndex (1,3,7),true,(54323/500000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(19871/200000)⟩, ⟨areaIndex (0,3,5),true,(5503/50000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩,
   ⟨areaIndex (2,3,8),true,(13833/125000)⟩, ⟨areaIndex (1,3,8),true,(176747/1000000)⟩, ⟨areaIndex (1,3,9),true,(6693/62500)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (4,5,8),false,(79607/200000)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[31, 29, 3],⟨areaIndex (3,4,5),true,(57071/200000)⟩⟩, .support 13 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [33, 15] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩,
   .regular ⟨.polynomial 14,[11],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,5),false,(142929/200000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩, .regular ⟨.polynomial 16,[44],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[28, 44, 8, 67, 63, 46, 36],⟨areaIndex (3,7,9),true,(133879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[27, 0, 60, 65, 63, 6, 34],⟨areaIndex (4,5,7),true,(68851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[28, 1, 61, 66, 62, 37, 31],⟨areaIndex (5,7,8),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[28, 41, 56, 10, 73, 13, 65],⟨areaIndex (0,5,7),true,(47387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[29, 41, 56, 17, 74, 14, 66],⟨areaIndex (0,5,8),true,(49161/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[30, 42, 57, 18, 16, 10],⟨areaIndex (4,5,8),true,(100543/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(100543/1000000)⟩, ⟨areaIndex (0,5,8),true,(49161/500000)⟩, ⟨areaIndex (0,5,7),true,(47387/500000)⟩,
   ⟨areaIndex (5,7,8),true,(4599/40000)⟩, ⟨areaIndex (4,5,7),true,(68851/500000)⟩, ⟨areaIndex (3,7,9),true,(133879/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(142929/200000)⟩,
   ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (3,4,5),true,(57071/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 4, 48, 50, 52, 42, 40],⟨areaIndex (3,7,9),true,(35547/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[8, 5, 49, 51, 47, 38, 36],⟨areaIndex (7,8,9),true,(58797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[28, 2, 43, 45, 14, 55],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, true⟩,[29, 3, 44, 46, 28, 27],⟨areaIndex (5,8,9),false,(168881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[28, 40, 42, 8, 68, 13, 67],⟨areaIndex (1,2,7),true,(116827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[1, 3, 41, 8, 79, 77, 76],⟨areaIndex (0,2,7),true,(59303/500000)⟩⟩,
   .regular ⟨.polynomial 17,[76, 71, 5],⟨areaIndex (0,3,9),true,(82047/250000)⟩⟩, .regular ⟨.polynomial 18,[2, 66, 57],⟨areaIndex (1,2,4),true,(302827/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[65, 63, 11],⟨areaIndex (1,5,8),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 20,[6, 58, 52],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 21,[60, 58, 14],⟨areaIndex (2,4,5),true,(161851/500000)⟩⟩, .regular ⟨.polynomial 1,[54, 52, 11],⟨areaIndex (3,4,5),true,(286543/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(286543/1000000)⟩, ⟨areaIndex (2,4,5),true,(161851/500000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩,
   ⟨areaIndex (1,5,8),true,(12039/40000)⟩, ⟨areaIndex (1,2,4),true,(302827/1000000)⟩, ⟨areaIndex (0,3,9),true,(82047/250000)⟩,
   ⟨areaIndex (0,2,7),true,(59303/500000)⟩, ⟨areaIndex (1,2,7),true,(116827/1000000)⟩, ⟨areaIndex (5,8,9),false,(168881/250000)⟩,
   ⟨areaIndex (2,3,8),true,(28369/250000)⟩, ⟨areaIndex (7,8,9),true,(58797/500000)⟩, ⟨areaIndex (3,7,9),true,(35547/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[22, 11, 48],⟨areaIndex (3,5,9),true,(70981/200000)⟩⟩, .regular ⟨.polynomial 23,[16, 49, 11],⟨areaIndex (5,8,9),true,(325569/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 34, 77, 76, 42],⟨areaIndex (1,2,3),true,(108431/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 57, 77, 67, 21],⟨areaIndex (1,3,9),true,(32869/250000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 57, 69, 59, 42],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩, .regular ⟨.polynomial 24,[60, 4, 59, 58, 43],⟨areaIndex (3,8,9),true,(100941/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[94, 6, 86, 79, 47],⟨areaIndex (0,3,5),true,(22251/200000)⟩⟩, .regular ⟨.polynomial 8,[77, 60, 10, 62, 42],⟨areaIndex (4,5,8),true,(25817/250000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 22, 8, 14, 9, 90, 28],⟨areaIndex (0,4,7),true,(32349/250000)⟩⟩, .regular ⟨.polynomial 26,[8, 71, 68, 65, 73, 25, 29],⟨areaIndex (4,7,9),true,(25103/250000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 71, 65],⟨areaIndex (2,3,4),true,(74981/250000)⟩⟩, .regular ⟨.polynomial 12,[66, 64, 3],⟨areaIndex (3,4,5),true,(72317/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(72317/250000)⟩, ⟨areaIndex (2,3,4),true,(74981/250000)⟩, ⟨areaIndex (4,7,9),true,(25103/250000)⟩,
   ⟨areaIndex (0,4,7),true,(32349/250000)⟩, ⟨areaIndex (4,5,8),true,(25817/250000)⟩, ⟨areaIndex (0,3,5),true,(22251/200000)⟩,
   ⟨areaIndex (3,8,9),true,(100941/1000000)⟩, ⟨areaIndex (2,3,8),true,(28481/250000)⟩, ⟨areaIndex (1,3,9),true,(32869/250000)⟩,
   ⟨areaIndex (1,2,3),true,(108431/1000000)⟩, ⟨areaIndex (5,8,9),true,(325569/1000000)⟩, ⟨areaIndex (3,5,9),true,(70981/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[67, 6, 61],⟨areaIndex (3,4,9),true,(286941/1000000)⟩⟩, .regular ⟨.polynomial 28,[29, 3, 61],⟨areaIndex (4,5,9),true,(165557/500000)⟩⟩,
   .regular ⟨.polynomial 14,[11],⟨areaIndex (1,2,5),true,(108431/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,5),false,(177683/250000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (2,4,5),false,(175019/250000)⟩⟩, .regular ⟨.polynomial 16,[18],⟨areaIndex (2,3,4),false,(338149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[64, 80, 9, 24, 23, 82, 5],⟨areaIndex (3,7,9),true,(5841/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[63, 0, 96, 101, 99, 7, 5],⟨areaIndex (4,5,7),true,(72161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[64, 1, 97, 102, 33, 73, 18],⟨areaIndex (5,7,8),true,(24293/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[64, 76, 91, 52, 109, 14, 101],⟨areaIndex (0,5,8),true,(19739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 2, 82, 84, 86, 9, 21],⟨areaIndex (3,7,9),true,(30711/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[6, 3, 83, 85, 81, 72, 21],⟨areaIndex (7,8,9),true,(24779/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(24779/200000)⟩, ⟨areaIndex (3,7,9),true,(30711/200000)⟩, ⟨areaIndex (0,5,8),true,(19739/200000)⟩,
   ⟨areaIndex (5,7,8),true,(24293/200000)⟩, ⟨areaIndex (4,5,7),true,(72161/500000)⟩, ⟨areaIndex (3,7,9),true,(5841/40000)⟩,
   ⟨areaIndex (2,3,4),false,(338149/500000)⟩, ⟨areaIndex (2,4,5),false,(175019/250000)⟩, ⟨areaIndex (2,3,5),false,(177683/250000)⟩,
   ⟨areaIndex (1,2,5),true,(108431/1000000)⟩, ⟨areaIndex (4,5,9),true,(165557/500000)⟩, ⟨areaIndex (3,4,9),true,(286941/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[62, 16, 77, 79, 13, 89],⟨areaIndex (2,3,8),true,(28499/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[63, 17, 78, 80, 12, 24],⟨areaIndex (3,8,9),true,(20441/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[62, 74, 16, 6, 30, 11, 101],⟨areaIndex (1,2,7),true,(120791/1000000)⟩⟩, .regular ⟨.polynomial 18,[0, 98, 89],⟨areaIndex (1,2,4),true,(306791/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[97, 95, 7],⟨areaIndex (1,5,8),true,(61493/200000)⟩⟩, .regular ⟨.polynomial 20,[4, 90, 84],⟨areaIndex (2,3,4),true,(74999/250000)⟩⟩,
   .regular ⟨.polynomial 21,[92, 90, 10],⟨areaIndex (2,4,5),true,(165161/500000)⟩⟩, .regular ⟨.polynomial 29,[86, 5, 80],⟨areaIndex (3,4,9),true,(57641/200000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 9, 80],⟨areaIndex (3,5,9),true,(5723/15625)⟩⟩, .regular ⟨.polynomial 23,[12, 81, 9],⟨areaIndex (5,8,9),true,(8459/25000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 30, 109, 108, 74],⟨areaIndex (1,2,3),true,(14659/125000)⟩⟩, .regular ⟨.polynomial 3,[0, 3, 109, 99, 17],⟨areaIndex (1,3,9),true,(145409/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(145409/1000000)⟩, ⟨areaIndex (1,2,3),true,(14659/125000)⟩, ⟨areaIndex (5,8,9),true,(8459/25000)⟩,
   ⟨areaIndex (3,5,9),true,(5723/15625)⟩, ⟨areaIndex (3,4,9),true,(57641/200000)⟩, ⟨areaIndex (2,4,5),true,(165161/500000)⟩,
   ⟨areaIndex (2,3,4),true,(74999/250000)⟩, ⟨areaIndex (1,5,8),true,(61493/200000)⟩, ⟨areaIndex (1,2,4),true,(306791/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(120791/1000000)⟩, ⟨areaIndex (3,8,9),true,(20441/200000)⟩, ⟨areaIndex (2,3,8),true,(28499/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[6, 89, 101, 91, 74],⟨areaIndex (2,3,8),true,(114007/1000000)⟩⟩, .regular ⟨.polynomial 24,[92, 4, 5, 90, 75],⟨areaIndex (3,8,9),true,(13027/125000)⟩⟩,
   .regular ⟨.polynomial 7,[126, 26, 118, 111, 79],⟨areaIndex (0,3,5),true,(55843/500000)⟩⟩, .regular ⟨.polynomial 8,[109, 92, 10, 94, 74],⟨areaIndex (4,5,8),true,(13053/125000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 102, 99, 96, 104, 20, 24],⟨areaIndex (4,7,9),true,(103319/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 102, 96],⟨areaIndex (2,3,4),true,(300007/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[97, 95, 2],⟨areaIndex (3,4,5),true,(36303/125000)⟩⟩, .regular ⟨.polynomial 27,[98, 5, 92],⟨areaIndex (3,4,9),true,(36277/125000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 3, 92],⟨areaIndex (4,5,9),true,(340641/1000000)⟩⟩, .regular ⟨.polynomial 14,[10],⟨areaIndex (1,2,5),true,(14659/125000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,5),false,(88697/125000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (2,4,5),false,(699993/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(699993/1000000)⟩, ⟨areaIndex (2,3,5),false,(88697/125000)⟩, ⟨areaIndex (1,2,5),true,(14659/125000)⟩,
   ⟨areaIndex (4,5,9),true,(340641/1000000)⟩, ⟨areaIndex (3,4,9),true,(36277/125000)⟩, ⟨areaIndex (3,4,5),true,(36303/125000)⟩,
   ⟨areaIndex (2,3,4),true,(300007/1000000)⟩, ⟨areaIndex (4,7,9),true,(103319/1000000)⟩, ⟨areaIndex (4,5,8),true,(13053/125000)⟩,
   ⟨areaIndex (0,3,5),true,(55843/500000)⟩, ⟨areaIndex (3,8,9),true,(13027/125000)⟩, ⟨areaIndex (2,3,8),true,(114007/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[17],⟨areaIndex (2,3,4),false,(334839/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[93, 26, 126, 131, 129, 6, 4],⟨areaIndex (4,5,7),true,(9099/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[94, 27, 127, 132, 28, 103, 16],⟨areaIndex (5,7,8),true,(1231/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[94, 106, 121, 82, 139, 12, 131],⟨areaIndex (0,5,8),true,(98829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 2, 112, 114, 116, 8, 19],⟨areaIndex (3,7,9),true,(38877/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[5, 3, 113, 115, 111, 102, 19],⟨areaIndex (7,8,9),true,(62799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[92, 14, 107, 109, 12, 119],⟨areaIndex (2,3,8),true,(114009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[93, 15, 108, 110, 11, 22],⟨areaIndex (3,8,9),true,(104537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[92, 104, 15, 6, 28, 10, 131],⟨areaIndex (1,2,7),true,(122541/1000000)⟩⟩, .regular ⟨.polynomial 18,[0, 128, 119],⟨areaIndex (1,2,4),true,(308541/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[127, 125, 7],⟨areaIndex (1,5,8),true,(3091/10000)⟩⟩, .regular ⟨.polynomial 20,[4, 120, 114],⟨areaIndex (2,3,4),true,(300009/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(300009/1000000)⟩, ⟨areaIndex (1,5,8),true,(3091/10000)⟩, ⟨areaIndex (1,2,4),true,(308541/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(122541/1000000)⟩, ⟨areaIndex (3,8,9),true,(104537/1000000)⟩, ⟨areaIndex (2,3,8),true,(114009/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(62799/500000)⟩, ⟨areaIndex (3,7,9),true,(38877/250000)⟩, ⟨areaIndex (0,5,8),true,(98829/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(1231/10000)⟩, ⟨areaIndex (4,5,7),true,(9099/62500)⟩, ⟨areaIndex (2,3,4),false,(334839/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[122, 120, 10],⟨areaIndex (2,4,5),true,(5181/15625)⟩⟩, .regular ⟨.polynomial 29,[116, 5, 110],⟨areaIndex (3,4,9),true,(290537/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[84, 9, 110],⟨areaIndex (3,5,9),true,(14729/40000)⟩⟩, .regular ⟨.polynomial 23,[12, 111, 9],⟨areaIndex (5,8,9),true,(170849/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 28, 139, 138, 104],⟨areaIndex (1,2,3),true,(122337/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 3, 139, 129, 16],⟨areaIndex (1,3,9),true,(149453/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[121, 3, 4, 119, 104],⟨areaIndex (3,8,9),true,(104899/1000000)⟩⟩, .regular ⟨.polynomial 7,[155, 24, 147, 140, 108],⟨areaIndex (0,3,5),true,(111869/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[138, 121, 9, 123, 103],⟨areaIndex (4,5,8),true,(20943/200000)⟩⟩, .regular ⟨.polynomial 26,[6, 131, 128, 125, 133, 19, 22],⟨areaIndex (4,7,9),true,(25977/250000)⟩⟩,
   .regular ⟨.polynomial 12,[125, 123, 1],⟨areaIndex (3,4,5),true,(58143/200000)⟩⟩, .regular ⟨.polynomial 27,[126, 4, 120],⟨areaIndex (3,4,9),true,(290899/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(290899/1000000)⟩, ⟨areaIndex (3,4,5),true,(58143/200000)⟩, ⟨areaIndex (4,7,9),true,(25977/250000)⟩,
   ⟨areaIndex (4,5,8),true,(20943/200000)⟩, ⟨areaIndex (0,3,5),true,(111869/1000000)⟩, ⟨areaIndex (3,8,9),true,(104899/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(149453/1000000)⟩, ⟨areaIndex (1,2,3),true,(122337/1000000)⟩, ⟨areaIndex (5,8,9),true,(170849/500000)⟩,
   ⟨areaIndex (3,5,9),true,(14729/40000)⟩, ⟨areaIndex (3,4,9),true,(290537/1000000)⟩, ⟨areaIndex (2,4,5),true,(5181/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[22, 2, 120],⟨areaIndex (4,5,9),true,(85623/250000)⟩⟩, .regular ⟨.polynomial 14,[8],⟨areaIndex (1,2,5),true,(122337/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,5),false,(141857/200000)⟩⟩, .regular ⟨.polynomial 16,[15],⟨areaIndex (2,4,5),false,(699991/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[15],⟨areaIndex (2,3,4),false,(10444/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[121, 24, 154, 159, 157, 6, 4],⟨areaIndex (4,5,7),true,(145837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[122, 25, 155, 160, 26, 131, 14],⟨areaIndex (5,7,8),true,(24707/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[122, 134, 149, 110, 167, 11, 159],⟨areaIndex (0,5,8),true,(49443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 2, 140, 142, 144, 8, 17],⟨areaIndex (3,7,9),true,(77929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[5, 3, 141, 143, 139, 130, 17],⟨areaIndex (7,8,9),true,(126041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[120, 13, 135, 137, 10, 19],⟨areaIndex (3,8,9),true,(26239/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[119, 131, 13, 5, 25, 9, 158],⟨areaIndex (1,2,7),true,(123469/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(123469/1000000)⟩, ⟨areaIndex (3,8,9),true,(26239/250000)⟩, ⟨areaIndex (7,8,9),true,(126041/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(77929/500000)⟩, ⟨areaIndex (0,5,8),true,(49443/500000)⟩, ⟨areaIndex (5,7,8),true,(24707/200000)⟩,
   ⟨areaIndex (4,5,7),true,(145837/1000000)⟩, ⟨areaIndex (2,3,4),false,(10444/15625)⟩, ⟨areaIndex (2,4,5),false,(699991/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(141857/200000)⟩, ⟨areaIndex (1,2,5),true,(122337/1000000)⟩, ⟨areaIndex (4,5,9),true,(85623/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[0, 155, 146],⟨areaIndex (1,2,4),true,(309469/1000000)⟩⟩, .regular ⟨.polynomial 19,[154, 152, 6],⟨areaIndex (1,5,8),true,(61907/200000)⟩⟩,
   .regular ⟨.polynomial 21,[148, 146, 8],⟨areaIndex (2,4,5),true,(331837/1000000)⟩⟩, .regular ⟨.polynomial 29,[142, 4, 136],⟨areaIndex (3,4,9),true,(72739/250000)⟩⟩,
   .regular ⟨.polynomial 22,[110, 7, 136],⟨areaIndex (3,5,9),true,(14743/40000)⟩⟩, .regular ⟨.polynomial 23,[10, 137, 7],⟨areaIndex (5,8,9),true,(21411/62500)⟩⟩,
   .regular ⟨.polynomial 2,[5, 24, 165, 164, 130],⟨areaIndex (1,2,3),true,(123887/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 3, 165, 155, 14],⟨areaIndex (1,3,9),true,(75243/500000)⟩⟩,
   .regular ⟨.polynomial 24,[147, 3, 4, 145, 130],⟨areaIndex (3,8,9),true,(105021/1000000)⟩⟩, .regular ⟨.polynomial 7,[181, 22, 173, 166, 134],⟨areaIndex (0,3,5),true,(22383/200000)⟩⟩,
   .regular ⟨.polynomial 8,[164, 147, 8, 149, 129],⟨areaIndex (4,5,8),true,(13099/125000)⟩⟩, .regular ⟨.polynomial 26,[6, 157, 154, 151, 159, 17, 20],⟨areaIndex (4,7,9),true,(10403/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(10403/100000)⟩, ⟨areaIndex (4,5,8),true,(13099/125000)⟩, ⟨areaIndex (0,3,5),true,(22383/200000)⟩,
   ⟨areaIndex (3,8,9),true,(105021/1000000)⟩, ⟨areaIndex (1,3,9),true,(75243/500000)⟩, ⟨areaIndex (1,2,3),true,(123887/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(21411/62500)⟩, ⟨areaIndex (3,5,9),true,(14743/40000)⟩, ⟨areaIndex (3,4,9),true,(72739/250000)⟩,
   ⟨areaIndex (2,4,5),true,(331837/1000000)⟩, ⟨areaIndex (1,5,8),true,(61907/200000)⟩, ⟨areaIndex (1,2,4),true,(309469/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 12,[151, 149, 1],⟨areaIndex (3,4,5),true,(36349/125000)⟩⟩, .regular ⟨.polynomial 27,[152, 4, 146],⟨areaIndex (3,4,9),true,(291021/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 2, 146],⟨areaIndex (4,5,9),true,(342867/1000000)⟩⟩, .regular ⟨.polynomial 14,[8],⟨areaIndex (1,2,5),true,(123887/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,5),false,(88651/125000)⟩⟩, .regular ⟨.polynomial 16,[14],⟨areaIndex (2,3,4),false,(668163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[146, 21, 179, 184, 182, 5, 3],⟨areaIndex (4,5,7),true,(14589/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[147, 22, 180, 185, 23, 156, 13],⟨areaIndex (5,7,8),true,(30913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[147, 159, 174, 135, 192, 10, 184],⟨areaIndex (0,5,8),true,(989/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[29, 2, 165, 167, 169, 7, 16],⟨areaIndex (3,7,9),true,(155921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[30, 3, 166, 168, 164, 155, 16],⟨areaIndex (7,8,9),true,(63079/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[145, 12, 160, 162, 9, 18],⟨areaIndex (3,8,9),true,(13129/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(13129/125000)⟩, ⟨areaIndex (7,8,9),true,(63079/500000)⟩, ⟨areaIndex (3,7,9),true,(155921/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(989/10000)⟩, ⟨areaIndex (5,7,8),true,(30913/250000)⟩, ⟨areaIndex (4,5,7),true,(14589/100000)⟩,
   ⟨areaIndex (2,3,4),false,(668163/1000000)⟩, ⟨areaIndex (2,3,5),false,(88651/125000)⟩, ⟨areaIndex (1,2,5),true,(123887/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(342867/1000000)⟩, ⟨areaIndex (3,4,9),true,(291021/1000000)⟩, ⟨areaIndex (3,4,5),true,(36349/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[144, 156, 12, 5, 23, 8, 183],⟨areaIndex (1,2,7),true,(123801/1000000)⟩⟩, .regular ⟨.polynomial 18,[0, 180, 171],⟨areaIndex (1,2,4),true,(309801/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[179, 177, 6],⟨areaIndex (1,5,8),true,(77413/250000)⟩⟩, .regular ⟨.polynomial 21,[173, 171, 8],⟨areaIndex (2,4,5),true,(33189/100000)⟩⟩,
   .regular ⟨.polynomial 29,[167, 4, 161],⟨areaIndex (3,4,9),true,(36379/125000)⟩⟩, .regular ⟨.polynomial 22,[135, 7, 161],⟨areaIndex (3,5,9),true,(184319/500000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 162, 7],⟨areaIndex (5,8,9),true,(34281/100000)⟩⟩, .regular ⟨.polynomial 2,[5, 23, 190, 189, 155],⟨areaIndex (1,2,3),true,(1243/10000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 3, 190, 180, 14],⟨areaIndex (1,3,9),true,(150737/1000000)⟩⟩, .regular ⟨.polynomial 24,[172, 3, 4, 170, 155],⟨areaIndex (3,8,9),true,(105043/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[206, 21, 198, 191, 159],⟨areaIndex (0,3,5),true,(13991/125000)⟩⟩, .regular ⟨.polynomial 8,[189, 172, 8, 174, 154],⟨areaIndex (4,5,8),true,(104813/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(104813/1000000)⟩, ⟨areaIndex (0,3,5),true,(13991/125000)⟩, ⟨areaIndex (3,8,9),true,(105043/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(150737/1000000)⟩, ⟨areaIndex (1,2,3),true,(1243/10000)⟩, ⟨areaIndex (5,8,9),true,(34281/100000)⟩,
   ⟨areaIndex (3,5,9),true,(184319/500000)⟩, ⟨areaIndex (3,4,9),true,(36379/125000)⟩, ⟨areaIndex (2,4,5),true,(33189/100000)⟩,
   ⟨areaIndex (1,5,8),true,(77413/250000)⟩, ⟨areaIndex (1,2,4),true,(309801/1000000)⟩, ⟨areaIndex (1,2,7),true,(123801/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[6, 182, 179, 176, 184, 17, 19],⟨areaIndex (4,7,9),true,(104057/1000000)⟩⟩, .regular ⟨.polynomial 12,[176, 174, 1],⟨areaIndex (3,4,5),true,(290813/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[177, 4, 171],⟨areaIndex (3,4,9),true,(291043/1000000)⟩⟩, .regular ⟨.polynomial 28,[20, 2, 171],⟨areaIndex (4,5,9),true,(342947/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8],⟨areaIndex (1,2,5),true,(1243/10000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,5),false,(709187/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[14],⟨areaIndex (2,3,4),false,(66811/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[171, 21, 204, 209, 207, 5, 3],⟨areaIndex (4,5,7),true,(72951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[172, 22, 205, 210, 23, 181, 13],⟨areaIndex (5,7,8),true,(123683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[172, 184, 199, 160, 217, 10, 209],⟨areaIndex (0,5,8),true,(19781/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[54, 2, 190, 192, 194, 7, 16],⟨areaIndex (3,7,9),true,(38983/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[55, 3, 191, 193, 189, 180, 16],⟨areaIndex (7,8,9),true,(126189/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(126189/1000000)⟩, ⟨areaIndex (3,7,9),true,(38983/250000)⟩, ⟨areaIndex (0,5,8),true,(19781/200000)⟩,
   ⟨areaIndex (5,7,8),true,(123683/1000000)⟩, ⟨areaIndex (4,5,7),true,(72951/500000)⟩, ⟨areaIndex (2,3,4),false,(66811/100000)⟩,
   ⟨areaIndex (2,3,5),false,(709187/1000000)⟩, ⟨areaIndex (1,2,5),true,(1243/10000)⟩, ⟨areaIndex (4,5,9),true,(342947/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(291043/1000000)⟩, ⟨areaIndex (3,4,5),true,(290813/1000000)⟩, ⟨areaIndex (4,7,9),true,(104057/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[170, 12, 185, 187, 9, 18],⟨areaIndex (3,8,9),true,(21009/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[169, 181, 12, 5, 23, 8, 208],⟨areaIndex (1,2,7),true,(123899/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 205, 196],⟨areaIndex (1,2,4),true,(309899/1000000)⟩⟩, .regular ⟨.polynomial 19,[204, 202, 6],⟨areaIndex (1,5,8),true,(309683/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[198, 196, 8],⟨areaIndex (2,4,5),true,(165951/500000)⟩⟩, .regular ⟨.polynomial 29,[192, 4, 186],⟨areaIndex (3,4,9),true,(58209/200000)⟩⟩,
   .regular ⟨.polynomial 22,[160, 7, 186],⟨areaIndex (3,5,9),true,(368649/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 187, 7],⟨areaIndex (5,8,9),true,(42859/125000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 23, 215, 214, 180],⟨areaIndex (1,2,3),true,(31101/250000)⟩⟩, .regular ⟨.polynomial 3,[0, 3, 215, 205, 14],⟨areaIndex (1,3,9),true,(150797/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[197, 3, 4, 195, 180],⟨areaIndex (3,8,9),true,(105047/1000000)⟩⟩, .regular ⟨.polynomial 8,[213, 196, 7, 198, 178],⟨areaIndex (4,5,8),true,(104819/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(104819/1000000)⟩, ⟨areaIndex (3,8,9),true,(105047/1000000)⟩, ⟨areaIndex (1,3,9),true,(150797/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(31101/250000)⟩, ⟨areaIndex (5,8,9),true,(42859/125000)⟩, ⟨areaIndex (3,5,9),true,(368649/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(58209/200000)⟩, ⟨areaIndex (2,4,5),true,(165951/500000)⟩, ⟨areaIndex (1,5,8),true,(309683/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(309899/1000000)⟩, ⟨areaIndex (1,2,7),true,(123899/1000000)⟩, ⟨areaIndex (3,8,9),true,(21009/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[5, 206, 203, 200, 208, 16, 18],⟨areaIndex (4,7,9),true,(104063/1000000)⟩⟩, .regular ⟨.polynomial 12,[200, 198, 1],⟨areaIndex (3,4,5),true,(290819/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[201, 3, 195],⟨areaIndex (3,4,9),true,(291047/1000000)⟩⟩, .regular ⟨.polynomial 28,[19, 2, 195],⟨areaIndex (4,5,9),true,(68593/200000)⟩⟩,
   .regular ⟨.polynomial 14,[7],⟨areaIndex (1,2,5),true,(31101/250000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,5),false,(709181/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13],⟨areaIndex (2,3,4),false,(334049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[195, 20, 228, 233, 231, 5, 3],⟨areaIndex (4,5,7),true,(29181/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[196, 21, 229, 234, 22, 205, 12],⟨areaIndex (5,7,8),true,(30923/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[77, 1, 213, 215, 217, 6, 14],⟨areaIndex (3,7,9),true,(77967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[192, 10, 207, 209, 7, 15],⟨areaIndex (3,8,9),true,(13131/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[191, 203, 10, 3, 20, 6, 230],⟨areaIndex (1,2,7),true,(61963/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(61963/500000)⟩, ⟨areaIndex (3,8,9),true,(13131/125000)⟩, ⟨areaIndex (3,7,9),true,(77967/500000)⟩,
   ⟨areaIndex (5,7,8),true,(30923/250000)⟩, ⟨areaIndex (4,5,7),true,(29181/200000)⟩, ⟨areaIndex (2,3,4),false,(334049/500000)⟩,
   ⟨areaIndex (2,3,5),false,(709181/1000000)⟩, ⟨areaIndex (1,2,5),true,(31101/250000)⟩, ⟨areaIndex (4,5,9),true,(68593/200000)⟩,
   ⟨areaIndex (3,4,9),true,(291047/1000000)⟩, ⟨areaIndex (3,4,5),true,(290819/1000000)⟩, ⟨areaIndex (4,7,9),true,(104063/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 18,[0, 227, 218],⟨areaIndex (1,2,4),true,(154963/500000)⟩⟩, .regular ⟨.polynomial 19,[226, 224, 4],⟨areaIndex (1,5,8),true,(77423/250000)⟩⟩,
   .regular ⟨.polynomial 29,[213, 3, 207],⟨areaIndex (3,4,9),true,(36381/125000)⟩⟩, .regular ⟨.polynomial 22,[181, 5, 207],⟨areaIndex (3,5,9),true,(368651/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 18, 235, 234, 200],⟨areaIndex (1,2,3),true,(124429/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 2, 235, 225, 10],⟨areaIndex (1,3,9),true,(150811/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[232, 215, 4, 217, 197],⟨areaIndex (4,5,8),true,(5241/50000)⟩⟩, .regular ⟨.polynomial 26,[3, 225, 222, 219, 227, 11, 13],⟨areaIndex (4,7,9),true,(1626/15625)⟩⟩,
   .regular ⟨.polynomial 12,[219, 217, 1],⟨areaIndex (3,4,5),true,(14541/50000)⟩⟩, .regular ⟨.polynomial 28,[13, 1, 213],⟨areaIndex (4,5,9),true,(342969/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (1,2,5),true,(124429/1000000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,5),false,(35459/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(35459/50000)⟩, ⟨areaIndex (1,2,5),true,(124429/1000000)⟩, ⟨areaIndex (4,5,9),true,(342969/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(14541/50000)⟩, ⟨areaIndex (4,7,9),true,(1626/15625)⟩, ⟨areaIndex (4,5,8),true,(5241/50000)⟩,
   ⟨areaIndex (1,3,9),true,(150811/1000000)⟩, ⟨areaIndex (1,2,3),true,(124429/1000000)⟩, ⟨areaIndex (3,5,9),true,(368651/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(36381/125000)⟩, ⟨areaIndex (1,5,8),true,(77423/250000)⟩, ⟨areaIndex (1,2,4),true,(154963/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[212, 14, 245, 250, 248, 3, 2],⟨areaIndex (4,5,7),true,(72953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[93, 0, 229, 231, 233, 10, 9],⟨areaIndex (3,7,9),true,(31187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[206, 218, 6, 1, 13, 3, 245],⟨areaIndex (1,2,7),true,(123933/1000000)⟩⟩, .regular ⟨.polynomial 17,[253, 248, 1],⟨areaIndex (0,3,9),true,(68387/200000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 243, 234],⟨areaIndex (1,2,4),true,(309933/1000000)⟩⟩, .regular ⟨.polynomial 22,[195, 3, 221],⟨areaIndex (3,5,9),true,(92163/250000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 12, 249, 248, 214],⟨areaIndex (1,2,3),true,(24887/200000)⟩⟩, .regular ⟨.polynomial 26,[1, 237, 234, 231, 239, 6, 7],⟨areaIndex (4,7,9),true,(20813/200000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (1,2,5),true,(24887/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[213, 225, 1, 8, 4, 0, 252],⟨areaIndex (1,2,7),true,(61967/500000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 249, 240],⟨areaIndex (1,2,4),true,(154967/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(154967/500000)⟩, ⟨areaIndex (1,2,7),true,(61967/500000)⟩, ⟨areaIndex (1,2,5),true,(24887/200000)⟩,
   ⟨areaIndex (4,7,9),true,(20813/200000)⟩, ⟨areaIndex (1,2,3),true,(24887/200000)⟩, ⟨areaIndex (3,5,9),true,(92163/250000)⟩,
   ⟨areaIndex (1,2,4),true,(309933/1000000)⟩, ⟨areaIndex (0,3,9),true,(68387/200000)⟩, ⟨areaIndex (1,2,7),true,(123933/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(31187/200000)⟩, ⟨areaIndex (4,5,7),true,(72953/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(68387/200000)⟩,
   ⟨areaIndex (1,2,4),true,(154967/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmmmStage0
