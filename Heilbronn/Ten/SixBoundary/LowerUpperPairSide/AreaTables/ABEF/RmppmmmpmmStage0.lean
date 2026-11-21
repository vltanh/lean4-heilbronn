module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(836079/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(567323/1000000)), ((212863/1000000),(195829/250000)), ((137607/500000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(277953/500000))]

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
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(78532958113/100000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(79765106967/100000000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,4),false,(332534497341/500000000000)⟩, ⟨areaIndex (0,1,3),false,(877912248297/1000000000000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (78532958113/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (79765106967/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (332534497341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (877912248297/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164275547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .six 0 7 3 4 5 9

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 1 4 0 3 7 9

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 2 5 1 3 4 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (0,3,7,9)

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (2,3,4,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def terms7 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms8 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation10 : Relation := .fan (0,1,8) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (0,2,3) 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .fan (0,2,8) 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (0,3,9) 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .fan (2,3,4) 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (2,4,5) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (3,5,9) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (5,8,9) 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨3,4,5,8,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 7 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 5 1 2 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 7 2 3 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,4,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (4,5,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (1,4,5) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (3,4,9) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   clause7_holds S hs,
   clause8_holds S hs,
   clause9_holds S hs,
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[30, 17, 29, 19, 3],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 1,[57, 22, 49, 38, 6],⟨areaIndex (0,3,5),true,(2971/31250)⟩⟩,
   .regular ⟨.polynomial 2,[23, 47, 15, 52, 20, 49, 3],⟨areaIndex (0,4,7),true,(19123/200000)⟩⟩, .regular ⟨.polynomial 3,[53, 37, 48, 41, 52, 38, 10],⟨areaIndex (3,7,9),true,(97961/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 28, 24, 46, 39, 33, 8],⟨areaIndex (1,3,7),true,(59667/500000)⟩⟩, .regular ⟨.polynomial 5,[55, 50, 1],⟨areaIndex (0,3,9),true,(283961/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 31, 25],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩, .support 7 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [27, 10] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩,
   .regular ⟨.polynomial 8,[29],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 9,[2],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩,
   .regular ⟨.polynomial 9,[37],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[18, 46, 8, 66, 63, 51, 36],⟨areaIndex (2,7,8),true,(119009/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(119009/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (0,3,9),true,(283961/1000000)⟩, ⟨areaIndex (1,3,7),true,(59667/500000)⟩, ⟨areaIndex (3,7,9),true,(97961/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(19123/200000)⟩, ⟨areaIndex (0,3,5),true,(2971/31250)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[19, 47, 9, 67, 6, 48, 30],⟨areaIndex (3,7,9),true,(9107/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[20, 48, 10, 68, 57, 44, 24],⟨areaIndex (7,8,9),true,(119009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[20, 1, 59, 64, 62, 35, 27],⟨areaIndex (4,5,7),true,(136951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[21, 2, 60, 65, 61, 32, 24],⟨areaIndex (5,7,8),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[21, 1, 49, 51, 59, 9, 45],⟨areaIndex (2,3,7),true,(165043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[6, 36, 42, 16, 8, 7],⟨areaIndex (2,5,8),false,(625289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[9, 10, 42, 1, 7, 21],⟨areaIndex (3,4,7),false,(74581/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 3, 7, 43, 76, 75, 73],⟨areaIndex (0,1,7),true,(15083/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[23, 34, 37, 39, 70, 17, 67],⟨areaIndex (0,7,8),true,(11677/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[24, 35, 38, 40, 14, 50],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[25, 36, 39, 41, 13, 12],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, true⟩,[26, 37, 40, 42, 24, 23],⟨areaIndex (5,8,9),false,(679889/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(679889/1000000)⟩, ⟨areaIndex (2,5,8),false,(301689/500000)⟩, ⟨areaIndex (2,3,8),true,(28369/250000)⟩,
   ⟨areaIndex (0,7,8),true,(11677/125000)⟩, ⟨areaIndex (0,1,7),true,(15083/125000)⟩, ⟨areaIndex (3,4,7),false,(74581/125000)⟩,
   ⟨areaIndex (2,5,8),false,(625289/1000000)⟩, ⟨areaIndex (2,3,7),true,(165043/1000000)⟩, ⟨areaIndex (5,7,8),true,(4599/40000)⟩,
   ⟨areaIndex (4,5,7),true,(136951/1000000)⟩, ⟨areaIndex (7,8,9),true,(119009/1000000)⟩, ⟨areaIndex (3,7,9),true,(9107/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 36, 40, 43, 22, 72, 71],⟨areaIndex (0,5,8),true,(46661/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[27, 36, 40, 44, 20, 60, 57],⟨areaIndex (1,7,8),true,(6033/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[2, 12, 36, 10, 79, 78, 77],⟨areaIndex (0,2,7),true,(59221/500000)⟩⟩, .regular ⟨.polynomial 10,[7, 6, 1],⟨areaIndex (0,1,8),true,(19413/62500)⟩⟩,
   .regular ⟨.polynomial 11,[1, 78, 11],⟨areaIndex (0,2,3),true,(75297/200000)⟩⟩, .regular ⟨.polynomial 12,[2, 8, 17],⟨areaIndex (0,2,8),true,(330867/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[80, 75, 17],⟨areaIndex (0,3,9),true,(5183/15625)⟩⟩, .regular ⟨.polynomial 14,[9, 56, 50],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 15,[58, 56, 17],⟨areaIndex (2,4,5),true,(322951/1000000)⟩⟩, .regular ⟨.polynomial 16,[25, 20, 43],⟨areaIndex (3,5,9),true,(358429/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 44, 20],⟨areaIndex (5,8,9),true,(40873/125000)⟩⟩, .regular ⟨.polynomial 18,[78, 1, 72, 63, 26],⟨areaIndex (1,3,9),true,(99887/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(99887/1000000)⟩, ⟨areaIndex (5,8,9),true,(40873/125000)⟩, ⟨areaIndex (3,5,9),true,(358429/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(322951/1000000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩, ⟨areaIndex (0,3,9),true,(5183/15625)⟩,
   ⟨areaIndex (0,2,8),true,(330867/1000000)⟩, ⟨areaIndex (0,2,3),true,(75297/200000)⟩, ⟨areaIndex (0,1,8),true,(19413/62500)⟩,
   ⟨areaIndex (0,2,7),true,(59221/500000)⟩, ⟨areaIndex (1,7,8),true,(6033/62500)⟩, ⟨areaIndex (0,5,8),true,(46661/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 0,[4, 53, 65, 55, 39],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩, .regular ⟨.polynomial 19,[56, 3, 55, 54, 40],⟨areaIndex (3,8,9),true,(50751/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 85, 59, 11, 5, 88, 29],⟨areaIndex (0,4,7),true,(126117/1000000)⟩⟩, .regular ⟨.polynomial 4,[77, 63, 59, 81, 74, 68, 29],⟨areaIndex (1,3,7),true,(16917/125000)⟩⟩,
   .regular ⟨.polynomial 21,[80, 6, 62, 77, 79, 57, 31],⟨areaIndex (1,8,9),true,(55941/500000)⟩⟩, .regular ⟨.polynomial 22,[7, 67, 64, 61, 69, 26, 32],⟨areaIndex (4,7,9),true,(19977/200000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 67, 61],⟨areaIndex (2,3,4),true,(74981/250000)⟩⟩, .regular ⟨.polynomial 23,[62, 5, 54],⟨areaIndex (3,4,9),true,(143751/500000)⟩⟩,
   .regular ⟨.polynomial 24,[29, 2, 54],⟨areaIndex (4,5,9),true,(82459/250000)⟩⟩, .regular ⟨.polynomial 9,[2],⟨areaIndex (2,4,5),false,(175019/250000)⟩⟩,
   .regular ⟨.polynomial 9,[13],⟨areaIndex (2,3,4),false,(677049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[54, 82, 8, 27, 18, 90, 4],⟨areaIndex (2,3,7),true,(170183/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(170183/1000000)⟩, ⟨areaIndex (2,3,4),false,(677049/1000000)⟩, ⟨areaIndex (2,4,5),false,(175019/250000)⟩,
   ⟨areaIndex (4,5,9),true,(82459/250000)⟩, ⟨areaIndex (3,4,9),true,(143751/500000)⟩, ⟨areaIndex (2,3,4),true,(74981/250000)⟩,
   ⟨areaIndex (4,7,9),true,(19977/200000)⟩, ⟨areaIndex (1,8,9),true,(55941/500000)⟩, ⟨areaIndex (1,3,7),true,(16917/125000)⟩,
   ⟨areaIndex (0,4,7),true,(126117/1000000)⟩, ⟨areaIndex (3,8,9),true,(50751/500000)⟩, ⟨areaIndex (2,3,8),true,(28481/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[55, 83, 9, 28, 18, 88, 73],⟨areaIndex (2,7,8),true,(63131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[56, 84, 10, 29, 18, 13, 5],⟨areaIndex (3,7,9),true,(166343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[56, 0, 95, 100, 98, 71, 5],⟨areaIndex (4,5,7),true,(142957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[57, 1, 96, 101, 26, 68, 16],⟨areaIndex (5,7,8),true,(120713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[57, 1, 85, 87, 11, 63, 17],⟨areaIndex (7,8,9),true,(6449/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 72, 78, 16, 94, 13, 88],⟨areaIndex (1,7,8),true,(19763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[45, 46, 78, 6, 7, 57],⟨areaIndex (3,4,7),false,(141941/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[32, 3, 6, 79, 112, 111, 27],⟨areaIndex (0,1,7),true,(6327/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[59, 70, 73, 75, 106, 17, 103],⟨areaIndex (0,7,8),true,(98273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[60, 71, 74, 76, 14, 86],⟨areaIndex (2,3,8),true,(28499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[61, 72, 75, 77, 49, 12],⟨areaIndex (2,5,8),false,(602859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[62, 73, 76, 78, 15, 25],⟨areaIndex (3,8,9),true,(12857/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(12857/125000)⟩, ⟨areaIndex (2,5,8),false,(602859/1000000)⟩, ⟨areaIndex (2,3,8),true,(28499/250000)⟩,
   ⟨areaIndex (0,7,8),true,(98273/1000000)⟩, ⟨areaIndex (0,1,7),true,(6327/50000)⟩, ⟨areaIndex (3,4,7),false,(141941/250000)⟩,
   ⟨areaIndex (1,7,8),true,(19763/200000)⟩, ⟨areaIndex (7,8,9),true,(6449/50000)⟩, ⟨areaIndex (5,7,8),true,(120713/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(142957/1000000)⟩, ⟨areaIndex (3,7,9),true,(166343/1000000)⟩, ⟨areaIndex (2,7,8),true,(63131/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 72, 76, 79, 58, 108, 107],⟨areaIndex (0,5,8),true,(93339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[37, 8, 71, 9, 114, 31, 112],⟨areaIndex (0,2,7),true,(125537/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 5, 8],⟨areaIndex (0,1,8),true,(80907/250000)⟩⟩, .regular ⟨.polynomial 11,[1, 113, 15],⟨areaIndex (0,2,3),true,(4859/12500)⟩⟩,
   .regular ⟨.polynomial 12,[2, 7, 15],⟨areaIndex (0,2,8),true,(43759/125000)⟩⟩, .regular ⟨.polynomial 13,[115, 110, 15],⟨areaIndex (0,3,9),true,(352343/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[101, 99, 15],⟨areaIndex (1,4,5),true,(328957/1000000)⟩⟩, .regular ⟨.polynomial 14,[9, 92, 86],⟨areaIndex (2,3,4),true,(74999/250000)⟩⟩,
   .regular ⟨.polynomial 15,[94, 92, 17],⟨areaIndex (2,4,5),true,(328957/1000000)⟩⟩, .regular ⟨.polynomial 26,[88, 9, 80],⟨areaIndex (3,4,9),true,(36107/125000)⟩⟩,
   .regular ⟨.polynomial 16,[62, 20, 80],⟨areaIndex (3,5,9),true,(18953/50000)⟩⟩, .regular ⟨.polynomial 17,[19, 81, 18],⟨areaIndex (5,8,9),true,(342693/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(342693/1000000)⟩, ⟨areaIndex (3,5,9),true,(18953/50000)⟩, ⟨areaIndex (3,4,9),true,(36107/125000)⟩,
   ⟨areaIndex (2,4,5),true,(328957/1000000)⟩, ⟨areaIndex (2,3,4),true,(74999/250000)⟩, ⟨areaIndex (1,4,5),true,(328957/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(352343/1000000)⟩, ⟨areaIndex (0,2,8),true,(43759/125000)⟩, ⟨areaIndex (0,2,3),true,(4859/12500)⟩,
   ⟨areaIndex (0,1,8),true,(80907/250000)⟩, ⟨areaIndex (0,2,7),true,(125537/1000000)⟩, ⟨areaIndex (0,5,8),true,(93339/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[115, 1, 109, 100, 63],⟨areaIndex (1,3,9),true,(25637/250000)⟩⟩, .regular ⟨.polynomial 0,[5, 90, 102, 92, 76],⟨areaIndex (2,3,8),true,(114007/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[93, 3, 4, 91, 77],⟨areaIndex (3,8,9),true,(26589/250000)⟩⟩, .regular ⟨.polynomial 20,[7, 122, 96, 13, 6, 125, 66],⟨areaIndex (0,4,7),true,(25941/200000)⟩⟩,
   .regular ⟨.polynomial 4,[114, 100, 96, 118, 111, 105, 30],⟨areaIndex (1,3,7),true,(67983/500000)⟩⟩, .regular ⟨.polynomial 21,[117, 6, 99, 114, 116, 94, 68],⟨areaIndex (1,8,9),true,(7159/62500)⟩⟩,
   .regular ⟨.polynomial 6,[4, 103, 97],⟨areaIndex (2,3,4),true,(300007/1000000)⟩⟩, .regular ⟨.polynomial 23,[98, 4, 90],⟨areaIndex (3,4,9),true,(73089/250000)⟩⟩,
   .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [100, 33] ⟨areaIndex (2,4,7),true,(1887/20000)⟩, .regular ⟨.polynomial 9,[2],⟨areaIndex (2,4,5),false,(699993/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[13],⟨areaIndex (2,3,4),false,(671043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[91, 6, 133, 27, 131, 16, 104],⟨areaIndex (4,5,7),true,(28961/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(28961/200000)⟩, ⟨areaIndex (2,3,4),false,(671043/1000000)⟩, ⟨areaIndex (2,4,5),false,(699993/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(1887/20000)⟩, ⟨areaIndex (3,4,9),true,(73089/250000)⟩, ⟨areaIndex (2,3,4),true,(300007/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(7159/62500)⟩, ⟨areaIndex (1,3,7),true,(67983/500000)⟩, ⟨areaIndex (0,4,7),true,(25941/200000)⟩,
   ⟨areaIndex (3,8,9),true,(26589/250000)⟩, ⟨areaIndex (2,3,8),true,(114007/1000000)⟩, ⟨areaIndex (1,3,9),true,(25637/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[91, 119, 8, 28, 20, 127, 5],⟨areaIndex (2,3,7),true,(86869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[92, 120, 9, 29, 20, 125, 110],⟨areaIndex (2,7,8),true,(128947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[93, 121, 10, 30, 20, 13, 6],⟨areaIndex (3,7,9),true,(21699/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[93, 0, 132, 137, 26, 104, 15],⟨areaIndex (5,7,8),true,(4903/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[93, 4, 121, 123, 10, 99, 16],⟨areaIndex (7,8,9),true,(131747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 108, 114, 15, 130, 12, 124],⟨areaIndex (1,7,8),true,(49477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[81, 82, 114, 5, 7, 93],⟨areaIndex (3,4,7),false,(563521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[32, 3, 5, 115, 148, 147, 28],⟨areaIndex (0,1,7),true,(128577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[95, 106, 109, 111, 142, 16, 139],⟨areaIndex (0,7,8),true,(24711/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[96, 107, 110, 112, 14, 122],⟨areaIndex (2,3,8),true,(114009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[97, 108, 111, 113, 85, 12],⟨areaIndex (2,5,8),false,(301423/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[98, 109, 112, 114, 15, 24],⟨areaIndex (3,8,9),true,(53457/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(53457/500000)⟩, ⟨areaIndex (2,5,8),false,(301423/500000)⟩, ⟨areaIndex (2,3,8),true,(114009/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(24711/250000)⟩, ⟨areaIndex (0,1,7),true,(128577/1000000)⟩, ⟨areaIndex (3,4,7),false,(563521/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(49477/500000)⟩, ⟨areaIndex (7,8,9),true,(131747/1000000)⟩, ⟨areaIndex (5,7,8),true,(4903/40000)⟩,
   ⟨areaIndex (3,7,9),true,(21699/125000)⟩, ⟨areaIndex (2,7,8),true,(128947/1000000)⟩, ⟨areaIndex (2,3,7),true,(86869/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 108, 112, 115, 94, 144, 143],⟨areaIndex (0,5,8),true,(93341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[73, 8, 107, 9, 150, 32, 148],⟨areaIndex (0,2,7),true,(32041/250000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 5, 8],⟨areaIndex (0,1,8),true,(2611/8000)⟩⟩, .regular ⟨.polynomial 11,[1, 149, 14],⟨areaIndex (0,2,3),true,(197451/500000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 7, 14],⟨areaIndex (0,2,8),true,(71191/200000)⟩⟩, .regular ⟨.polynomial 13,[151, 146, 14],⟨areaIndex (0,3,9),true,(44949/125000)⟩⟩,
   .regular ⟨.polynomial 25,[137, 135, 18],⟨areaIndex (1,4,5),true,(66161/200000)⟩⟩, .regular ⟨.polynomial 14,[9, 128, 122],⟨areaIndex (2,3,4),true,(300009/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 128, 20],⟨areaIndex (2,4,5),true,(66431/200000)⟩⟩, .regular ⟨.polynomial 26,[124, 9, 116],⟨areaIndex (3,4,9),true,(146457/500000)⟩⟩,
   .regular ⟨.polynomial 16,[98, 19, 116],⟨areaIndex (3,5,9),true,(386309/1000000)⟩⟩, .regular ⟨.polynomial 17,[19, 117, 18],⟨areaIndex (5,8,9),true,(173661/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(173661/500000)⟩, ⟨areaIndex (3,5,9),true,(386309/1000000)⟩, ⟨areaIndex (3,4,9),true,(146457/500000)⟩,
   ⟨areaIndex (2,4,5),true,(66431/200000)⟩, ⟨areaIndex (2,3,4),true,(300009/1000000)⟩, ⟨areaIndex (1,4,5),true,(66161/200000)⟩,
   ⟨areaIndex (0,3,9),true,(44949/125000)⟩, ⟨areaIndex (0,2,8),true,(71191/200000)⟩, ⟨areaIndex (0,2,3),true,(197451/500000)⟩,
   ⟨areaIndex (0,1,8),true,(2611/8000)⟩, ⟨areaIndex (0,2,7),true,(32041/250000)⟩, ⟨areaIndex (0,5,8),true,(93341/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 18,[151, 1, 145, 136, 99],⟨areaIndex (1,3,9),true,(103483/1000000)⟩⟩, .regular ⟨.polynomial 19,[128, 2, 3, 126, 112],⟨areaIndex (3,8,9),true,(108157/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 157, 131, 12, 5, 160, 101],⟨areaIndex (0,4,7),true,(26227/200000)⟩⟩, .regular ⟨.polynomial 4,[149, 135, 131, 153, 146, 140, 29],⟨areaIndex (1,3,7),true,(67991/500000)⟩⟩,
   .regular ⟨.polynomial 21,[152, 5, 134, 149, 151, 129, 103],⟨areaIndex (1,8,9),true,(115479/1000000)⟩⟩, .regular ⟨.polynomial 23,[132, 3, 124],⟨areaIndex (3,4,9),true,(294157/1000000)⟩⟩,
   .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [134, 31] ⟨areaIndex (2,4,7),true,(23997/250000)⟩, .regular ⟨.polynomial 9,[11],⟨areaIndex (2,4,5),false,(699991/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[11],⟨areaIndex (2,3,4),false,(133569/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[125, 5, 167, 25, 165, 14, 138],⟨areaIndex (4,5,7),true,(18179/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[125, 153, 7, 26, 18, 161, 14],⟨areaIndex (2,3,7),true,(175237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[126, 154, 8, 27, 18, 159, 144],⟨areaIndex (2,7,8),true,(12977/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(12977/100000)⟩, ⟨areaIndex (2,3,7),true,(175237/1000000)⟩, ⟨areaIndex (4,5,7),true,(18179/125000)⟩,
   ⟨areaIndex (2,3,4),false,(133569/200000)⟩, ⟨areaIndex (2,4,5),false,(699991/1000000)⟩, ⟨areaIndex (2,4,7),true,(23997/250000)⟩,
   ⟨areaIndex (3,4,9),true,(294157/1000000)⟩, ⟨areaIndex (1,8,9),true,(115479/1000000)⟩, ⟨areaIndex (1,3,7),true,(67991/500000)⟩,
   ⟨areaIndex (0,4,7),true,(26227/200000)⟩, ⟨areaIndex (3,8,9),true,(108157/1000000)⟩, ⟨areaIndex (1,3,9),true,(103483/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[127, 155, 9, 28, 18, 11, 6],⟨areaIndex (3,7,9),true,(88079/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[127, 0, 166, 171, 24, 138, 13],⟨areaIndex (5,7,8),true,(30781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[127, 4, 155, 157, 9, 133, 14],⟨areaIndex (7,8,9),true,(663/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 142, 148, 29, 164, 11, 158],⟨areaIndex (1,7,8),true,(19797/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[115, 116, 148, 5, 7, 127],⟨areaIndex (3,4,7),false,(140333/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[30, 3, 5, 149, 182, 181, 26],⟨areaIndex (0,1,7),true,(64501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[129, 140, 143, 145, 176, 15, 173],⟨areaIndex (0,7,8),true,(1548/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[130, 141, 144, 146, 118, 11],⟨areaIndex (2,5,8),false,(120569/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[131, 142, 145, 147, 14, 21],⟨areaIndex (3,8,9),true,(21671/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 141, 145, 148, 127, 177, 176],⟨areaIndex (0,5,8),true,(93343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[106, 7, 140, 8, 183, 29, 181],⟨areaIndex (0,2,7),true,(16121/125000)⟩⟩, .regular ⟨.polynomial 10,[5, 4, 7],⟨areaIndex (0,1,8),true,(327059/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(327059/1000000)⟩, ⟨areaIndex (0,2,7),true,(16121/125000)⟩, ⟨areaIndex (0,5,8),true,(93343/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(21671/200000)⟩, ⟨areaIndex (2,5,8),false,(120569/200000)⟩, ⟨areaIndex (0,7,8),true,(1548/15625)⟩,
   ⟨areaIndex (0,1,7),true,(64501/500000)⟩, ⟨areaIndex (3,4,7),false,(140333/250000)⟩, ⟨areaIndex (1,7,8),true,(19797/200000)⟩,
   ⟨areaIndex (7,8,9),true,(663/5000)⟩, ⟨areaIndex (5,7,8),true,(30781/250000)⟩, ⟨areaIndex (3,7,9),true,(88079/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 11,[1, 182, 13],⟨areaIndex (0,2,3),true,(79441/200000)⟩⟩, .regular ⟨.polynomial 12,[2, 6, 13],⟨areaIndex (0,2,8),true,(35781/100000)⟩⟩,
   .regular ⟨.polynomial 13,[184, 179, 13],⟨areaIndex (0,3,9),true,(181079/500000)⟩⟩, .regular ⟨.polynomial 25,[170, 168, 17],⟨areaIndex (1,4,5),true,(41429/125000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 160, 18],⟨areaIndex (2,4,5),true,(16721/50000)⟩⟩, .regular ⟨.polynomial 26,[156, 8, 148],⟨areaIndex (3,4,9),true,(58871/200000)⟩⟩,
   .regular ⟨.polynomial 16,[130, 17, 148],⟨areaIndex (3,5,9),true,(3111/8000)⟩⟩, .regular ⟨.polynomial 17,[17, 149, 16],⟨areaIndex (5,8,9),true,(87181/250000)⟩⟩,
   .regular ⟨.polynomial 18,[183, 1, 177, 168, 131],⟨areaIndex (1,3,9),true,(51907/500000)⟩⟩, .regular ⟨.polynomial 19,[160, 2, 3, 158, 144],⟨areaIndex (3,8,9),true,(21759/200000)⟩⟩,
   .regular ⟨.polynomial 20,[38, 189, 163, 11, 5, 192, 133],⟨areaIndex (0,4,7),true,(131739/1000000)⟩⟩, .regular ⟨.polynomial 4,[181, 167, 163, 185, 178, 172, 27],⟨areaIndex (1,3,7),true,(135983/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(135983/1000000)⟩, ⟨areaIndex (0,4,7),true,(131739/1000000)⟩, ⟨areaIndex (3,8,9),true,(21759/200000)⟩,
   ⟨areaIndex (1,3,9),true,(51907/500000)⟩, ⟨areaIndex (5,8,9),true,(87181/250000)⟩, ⟨areaIndex (3,5,9),true,(3111/8000)⟩,
   ⟨areaIndex (3,4,9),true,(58871/200000)⟩, ⟨areaIndex (2,4,5),true,(16721/50000)⟩, ⟨areaIndex (1,4,5),true,(41429/125000)⟩,
   ⟨areaIndex (0,3,9),true,(181079/500000)⟩, ⟨areaIndex (0,2,8),true,(35781/100000)⟩, ⟨areaIndex (0,2,3),true,(79441/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[184, 5, 166, 181, 183, 161, 135],⟨areaIndex (1,8,9),true,(11581/100000)⟩⟩, .regular ⟨.polynomial 23,[164, 3, 156],⟨areaIndex (3,4,9),true,(58959/200000)⟩⟩,
   .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [166, 29] ⟨areaIndex (2,4,7),true,(4843/50000)⟩, .regular ⟨.polynomial 9,[10],⟨areaIndex (2,3,4),false,(33279/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[156, 4, 198, 22, 196, 12, 169],⟨areaIndex (4,5,7),true,(145589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[156, 184, 6, 23, 16, 192, 45],⟨areaIndex (2,3,7),true,(175691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[157, 185, 7, 24, 16, 190, 175],⟨areaIndex (2,7,8),true,(130029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[158, 186, 8, 25, 16, 10, 5],⟨areaIndex (3,7,9),true,(176983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[158, 0, 197, 202, 22, 169, 12],⟨areaIndex (5,7,8),true,(12329/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[158, 4, 186, 188, 8, 164, 13],⟨areaIndex (7,8,9),true,(33217/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 173, 179, 60, 195, 10, 189],⟨areaIndex (1,7,8),true,(19801/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[146, 147, 179, 5, 7, 158],⟨areaIndex (3,4,7),false,(279929/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(279929/500000)⟩, ⟨areaIndex (1,7,8),true,(19801/200000)⟩, ⟨areaIndex (7,8,9),true,(33217/250000)⟩,
   ⟨areaIndex (5,7,8),true,(12329/100000)⟩, ⟨areaIndex (3,7,9),true,(176983/1000000)⟩, ⟨areaIndex (2,7,8),true,(130029/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(175691/1000000)⟩, ⟨areaIndex (4,5,7),true,(145589/1000000)⟩, ⟨areaIndex (2,3,4),false,(33279/50000)⟩,
   ⟨areaIndex (2,4,7),true,(4843/50000)⟩, ⟨areaIndex (3,4,9),true,(58959/200000)⟩, ⟨areaIndex (1,8,9),true,(11581/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[28, 3, 5, 180, 213, 212, 24],⟨areaIndex (0,1,7),true,(129107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[160, 171, 174, 176, 207, 14, 204],⟨areaIndex (0,7,8),true,(3099/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[161, 172, 175, 177, 12, 19],⟨areaIndex (3,8,9),true,(21773/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 171, 175, 178, 157, 207, 206],⟨areaIndex (0,5,8),true,(2917/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[136, 6, 170, 7, 213, 26, 211],⟨areaIndex (0,2,7),true,(64611/500000)⟩⟩, .regular ⟨.polynomial 10,[4, 3, 6],⟨areaIndex (0,1,8),true,(4091/12500)⟩⟩,
   .regular ⟨.polynomial 12,[1, 4, 11],⟨areaIndex (0,2,8),true,(358419/1000000)⟩⟩, .regular ⟨.polynomial 13,[213, 208, 11],⟨areaIndex (0,3,9),true,(362983/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[199, 197, 15],⟨areaIndex (1,4,5),true,(331589/1000000)⟩⟩, .regular ⟨.polynomial 15,[18, 189, 16],⟨areaIndex (2,4,5),true,(335449/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[185, 7, 177],⟨areaIndex (3,4,9),true,(58973/200000)⟩⟩, .regular ⟨.polynomial 16,[159, 15, 177],⟨areaIndex (3,5,9),true,(3897/10000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(3897/10000)⟩, ⟨areaIndex (3,4,9),true,(58973/200000)⟩, ⟨areaIndex (2,4,5),true,(335449/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(331589/1000000)⟩, ⟨areaIndex (0,3,9),true,(362983/1000000)⟩, ⟨areaIndex (0,2,8),true,(358419/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(4091/12500)⟩, ⟨areaIndex (0,2,7),true,(64611/500000)⟩, ⟨areaIndex (0,5,8),true,(2917/31250)⟩,
   ⟨areaIndex (3,8,9),true,(21773/200000)⟩, ⟨areaIndex (0,7,8),true,(3099/31250)⟩, ⟨areaIndex (0,1,7),true,(129107/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 17,[15, 178, 14],⟨areaIndex (5,8,9),true,(174579/500000)⟩⟩, .regular ⟨.polynomial 18,[212, 1, 206, 197, 160],⟨areaIndex (1,3,9),true,(1299/12500)⟩⟩,
   .regular ⟨.polynomial 19,[189, 2, 3, 187, 173],⟨areaIndex (3,8,9),true,(6813/62500)⟩⟩, .regular ⟨.polynomial 20,[67, 218, 192, 10, 5, 221, 162],⟨areaIndex (0,4,7),true,(13197/100000)⟩⟩,
   .regular ⟨.polynomial 21,[212, 4, 194, 209, 211, 189, 163],⟨areaIndex (1,8,9),true,(28979/250000)⟩⟩, .regular ⟨.polynomial 23,[192, 2, 184],⟨areaIndex (3,4,9),true,(9219/31250)⟩⟩,
   .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [194, 26] ⟨areaIndex (2,4,7),true,(48739/500000)⟩, .regular ⟨.polynomial 9,[9],⟨areaIndex (2,3,4),false,(664551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[184, 32, 226, 19, 224, 11, 197],⟨areaIndex (4,5,7),true,(145627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[184, 212, 5, 20, 14, 217, 202],⟨areaIndex (2,7,8),true,(65057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[185, 213, 6, 21, 14, 8, 4],⟨areaIndex (3,7,9),true,(177241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[185, 0, 224, 229, 19, 196, 10],⟨areaIndex (5,7,8),true,(61671/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(61671/500000)⟩, ⟨areaIndex (3,7,9),true,(177241/1000000)⟩, ⟨areaIndex (2,7,8),true,(65057/500000)⟩,
   ⟨areaIndex (4,5,7),true,(145627/1000000)⟩, ⟨areaIndex (2,3,4),false,(664551/1000000)⟩, ⟨areaIndex (2,4,7),true,(48739/500000)⟩,
   ⟨areaIndex (3,4,9),true,(9219/31250)⟩, ⟨areaIndex (1,8,9),true,(28979/250000)⟩, ⟨areaIndex (0,4,7),true,(13197/100000)⟩,
   ⟨areaIndex (3,8,9),true,(6813/62500)⟩, ⟨areaIndex (1,3,9),true,(1299/12500)⟩, ⟨areaIndex (5,8,9),true,(174579/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[185, 3, 213, 215, 7, 191, 11],⟨areaIndex (7,8,9),true,(132951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 200, 206, 87, 222, 37, 216],⟨areaIndex (1,7,8),true,(19803/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[54, 2, 4, 206, 239, 238, 20],⟨areaIndex (0,1,7),true,(64571/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[186, 197, 200, 202, 233, 11, 230],⟨areaIndex (0,7,8),true,(19841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[187, 198, 201, 203, 10, 16],⟨areaIndex (3,8,9),true,(10903/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[161, 4, 195, 5, 238, 22, 236],⟨areaIndex (0,2,7),true,(25861/200000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 2, 4],⟨areaIndex (0,1,8),true,(163681/500000)⟩⟩, .regular ⟨.polynomial 12,[1, 3, 9],⟨areaIndex (0,2,8),true,(11207/31250)⟩⟩,
   .regular ⟨.polynomial 13,[238, 233, 9],⟨areaIndex (0,3,9),true,(363241/1000000)⟩⟩, .regular ⟨.polynomial 25,[224, 222, 12],⟨areaIndex (1,4,5),true,(331627/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 214, 13],⟨areaIndex (2,4,5),true,(67221/200000)⟩⟩, .regular ⟨.polynomial 26,[210, 6, 202],⟨areaIndex (3,4,9),true,(29503/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(29503/100000)⟩, ⟨areaIndex (2,4,5),true,(67221/200000)⟩, ⟨areaIndex (1,4,5),true,(331627/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(363241/1000000)⟩, ⟨areaIndex (0,2,8),true,(11207/31250)⟩, ⟨areaIndex (0,1,8),true,(163681/500000)⟩,
   ⟨areaIndex (0,2,7),true,(25861/200000)⟩, ⟨areaIndex (3,8,9),true,(10903/100000)⟩, ⟨areaIndex (0,7,8),true,(19841/200000)⟩,
   ⟨areaIndex (0,1,7),true,(64571/500000)⟩, ⟨areaIndex (1,7,8),true,(19803/200000)⟩, ⟨areaIndex (7,8,9),true,(132951/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[184, 13, 202],⟨areaIndex (3,5,9),true,(194979/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 203, 12],⟨areaIndex (5,8,9),true,(349293/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[237, 1, 231, 222, 185],⟨areaIndex (1,3,9),true,(51977/500000)⟩⟩, .regular ⟨.polynomial 19,[214, 2, 3, 212, 198],⟨areaIndex (3,8,9),true,(4363/40000)⟩⟩,
   .regular ⟨.polynomial 20,[92, 243, 217, 10, 5, 246, 187],⟨areaIndex (0,4,7),true,(66043/500000)⟩⟩, .regular ⟨.polynomial 21,[237, 4, 219, 234, 236, 214, 188],⟨areaIndex (1,8,9),true,(115949/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[217, 2, 209],⟨areaIndex (3,4,9),true,(11803/40000)⟩⟩, .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [219, 23] ⟨areaIndex (2,4,7),true,(48879/500000)⟩,
   .regular ⟨.polynomial 9,[9],⟨areaIndex (2,3,4),false,(132779/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[209, 57, 251, 18, 249, 11, 222],⟨areaIndex (4,5,7),true,(145639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[209, 237, 5, 19, 14, 242, 227],⟨areaIndex (2,7,8),true,(130143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[210, 238, 6, 20, 14, 8, 4],⟨areaIndex (3,7,9),true,(88661/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(88661/500000)⟩, ⟨areaIndex (2,7,8),true,(130143/1000000)⟩, ⟨areaIndex (4,5,7),true,(145639/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(132779/200000)⟩, ⟨areaIndex (2,4,7),true,(48879/500000)⟩, ⟨areaIndex (3,4,9),true,(11803/40000)⟩,
   ⟨areaIndex (1,8,9),true,(115949/1000000)⟩, ⟨areaIndex (0,4,7),true,(66043/500000)⟩, ⟨areaIndex (3,8,9),true,(4363/40000)⟩,
   ⟨areaIndex (1,3,9),true,(51977/500000)⟩, ⟨areaIndex (5,8,9),true,(349293/1000000)⟩, ⟨areaIndex (3,5,9),true,(194979/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[210, 0, 249, 254, 44, 221, 10],⟨areaIndex (5,7,8),true,(61679/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[210, 3, 238, 240, 7, 216, 11],⟨areaIndex (7,8,9),true,(132977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 225, 231, 112, 247, 62, 241],⟨areaIndex (1,7,8),true,(99021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[79, 2, 4, 231, 264, 263, 20],⟨areaIndex (0,1,7),true,(64577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[211, 222, 225, 227, 258, 11, 255],⟨areaIndex (0,7,8),true,(99223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[212, 223, 226, 228, 10, 16],⟨areaIndex (3,8,9),true,(54541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[186, 4, 220, 5, 263, 22, 261],⟨areaIndex (0,2,7),true,(129333/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 2, 4],⟨areaIndex (0,1,8),true,(163699/500000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 3, 9],⟨areaIndex (0,2,8),true,(358699/1000000)⟩⟩, .regular ⟨.polynomial 13,[263, 258, 9],⟨areaIndex (0,3,9),true,(181661/500000)⟩⟩,
   .regular ⟨.polynomial 25,[249, 247, 12],⟨areaIndex (1,4,5),true,(331639/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 239, 13],⟨areaIndex (2,4,5),true,(336397/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(336397/1000000)⟩, ⟨areaIndex (1,4,5),true,(331639/1000000)⟩, ⟨areaIndex (0,3,9),true,(181661/500000)⟩,
   ⟨areaIndex (0,2,8),true,(358699/1000000)⟩, ⟨areaIndex (0,1,8),true,(163699/500000)⟩, ⟨areaIndex (0,2,7),true,(129333/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(54541/500000)⟩, ⟨areaIndex (0,7,8),true,(99223/1000000)⟩, ⟨areaIndex (0,1,7),true,(64577/500000)⟩,
   ⟨areaIndex (1,7,8),true,(99021/1000000)⟩, ⟨areaIndex (7,8,9),true,(132977/1000000)⟩, ⟨areaIndex (5,7,8),true,(61679/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[235, 6, 227],⟨areaIndex (3,4,9),true,(147541/500000)⟩⟩, .regular ⟨.polynomial 16,[209, 13, 227],⟨areaIndex (3,5,9),true,(390039/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 228, 12],⟨areaIndex (5,8,9),true,(69867/200000)⟩⟩, .regular ⟨.polynomial 18,[262, 1, 256, 247, 210],⟨areaIndex (1,3,9),true,(25991/250000)⟩⟩,
   .regular ⟨.polynomial 19,[239, 2, 3, 237, 223],⟨areaIndex (3,8,9),true,(13637/125000)⟩⟩, .regular ⟨.polynomial 20,[117, 268, 242, 10, 5, 271, 212],⟨areaIndex (0,4,7),true,(26427/200000)⟩⟩,
   .regular ⟨.polynomial 21,[262, 4, 244, 259, 261, 239, 213],⟨areaIndex (1,8,9),true,(2899/25000)⟩⟩, .regular ⟨.polynomial 23,[242, 2, 234],⟨areaIndex (3,4,9),true,(36887/125000)⟩⟩,
   .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [244, 23] ⟨areaIndex (2,4,7),true,(97937/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[233, 81, 275, 17, 273, 10, 246],⟨areaIndex (4,5,7),true,(145643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[233, 261, 4, 18, 13, 266, 251],⟨areaIndex (2,7,8),true,(65077/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[234, 262, 5, 19, 13, 7, 3],⟨areaIndex (3,7,9),true,(44337/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(44337/250000)⟩, ⟨areaIndex (2,7,8),true,(65077/500000)⟩, ⟨areaIndex (4,5,7),true,(145643/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(97937/1000000)⟩, ⟨areaIndex (3,4,9),true,(36887/125000)⟩, ⟨areaIndex (1,8,9),true,(2899/25000)⟩,
   ⟨areaIndex (0,4,7),true,(26427/200000)⟩, ⟨areaIndex (3,8,9),true,(13637/125000)⟩, ⟨areaIndex (1,3,9),true,(25991/250000)⟩,
   ⟨areaIndex (5,8,9),true,(69867/200000)⟩, ⟨areaIndex (3,5,9),true,(390039/1000000)⟩, ⟨areaIndex (3,4,9),true,(147541/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[234, 0, 273, 278, 68, 245, 9],⟨areaIndex (5,7,8),true,(123363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[234, 3, 262, 264, 6, 240, 10],⟨areaIndex (7,8,9),true,(66493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[102, 1, 3, 254, 287, 286, 18],⟨areaIndex (0,1,7),true,(3229/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[234, 245, 248, 250, 7, 13],⟨areaIndex (3,8,9),true,(54549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[208, 2, 242, 3, 285, 19, 283],⟨areaIndex (0,2,7),true,(2021/15625)⟩⟩, .regular ⟨.polynomial 13,[283, 278, 5],⟨areaIndex (0,3,9),true,(90837/250000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 258, 8],⟨areaIndex (2,4,5),true,(16829/50000)⟩⟩, .regular ⟨.polynomial 26,[254, 3, 246],⟨areaIndex (3,4,9),true,(147549/500000)⟩⟩,
   .regular ⟨.polynomial 16,[228, 8, 246],⟨areaIndex (3,5,9),true,(78013/200000)⟩⟩, .regular ⟨.polynomial 18,[280, 0, 274, 265, 228],⟨areaIndex (1,3,9),true,(103967/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[257, 1, 2, 255, 241],⟨areaIndex (3,8,9),true,(109103/1000000)⟩⟩, .regular ⟨.polynomial 20,[135, 286, 260, 6, 4, 289, 230],⟨areaIndex (0,4,7),true,(132163/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(132163/1000000)⟩, ⟨areaIndex (3,8,9),true,(109103/1000000)⟩, ⟨areaIndex (1,3,9),true,(103967/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(78013/200000)⟩, ⟨areaIndex (3,4,9),true,(147549/500000)⟩, ⟨areaIndex (2,4,5),true,(16829/50000)⟩,
   ⟨areaIndex (0,3,9),true,(90837/250000)⟩, ⟨areaIndex (0,2,7),true,(2021/15625)⟩, ⟨areaIndex (3,8,9),true,(54549/500000)⟩,
   ⟨areaIndex (0,1,7),true,(3229/25000)⟩, ⟨areaIndex (7,8,9),true,(66493/500000)⟩, ⟨areaIndex (5,7,8),true,(123363/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 23,[259, 1, 251],⟨areaIndex (3,4,9),true,(295103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[248, 276, 1, 10, 7, 3, 0],⟨areaIndex (3,7,9),true,(177357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[245, 256, 259, 261, 1, 5],⟨areaIndex (3,8,9),true,(6819/62500)⟩⟩, .regular ⟨.polynomial 13,[293, 288, 1],⟨areaIndex (0,3,9),true,(363357/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[263, 1, 255],⟨areaIndex (3,4,9),true,(4611/15625)⟩⟩, .regular ⟨.polynomial 16,[237, 3, 255],⟨areaIndex (3,5,9),true,(195037/500000)⟩⟩,
   .regular ⟨.polynomial 19,[265, 0, 1, 263, 249],⟨areaIndex (3,8,9),true,(21821/200000)⟩⟩, .regular ⟨.polynomial 23,[266, 0, 258],⟨areaIndex (3,4,9),true,(59021/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(59021/200000)⟩, ⟨areaIndex (3,8,9),true,(21821/200000)⟩, ⟨areaIndex (3,5,9),true,(195037/500000)⟩,
   ⟨areaIndex (3,4,9),true,(4611/15625)⟩, ⟨areaIndex (0,3,9),true,(363357/1000000)⟩, ⟨areaIndex (3,8,9),true,(6819/62500)⟩,
   ⟨areaIndex (3,7,9),true,(177357/1000000)⟩, ⟨areaIndex (3,4,9),true,(295103/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(363357/1000000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(59021/200000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpmmStage0
