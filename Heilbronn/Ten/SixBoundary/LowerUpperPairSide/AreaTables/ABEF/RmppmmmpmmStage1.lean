module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(415619/500000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(131871/200000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(551069/1000000)), ((31713/100000),(779989/1000000)), ((137607/500000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(543643/1000000))]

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
  [⟨areaIndex (4,5,9),false,(77927133421/100000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(78914042577/100000000000)⟩, ⟨areaIndex (1,4,5),false,(131871/200000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,3),false,(449014018337/500000000000)⟩, ⟨areaIndex (0,1,4),false,(161906594631/250000000000)⟩,
   ⟨areaIndex (0,1,3),false,(437963373017/500000000000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(173554157/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (77927133421/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (78914042577/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (131871/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (449014018337/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (161906594631/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (437963373017/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (173554157/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .six 0 2 1 3 4 9

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 0 7 3 4 5 9

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 4 0 3 5 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 4 0 3 7 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 5 1 3 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,1,3,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,3,7,9)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,3,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (3,5,7,9)

def clause10 : Clause := [(relation10.index facts false).getD []]

def terms11 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (0,1,8) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (0,2,3) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (0,2,8) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,3,9) 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (1,4,5) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,3,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,4,5) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (3,5,9) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (5,8,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨3,4,5,8,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 7 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 3 5 1 2 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (3,4,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (3,4,9) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[30, 18, 29, 20, 3],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 1,[57, 23, 49, 38, 6],⟨areaIndex (0,3,5),true,(49011/500000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 53, 21, 59, 38, 56, 9],⟨areaIndex (1,4,9),true,(93733/1000000)⟩⟩, .regular ⟨.polynomial 3,[25, 48, 17, 53, 22, 50, 4],⟨areaIndex (0,4,7),true,(19123/200000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 38, 51, 42, 54, 39, 12],⟨areaIndex (3,5,7),true,(51993/500000)⟩⟩, .regular ⟨.polynomial 5,[55, 2, 50, 43, 54, 39, 13],⟨areaIndex (3,7,9),true,(10337/100000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 30, 27, 48, 40, 35, 10],⟨areaIndex (1,3,7),true,(15351/125000)⟩⟩, .regular ⟨.polynomial 7,[62, 57, 0],⟨areaIndex (0,1,3),true,(38601/125000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 53, 2],⟨areaIndex (0,3,9),true,(28937/100000)⟩⟩, .regular ⟨.polynomial 9,[8, 34, 29],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 4, 21],⟨areaIndex (3,5,9),true,(75089/250000)⟩⟩, .support 11 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [32, 14] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (3,5,9),true,(75089/250000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (0,3,9),true,(28937/100000)⟩, ⟨areaIndex (0,1,3),true,(38601/125000)⟩, ⟨areaIndex (1,3,7),true,(15351/125000)⟩,
   ⟨areaIndex (3,7,9),true,(10337/100000)⟩, ⟨areaIndex (3,5,7),true,(51993/500000)⟩, ⟨areaIndex (0,4,7),true,(19123/200000)⟩,
   ⟨areaIndex (1,4,9),true,(93733/1000000)⟩, ⟨areaIndex (0,3,5),true,(49011/500000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩,
   .regular ⟨.polynomial 13,[41],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[23, 49, 11, 70, 67, 55, 40],⟨areaIndex (2,7,8),true,(119709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[24, 50, 12, 71, 7, 52, 35],⟨areaIndex (3,7,9),true,(36977/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[25, 51, 13, 72, 61, 48, 29],⟨areaIndex (7,8,9),true,(119709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[24, 1, 63, 68, 66, 40, 32],⟨areaIndex (4,5,7),true,(136951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[25, 2, 64, 69, 65, 37, 29],⟨areaIndex (5,7,8),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[25, 1, 53, 54, 63, 10, 49],⟨areaIndex (2,3,7),true,(167279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[26, 2, 54, 55, 57, 40, 10],⟨areaIndex (3,7,9),true,(148481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 10, 46, 1, 79, 14, 78],⟨areaIndex (0,1,7),true,(30209/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[10, 11, 47, 2, 8, 26],⟨areaIndex (3,4,7),false,(596223/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(596223/1000000)⟩, ⟨areaIndex (0,1,7),true,(30209/250000)⟩, ⟨areaIndex (3,7,9),true,(148481/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(167279/1000000)⟩, ⟨areaIndex (5,7,8),true,(4599/40000)⟩, ⟨areaIndex (4,5,7),true,(136951/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(119709/1000000)⟩, ⟨areaIndex (3,7,9),true,(36977/250000)⟩, ⟨areaIndex (2,7,8),true,(119709/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[27, 39, 42, 44, 74, 20, 71],⟨areaIndex (0,7,8),true,(11677/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[28, 40, 43, 45, 15, 54],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[29, 41, 44, 46, 13, 12],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, true⟩,[30, 42, 45, 47, 28, 27],⟨areaIndex (5,8,9),false,(169731/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 41, 45, 48, 26, 76, 75],⟨areaIndex (0,5,8),true,(93783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[31, 41, 45, 49, 22, 63, 61],⟨areaIndex (1,7,8),true,(48497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[2, 12, 41, 10, 83, 82, 81],⟨areaIndex (0,2,7),true,(59239/500000)⟩⟩, .regular ⟨.polynomial 14,[8, 6, 1],⟨areaIndex (0,1,8),true,(155623/500000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 82, 11],⟨areaIndex (0,2,3),true,(378757/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 8, 17],⟨areaIndex (0,2,8),true,(331603/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[84, 79, 12],⟨areaIndex (0,3,9),true,(334481/1000000)⟩⟩, .regular ⟨.polynomial 18,[69, 68, 16],⟨areaIndex (1,4,5),true,(322951/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(322951/1000000)⟩, ⟨areaIndex (0,3,9),true,(334481/1000000)⟩, ⟨areaIndex (0,2,8),true,(331603/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(378757/1000000)⟩, ⟨areaIndex (0,1,8),true,(155623/500000)⟩, ⟨areaIndex (0,2,7),true,(59239/500000)⟩,
   ⟨areaIndex (1,7,8),true,(48497/500000)⟩, ⟨areaIndex (0,5,8),true,(93783/1000000)⟩, ⟨areaIndex (5,8,9),false,(169731/250000)⟩,
   ⟨areaIndex (2,5,8),false,(301689/500000)⟩, ⟨areaIndex (2,3,8),true,(28369/250000)⟩, ⟨areaIndex (0,7,8),true,(11677/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[10, 61, 56],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 20,[63, 61, 18],⟨areaIndex (2,4,5),true,(322951/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[26, 16, 49],⟨areaIndex (3,5,9),true,(180599/500000)⟩⟩, .regular ⟨.polynomial 22,[19, 50, 21],⟨areaIndex (5,8,9),true,(81921/250000)⟩⟩,
   .regular ⟨.polynomial 23,[83, 1, 77, 68, 27],⟨areaIndex (1,3,9),true,(25061/250000)⟩⟩, .regular ⟨.polynomial 0,[4, 59, 70, 61, 44],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩,
   .regular ⟨.polynomial 24,[62, 3, 61, 60, 45],⟨areaIndex (3,8,9),true,(101943/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 90, 65, 12, 5, 93, 30],⟨areaIndex (0,4,7),true,(126131/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[82, 68, 65, 86, 78, 73, 30],⟨areaIndex (1,3,7),true,(13779/100000)⟩⟩, .regular ⟨.polynomial 26,[85, 6, 68, 82, 84, 63, 32],⟨areaIndex (1,8,9),true,(1403/12500)⟩⟩,
   .regular ⟨.polynomial 9,[4, 71, 66],⟨areaIndex (2,3,4),true,(74981/250000)⟩⟩, .regular ⟨.polynomial 27,[67, 4, 59],⟨areaIndex (3,4,9),true,(287943/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(287943/1000000)⟩, ⟨areaIndex (2,3,4),true,(74981/250000)⟩, ⟨areaIndex (1,8,9),true,(1403/12500)⟩,
   ⟨areaIndex (1,3,7),true,(13779/100000)⟩, ⟨areaIndex (0,4,7),true,(126131/1000000)⟩, ⟨areaIndex (3,8,9),true,(101943/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(28481/250000)⟩, ⟨areaIndex (1,3,9),true,(25061/250000)⟩, ⟨areaIndex (5,8,9),true,(81921/250000)⟩,
   ⟨areaIndex (3,5,9),true,(180599/500000)⟩, ⟨areaIndex (2,4,5),true,(322951/1000000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[1],⟨areaIndex (2,4,5),false,(175019/250000)⟩⟩, .regular ⟨.polynomial 13,[11],⟨areaIndex (2,3,4),false,(677049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[59, 5, 100, 27, 98, 14, 72],⟨areaIndex (4,5,7),true,(143073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[59, 85, 7, 28, 18, 94, 4],⟨areaIndex (2,3,7),true,(172643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[60, 86, 8, 29, 18, 92, 77],⟨areaIndex (2,7,8),true,(127263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[61, 87, 9, 30, 18, 12, 5],⟨areaIndex (3,7,9),true,(84451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[60, 0, 99, 104, 25, 72, 14],⟨areaIndex (5,7,8),true,(24179/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[60, 4, 88, 89, 9, 67, 15],⟨areaIndex (7,8,9),true,(32569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 76, 81, 14, 97, 11, 90],⟨areaIndex (1,7,8),true,(6197/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[44, 45, 81, 5, 7, 60],⟨areaIndex (3,4,7),false,(283723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[31, 3, 5, 82, 115, 114, 26],⟨areaIndex (0,1,7),true,(63319/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[62, 74, 77, 79, 109, 15, 106],⟨areaIndex (0,7,8),true,(3931/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(3931/40000)⟩, ⟨areaIndex (0,1,7),true,(63319/500000)⟩, ⟨areaIndex (3,4,7),false,(283723/500000)⟩,
   ⟨areaIndex (1,7,8),true,(6197/62500)⟩, ⟨areaIndex (7,8,9),true,(32569/250000)⟩, ⟨areaIndex (5,7,8),true,(24179/200000)⟩,
   ⟨areaIndex (3,7,9),true,(84451/500000)⟩, ⟨areaIndex (2,7,8),true,(127263/1000000)⟩, ⟨areaIndex (2,3,7),true,(172643/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(143073/1000000)⟩, ⟨areaIndex (2,3,4),false,(677049/1000000)⟩, ⟨areaIndex (2,4,5),false,(175019/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[63, 75, 78, 80, 13, 89],⟨areaIndex (2,3,8),true,(28499/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[64, 76, 79, 81, 48, 12],⟨areaIndex (2,5,8),false,(602859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[65, 77, 80, 82, 14, 23],⟨areaIndex (3,8,9),true,(103367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 76, 80, 83, 61, 111, 110],⟨areaIndex (0,5,8),true,(93823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[36, 8, 75, 9, 117, 30, 115],⟨areaIndex (0,2,7),true,(31421/250000)⟩⟩, .regular ⟨.polynomial 14,[6, 5, 8],⟨areaIndex (0,1,8),true,(64813/200000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 116, 14],⟨areaIndex (0,2,3),true,(391327/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 7, 14],⟨areaIndex (0,2,8),true,(175611/500000)⟩⟩,
   .regular ⟨.polynomial 17,[118, 113, 14],⟨areaIndex (0,3,9),true,(177451/500000)⟩⟩, .regular ⟨.polynomial 18,[103, 102, 18],⟨areaIndex (1,4,5),true,(329073/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 95, 90],⟨areaIndex (2,3,4),true,(74999/250000)⟩⟩, .regular ⟨.polynomial 20,[97, 95, 20],⟨areaIndex (2,4,5),true,(329073/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(329073/1000000)⟩, ⟨areaIndex (2,3,4),true,(74999/250000)⟩, ⟨areaIndex (1,4,5),true,(329073/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(177451/500000)⟩, ⟨areaIndex (0,2,8),true,(175611/500000)⟩, ⟨areaIndex (0,2,3),true,(391327/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(64813/200000)⟩, ⟨areaIndex (0,2,7),true,(31421/250000)⟩, ⟨areaIndex (0,5,8),true,(93823/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(103367/1000000)⟩, ⟨areaIndex (2,5,8),false,(602859/1000000)⟩, ⟨areaIndex (2,3,8),true,(28499/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 28,[92, 9, 84],⟨areaIndex (3,4,9),true,(289367/1000000)⟩⟩, .regular ⟨.polynomial 21,[61, 19, 84],⟨areaIndex (3,5,9),true,(381619/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 85, 18],⟨areaIndex (5,8,9),true,(344171/1000000)⟩⟩, .regular ⟨.polynomial 23,[118, 1, 112, 103, 62],⟨areaIndex (1,3,9),true,(51439/500000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 94, 105, 96, 79],⟨areaIndex (2,3,8),true,(114007/1000000)⟩⟩, .regular ⟨.polynomial 24,[97, 3, 4, 95, 80],⟨areaIndex (3,8,9),true,(21369/200000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 125, 100, 13, 6, 128, 65],⟨areaIndex (0,4,7),true,(129777/1000000)⟩⟩, .regular ⟨.polynomial 6,[117, 103, 100, 121, 113, 108, 30],⟨areaIndex (1,3,7),true,(138431/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[120, 6, 103, 117, 119, 98, 67],⟨areaIndex (1,8,9),true,(57437/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 106, 101],⟨areaIndex (2,3,4),true,(300007/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[102, 4, 94],⟨areaIndex (3,4,9),true,(58569/200000)⟩⟩, .support 29 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [104, 33] ⟨areaIndex (2,4,7),true,(1887/20000)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(1887/20000)⟩, ⟨areaIndex (3,4,9),true,(58569/200000)⟩, ⟨areaIndex (2,3,4),true,(300007/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(57437/500000)⟩, ⟨areaIndex (1,3,7),true,(138431/1000000)⟩, ⟨areaIndex (0,4,7),true,(129777/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(21369/200000)⟩, ⟨areaIndex (2,3,8),true,(114007/1000000)⟩, ⟨areaIndex (1,3,9),true,(51439/500000)⟩,
   ⟨areaIndex (5,8,9),true,(344171/1000000)⟩, ⟨areaIndex (3,5,9),true,(381619/1000000)⟩, ⟨areaIndex (3,4,9),true,(289367/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[2],⟨areaIndex (2,4,5),false,(699993/1000000)⟩⟩, .regular ⟨.polynomial 13,[13],⟨areaIndex (2,3,4),false,(670927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[95, 6, 136, 27, 134, 16, 108],⟨areaIndex (4,5,7),true,(28991/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[95, 121, 8, 28, 20, 130, 5],⟨areaIndex (2,3,7),true,(88159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[96, 122, 9, 29, 20, 128, 113],⟨areaIndex (2,7,8),true,(130081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[97, 123, 10, 30, 20, 13, 6],⟨areaIndex (3,7,9),true,(35243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[96, 0, 135, 140, 26, 108, 15],⟨areaIndex (5,7,8),true,(6143/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[96, 4, 124, 125, 10, 103, 16],⟨areaIndex (7,8,9),true,(26647/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 112, 117, 15, 133, 12, 126],⟨areaIndex (1,7,8),true,(99297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[80, 81, 117, 5, 7, 96],⟨areaIndex (3,4,7),false,(563137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[32, 3, 5, 118, 151, 150, 28],⟨areaIndex (0,1,7),true,(25729/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[98, 110, 113, 115, 145, 16, 142],⟨areaIndex (0,7,8),true,(12357/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(12357/125000)⟩, ⟨areaIndex (0,1,7),true,(25729/200000)⟩, ⟨areaIndex (3,4,7),false,(563137/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(99297/1000000)⟩, ⟨areaIndex (7,8,9),true,(26647/200000)⟩, ⟨areaIndex (5,7,8),true,(6143/50000)⟩,
   ⟨areaIndex (3,7,9),true,(35243/200000)⟩, ⟨areaIndex (2,7,8),true,(130081/1000000)⟩, ⟨areaIndex (2,3,7),true,(88159/500000)⟩,
   ⟨areaIndex (4,5,7),true,(28991/200000)⟩, ⟨areaIndex (2,3,4),false,(670927/1000000)⟩, ⟨areaIndex (2,4,5),false,(699993/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[99, 111, 114, 116, 14, 125],⟨areaIndex (2,3,8),true,(114009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[100, 112, 115, 117, 84, 12],⟨areaIndex (2,5,8),false,(301423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[101, 113, 116, 118, 15, 24],⟨areaIndex (3,8,9),true,(107399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 112, 116, 119, 97, 147, 146],⟨areaIndex (0,5,8),true,(93829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[72, 8, 111, 9, 153, 32, 151],⟨areaIndex (0,2,7),true,(128371/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 5, 8],⟨areaIndex (0,1,8),true,(163399/500000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 152, 14],⟨areaIndex (0,2,3),true,(397689/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 7, 14],⟨areaIndex (0,2,8),true,(89327/250000)⟩⟩,
   .regular ⟨.polynomial 17,[154, 149, 14],⟨areaIndex (0,3,9),true,(72443/200000)⟩⟩, .regular ⟨.polynomial 18,[139, 138, 18],⟨areaIndex (1,4,5),true,(66191/200000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 131, 126],⟨areaIndex (2,3,4),true,(300009/1000000)⟩⟩, .regular ⟨.polynomial 20,[23, 131, 20],⟨areaIndex (2,4,5),true,(66461/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(66461/200000)⟩, ⟨areaIndex (2,3,4),true,(300009/1000000)⟩, ⟨areaIndex (1,4,5),true,(66191/200000)⟩,
   ⟨areaIndex (0,3,9),true,(72443/200000)⟩, ⟨areaIndex (0,2,8),true,(89327/250000)⟩, ⟨areaIndex (0,2,3),true,(397689/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(163399/500000)⟩, ⟨areaIndex (0,2,7),true,(128371/1000000)⟩, ⟨areaIndex (0,5,8),true,(93829/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(107399/1000000)⟩, ⟨areaIndex (2,5,8),false,(301423/500000)⟩, ⟨areaIndex (2,3,8),true,(114009/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[128, 9, 120],⟨areaIndex (3,4,9),true,(293399/1000000)⟩⟩, .regular ⟨.polynomial 21,[97, 19, 120],⟨areaIndex (3,5,9),true,(97233/250000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 121, 18],⟨areaIndex (5,8,9),true,(69819/200000)⟩⟩, .regular ⟨.polynomial 23,[154, 1, 148, 139, 98],⟨areaIndex (1,3,9),true,(103821/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[132, 2, 3, 130, 115],⟨areaIndex (3,8,9),true,(27163/250000)⟩⟩, .regular ⟨.polynomial 25,[6, 160, 135, 12, 5, 163, 100],⟨areaIndex (0,4,7),true,(26247/200000)⟩⟩,
   .regular ⟨.polynomial 6,[152, 138, 135, 156, 148, 143, 29],⟨areaIndex (1,3,7),true,(8653/62500)⟩⟩, .regular ⟨.polynomial 26,[155, 5, 138, 152, 154, 133, 102],⟨areaIndex (1,8,9),true,(115817/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[136, 3, 128],⟨areaIndex (3,4,9),true,(73663/250000)⟩⟩, .support 29 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [138, 31] ⟨areaIndex (2,4,7),true,(96019/1000000)⟩,
   .regular ⟨.polynomial 13,[11],⟨areaIndex (2,4,5),false,(699991/1000000)⟩⟩, .regular ⟨.polynomial 13,[11],⟨areaIndex (2,3,4),false,(133539/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(133539/200000)⟩, ⟨areaIndex (2,4,5),false,(699991/1000000)⟩, ⟨areaIndex (2,4,7),true,(96019/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(73663/250000)⟩, ⟨areaIndex (1,8,9),true,(115817/1000000)⟩, ⟨areaIndex (1,3,7),true,(8653/62500)⟩,
   ⟨areaIndex (0,4,7),true,(26247/200000)⟩, ⟨areaIndex (3,8,9),true,(27163/250000)⟩, ⟨areaIndex (1,3,9),true,(103821/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(69819/200000)⟩, ⟨areaIndex (3,5,9),true,(97233/250000)⟩, ⟨areaIndex (3,4,9),true,(293399/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[129, 5, 170, 25, 168, 14, 142],⟨areaIndex (4,5,7),true,(145581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[129, 155, 7, 26, 18, 164, 14],⟨areaIndex (2,3,7),true,(88937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[130, 156, 8, 27, 18, 162, 147],⟨areaIndex (2,7,8),true,(65477/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[131, 157, 9, 28, 18, 11, 6],⟨areaIndex (3,7,9),true,(178833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[130, 0, 169, 174, 24, 142, 13],⟨areaIndex (5,7,8),true,(24689/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[130, 4, 158, 159, 9, 137, 14],⟨areaIndex (7,8,9),true,(134159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 146, 151, 29, 167, 11, 160],⟨areaIndex (1,7,8),true,(9933/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[114, 115, 151, 5, 7, 130],⟨areaIndex (3,4,7),false,(140233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[30, 3, 5, 152, 185, 184, 26],⟨areaIndex (0,1,7),true,(129067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[132, 144, 147, 149, 179, 15, 176],⟨areaIndex (0,7,8),true,(6193/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[133, 145, 148, 150, 117, 11],⟨areaIndex (2,5,8),false,(120569/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[134, 146, 149, 151, 14, 21],⟨areaIndex (3,8,9),true,(108851/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(108851/1000000)⟩, ⟨areaIndex (2,5,8),false,(120569/200000)⟩, ⟨areaIndex (0,7,8),true,(6193/62500)⟩,
   ⟨areaIndex (0,1,7),true,(129067/1000000)⟩, ⟨areaIndex (3,4,7),false,(140233/250000)⟩, ⟨areaIndex (1,7,8),true,(9933/100000)⟩,
   ⟨areaIndex (7,8,9),true,(134159/1000000)⟩, ⟨areaIndex (5,7,8),true,(24689/200000)⟩, ⟨areaIndex (3,7,9),true,(178833/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(65477/500000)⟩, ⟨areaIndex (2,3,7),true,(88937/500000)⟩, ⟨areaIndex (4,5,7),true,(145581/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 145, 149, 152, 130, 180, 179],⟨areaIndex (0,5,8),true,(11729/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[105, 7, 144, 8, 186, 29, 184],⟨areaIndex (0,2,7),true,(25841/200000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 4, 7],⟨areaIndex (0,1,8),true,(65497/200000)⟩⟩, .regular ⟨.polynomial 15,[1, 185, 13],⟨areaIndex (0,2,3),true,(400079/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 6, 13],⟨areaIndex (0,2,8),true,(359247/1000000)⟩⟩, .regular ⟨.polynomial 17,[187, 182, 13],⟨areaIndex (0,3,9),true,(364833/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[172, 171, 17],⟨areaIndex (1,4,5),true,(331581/1000000)⟩⟩, .regular ⟨.polynomial 20,[21, 163, 18],⟨areaIndex (2,4,5),true,(1673/5000)⟩⟩,
   .regular ⟨.polynomial 28,[160, 8, 152],⟨areaIndex (3,4,9),true,(294851/1000000)⟩⟩, .regular ⟨.polynomial 21,[129, 17, 152],⟨areaIndex (3,5,9),true,(7831/20000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 153, 16],⟨areaIndex (5,8,9),true,(87651/250000)⟩⟩, .regular ⟨.polynomial 23,[186, 1, 180, 171, 130],⟨areaIndex (1,3,9),true,(104159/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(104159/1000000)⟩, ⟨areaIndex (5,8,9),true,(87651/250000)⟩, ⟨areaIndex (3,5,9),true,(7831/20000)⟩,
   ⟨areaIndex (3,4,9),true,(294851/1000000)⟩, ⟨areaIndex (2,4,5),true,(1673/5000)⟩, ⟨areaIndex (1,4,5),true,(331581/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(364833/1000000)⟩, ⟨areaIndex (0,2,8),true,(359247/1000000)⟩, ⟨areaIndex (0,2,3),true,(400079/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(65497/200000)⟩, ⟨areaIndex (0,2,7),true,(25841/200000)⟩, ⟨areaIndex (0,5,8),true,(11729/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[164, 2, 3, 162, 147],⟨areaIndex (3,8,9),true,(1093/10000)⟩⟩, .regular ⟨.polynomial 25,[38, 192, 167, 11, 5, 195, 132],⟨areaIndex (0,4,7),true,(65927/500000)⟩⟩,
   .regular ⟨.polynomial 26,[186, 4, 169, 183, 185, 164, 133],⟨areaIndex (1,8,9),true,(23231/200000)⟩⟩, .regular ⟨.polynomial 27,[167, 2, 159],⟨areaIndex (3,4,9),true,(2953/10000)⟩⟩,
   .support 29 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [169, 28] ⟨areaIndex (2,4,7),true,(96901/1000000)⟩, .regular ⟨.polynomial 13,[9],⟨areaIndex (2,3,4),false,(3327/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[159, 35, 200, 21, 198, 11, 172],⟨areaIndex (4,5,7),true,(145737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[159, 185, 5, 22, 15, 194, 44],⟨areaIndex (2,3,7),true,(11147/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[160, 186, 6, 23, 15, 192, 177],⟨areaIndex (2,7,8),true,(131233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[161, 187, 7, 24, 15, 9, 5],⟨areaIndex (3,7,9),true,(35937/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[160, 0, 199, 204, 21, 172, 11],⟨areaIndex (5,7,8),true,(989/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[160, 4, 188, 189, 8, 167, 12],⟨areaIndex (7,8,9),true,(33613/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(33613/250000)⟩, ⟨areaIndex (5,7,8),true,(989/8000)⟩, ⟨areaIndex (3,7,9),true,(35937/200000)⟩,
   ⟨areaIndex (2,7,8),true,(131233/1000000)⟩, ⟨areaIndex (2,3,7),true,(11147/62500)⟩, ⟨areaIndex (4,5,7),true,(145737/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(3327/5000)⟩, ⟨areaIndex (2,4,7),true,(96901/1000000)⟩, ⟨areaIndex (3,4,9),true,(2953/10000)⟩,
   ⟨areaIndex (1,8,9),true,(23231/200000)⟩, ⟨areaIndex (0,4,7),true,(65927/500000)⟩, ⟨areaIndex (3,8,9),true,(1093/10000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 176, 181, 59, 197, 41, 190],⟨areaIndex (1,7,8),true,(12419/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[144, 145, 181, 5, 7, 160],⟨areaIndex (3,4,7),false,(111889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[27, 3, 5, 182, 215, 214, 23],⟨areaIndex (0,1,7),true,(129173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[162, 174, 177, 179, 209, 13, 206],⟨areaIndex (0,7,8),true,(49593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[163, 175, 178, 180, 12, 18],⟨areaIndex (3,8,9),true,(109371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 174, 178, 181, 159, 209, 208],⟨areaIndex (0,5,8),true,(46917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[134, 6, 173, 7, 215, 25, 213],⟨areaIndex (0,2,7),true,(12947/100000)⟩⟩, .regular ⟨.polynomial 14,[4, 3, 6],⟨areaIndex (0,1,8),true,(327711/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 214, 12],⟨areaIndex (0,2,3),true,(200411/500000)⟩⟩, .regular ⟨.polynomial 16,[2, 5, 12],⟨areaIndex (0,2,8),true,(359889/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[216, 211, 12],⟨areaIndex (0,3,9),true,(73137/200000)⟩⟩, .regular ⟨.polynomial 18,[201, 200, 16],⟨areaIndex (1,4,5),true,(331737/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(331737/1000000)⟩, ⟨areaIndex (0,3,9),true,(73137/200000)⟩, ⟨areaIndex (0,2,8),true,(359889/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(200411/500000)⟩, ⟨areaIndex (0,1,8),true,(327711/1000000)⟩, ⟨areaIndex (0,2,7),true,(12947/100000)⟩,
   ⟨areaIndex (0,5,8),true,(46917/500000)⟩, ⟨areaIndex (3,8,9),true,(109371/1000000)⟩, ⟨areaIndex (0,7,8),true,(49593/500000)⟩,
   ⟨areaIndex (0,1,7),true,(129173/1000000)⟩, ⟨areaIndex (3,4,7),false,(111889/200000)⟩, ⟨areaIndex (1,7,8),true,(12419/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[19, 192, 17],⟨areaIndex (2,4,5),true,(167819/500000)⟩⟩, .regular ⟨.polynomial 28,[189, 8, 181],⟨areaIndex (3,4,9),true,(295371/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[158, 16, 181],⟨areaIndex (3,5,9),true,(196201/500000)⟩⟩, .regular ⟨.polynomial 22,[16, 182, 15],⟨areaIndex (5,8,9),true,(351077/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[215, 1, 209, 200, 159],⟨areaIndex (1,3,9),true,(104269/1000000)⟩⟩, .regular ⟨.polynomial 24,[193, 2, 3, 191, 176],⟨areaIndex (3,8,9),true,(54759/500000)⟩⟩,
   .regular ⟨.polynomial 25,[67, 221, 196, 11, 5, 224, 161],⟨areaIndex (0,4,7),true,(13209/100000)⟩⟩, .regular ⟨.polynomial 26,[215, 4, 198, 212, 214, 193, 162],⟨areaIndex (1,8,9),true,(23253/200000)⟩⟩,
   .regular ⟨.polynomial 27,[196, 2, 188],⟨areaIndex (3,4,9),true,(147759/500000)⟩⟩, .support 29 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [198, 27] ⟨areaIndex (2,4,7),true,(97527/1000000)⟩,
   .regular ⟨.polynomial 13,[9],⟨areaIndex (2,3,4),false,(332181/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[188, 64, 229, 20, 227, 11, 201],⟨areaIndex (4,5,7),true,(9111/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(9111/62500)⟩, ⟨areaIndex (2,3,4),false,(332181/500000)⟩, ⟨areaIndex (2,4,7),true,(97527/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(147759/500000)⟩, ⟨areaIndex (1,8,9),true,(23253/200000)⟩, ⟨areaIndex (0,4,7),true,(13209/100000)⟩,
   ⟨areaIndex (3,8,9),true,(54759/500000)⟩, ⟨areaIndex (1,3,9),true,(104269/1000000)⟩, ⟨areaIndex (5,8,9),true,(351077/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(196201/500000)⟩, ⟨areaIndex (3,4,9),true,(295371/1000000)⟩, ⟨areaIndex (2,4,5),true,(167819/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[188, 214, 5, 21, 15, 223, 73],⟨areaIndex (2,3,7),true,(44623/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[189, 215, 6, 22, 15, 221, 206],⟨areaIndex (2,7,8),true,(5253/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[190, 216, 7, 23, 15, 9, 5],⟨areaIndex (3,7,9),true,(89977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[189, 0, 228, 233, 21, 201, 11],⟨areaIndex (5,7,8),true,(61841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[189, 4, 217, 218, 8, 196, 12],⟨areaIndex (7,8,9),true,(8409/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 205, 210, 88, 226, 70, 219],⟨areaIndex (1,7,8),true,(99361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[173, 174, 210, 5, 7, 189],⟨areaIndex (3,4,7),false,(279391/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[56, 3, 5, 211, 244, 243, 23],⟨areaIndex (0,1,7),true,(16151/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[191, 203, 206, 208, 238, 13, 235],⟨areaIndex (0,7,8),true,(12403/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[192, 204, 207, 209, 12, 18],⟨areaIndex (3,8,9),true,(54771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 203, 207, 210, 188, 238, 237],⟨areaIndex (0,5,8),true,(18767/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[163, 6, 202, 7, 244, 25, 242],⟨areaIndex (0,2,7),true,(64779/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(64779/500000)⟩, ⟨areaIndex (0,5,8),true,(18767/200000)⟩, ⟨areaIndex (3,8,9),true,(54771/500000)⟩,
   ⟨areaIndex (0,7,8),true,(12403/125000)⟩, ⟨areaIndex (0,1,7),true,(16151/125000)⟩, ⟨areaIndex (3,4,7),false,(279391/500000)⟩,
   ⟨areaIndex (1,7,8),true,(99361/1000000)⟩, ⟨areaIndex (7,8,9),true,(8409/62500)⟩, ⟨areaIndex (5,7,8),true,(61841/500000)⟩,
   ⟨areaIndex (3,7,9),true,(89977/500000)⟩, ⟨areaIndex (2,7,8),true,(5253/40000)⟩, ⟨areaIndex (2,3,7),true,(44623/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 14,[4, 3, 6],⟨areaIndex (0,1,8),true,(327793/1000000)⟩⟩, .regular ⟨.polynomial 15,[1, 243, 12],⟨areaIndex (0,2,3),true,(8021/20000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 5, 12],⟨areaIndex (0,2,8),true,(360107/1000000)⟩⟩, .regular ⟨.polynomial 17,[245, 240, 12],⟨areaIndex (0,3,9),true,(182977/500000)⟩⟩,
   .regular ⟨.polynomial 18,[230, 229, 16],⟨areaIndex (1,4,5),true,(5184/15625)⟩⟩, .regular ⟨.polynomial 20,[19, 221, 17],⟨areaIndex (2,4,5),true,(336303/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[218, 8, 210],⟨areaIndex (3,4,9),true,(147771/500000)⟩⟩, .regular ⟨.polynomial 21,[187, 16, 210],⟨areaIndex (3,5,9),true,(392671/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 211, 15],⟨areaIndex (5,8,9),true,(175613/500000)⟩⟩, .regular ⟨.polynomial 23,[244, 1, 238, 229, 188],⟨areaIndex (1,3,9),true,(104303/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[222, 2, 3, 220, 205],⟨areaIndex (3,8,9),true,(27397/250000)⟩⟩, .regular ⟨.polynomial 25,[96, 250, 225, 11, 5, 253, 190],⟨areaIndex (0,4,7),true,(13221/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(13221/100000)⟩, ⟨areaIndex (3,8,9),true,(27397/250000)⟩, ⟨areaIndex (1,3,9),true,(104303/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(175613/500000)⟩, ⟨areaIndex (3,5,9),true,(392671/1000000)⟩, ⟨areaIndex (3,4,9),true,(147771/500000)⟩,
   ⟨areaIndex (2,4,5),true,(336303/1000000)⟩, ⟨areaIndex (1,4,5),true,(5184/15625)⟩, ⟨areaIndex (0,3,9),true,(182977/500000)⟩,
   ⟨areaIndex (0,2,8),true,(360107/1000000)⟩, ⟨areaIndex (0,2,3),true,(8021/20000)⟩, ⟨areaIndex (0,1,8),true,(327793/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[244, 4, 227, 241, 243, 222, 191],⟨areaIndex (1,8,9),true,(116299/1000000)⟩⟩, .regular ⟨.polynomial 27,[225, 2, 217],⟨areaIndex (3,4,9),true,(73897/250000)⟩⟩,
   .support 29 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [227, 27] ⟨areaIndex (2,4,7),true,(9781/100000)⟩, .regular ⟨.polynomial 13,[9],⟨areaIndex (2,3,4),false,(663697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[217, 93, 258, 20, 256, 11, 230],⟨areaIndex (4,5,7),true,(36447/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[217, 243, 5, 21, 15, 252, 102],⟨areaIndex (2,3,7),true,(22317/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[218, 244, 6, 22, 15, 250, 235],⟨areaIndex (2,7,8),true,(32839/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[219, 245, 7, 23, 15, 9, 5],⟨areaIndex (3,7,9),true,(180039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[218, 0, 257, 262, 21, 230, 11],⟨areaIndex (5,7,8),true,(1237/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[218, 4, 246, 247, 8, 225, 12],⟨areaIndex (7,8,9),true,(134573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 234, 239, 117, 255, 99, 248],⟨areaIndex (1,7,8),true,(12421/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[202, 203, 239, 5, 7, 218],⟨areaIndex (3,4,7),false,(558363/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(558363/1000000)⟩, ⟨areaIndex (1,7,8),true,(12421/125000)⟩, ⟨areaIndex (7,8,9),true,(134573/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(1237/10000)⟩, ⟨areaIndex (3,7,9),true,(180039/1000000)⟩, ⟨areaIndex (2,7,8),true,(32839/250000)⟩,
   ⟨areaIndex (2,3,7),true,(22317/125000)⟩, ⟨areaIndex (4,5,7),true,(36447/250000)⟩, ⟨areaIndex (2,3,4),false,(663697/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(9781/100000)⟩, ⟨areaIndex (3,4,9),true,(73897/250000)⟩, ⟨areaIndex (1,8,9),true,(116299/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[85, 3, 5, 240, 273, 272, 23],⟨areaIndex (0,1,7),true,(129221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[220, 232, 235, 237, 267, 13, 264],⟨areaIndex (0,7,8),true,(99243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[221, 233, 236, 238, 12, 18],⟨areaIndex (3,8,9),true,(27399/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 232, 236, 239, 217, 267, 266],⟨areaIndex (0,5,8),true,(23459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[192, 6, 231, 7, 273, 25, 271],⟨areaIndex (0,2,7),true,(32397/250000)⟩⟩, .regular ⟨.polynomial 14,[4, 3, 6],⟨areaIndex (0,1,8),true,(40979/125000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 4, 11],⟨areaIndex (0,2,8),true,(360187/1000000)⟩⟩, .regular ⟨.polynomial 17,[273, 268, 11],⟨areaIndex (0,3,9),true,(366039/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[258, 257, 15],⟨areaIndex (1,4,5),true,(82947/250000)⟩⟩, .regular ⟨.polynomial 20,[18, 249, 16],⟨areaIndex (2,4,5),true,(168299/500000)⟩⟩,
   .regular ⟨.polynomial 28,[246, 7, 238],⟨areaIndex (3,4,9),true,(73899/250000)⟩⟩, .regular ⟨.polynomial 21,[215, 15, 238],⟨areaIndex (3,5,9),true,(98189/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(98189/250000)⟩, ⟨areaIndex (3,4,9),true,(73899/250000)⟩, ⟨areaIndex (2,4,5),true,(168299/500000)⟩,
   ⟨areaIndex (1,4,5),true,(82947/250000)⟩, ⟨areaIndex (0,3,9),true,(366039/1000000)⟩, ⟨areaIndex (0,2,8),true,(360187/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(40979/125000)⟩, ⟨areaIndex (0,2,7),true,(32397/250000)⟩, ⟨areaIndex (0,5,8),true,(23459/250000)⟩,
   ⟨areaIndex (3,8,9),true,(27399/250000)⟩, ⟨areaIndex (0,7,8),true,(99243/1000000)⟩, ⟨areaIndex (0,1,7),true,(129221/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 22,[15, 239, 14],⟨areaIndex (5,8,9),true,(351273/1000000)⟩⟩, .regular ⟨.polynomial 23,[272, 1, 266, 257, 216],⟨areaIndex (1,3,9),true,(52157/500000)⟩⟩,
   .regular ⟨.polynomial 24,[250, 2, 3, 248, 233],⟨areaIndex (3,8,9),true,(109611/1000000)⟩⟩, .regular ⟨.polynomial 25,[124, 278, 253, 10, 5, 281, 218],⟨areaIndex (0,4,7),true,(6613/50000)⟩⟩,
   .regular ⟨.polynomial 26,[272, 4, 255, 269, 271, 250, 219],⟨areaIndex (1,8,9),true,(11631/100000)⟩⟩, .regular ⟨.polynomial 27,[253, 2, 245],⟨areaIndex (3,4,9),true,(295611/1000000)⟩⟩,
   .support 29 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [255, 26] ⟨areaIndex (2,4,7),true,(97991/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[244, 120, 285, 18, 283, 10, 257],⟨areaIndex (4,5,7),true,(2278/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[244, 270, 4, 19, 13, 276, 261],⟨areaIndex (2,7,8),true,(16421/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[245, 271, 5, 20, 13, 7, 3],⟨areaIndex (3,7,9),true,(180067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[244, 0, 283, 288, 18, 256, 9],⟨areaIndex (5,7,8),true,(61853/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,8,9, true⟩,[244, 3, 272, 273, 6, 251, 10],⟨areaIndex (7,8,9),true,(67291/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(67291/500000)⟩, ⟨areaIndex (5,7,8),true,(61853/500000)⟩, ⟨areaIndex (3,7,9),true,(180067/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(16421/125000)⟩, ⟨areaIndex (4,5,7),true,(2278/15625)⟩, ⟨areaIndex (2,4,7),true,(97991/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(295611/1000000)⟩, ⟨areaIndex (1,8,9),true,(11631/100000)⟩, ⟨areaIndex (0,4,7),true,(6613/50000)⟩,
   ⟨areaIndex (3,8,9),true,(109611/1000000)⟩, ⟨areaIndex (1,3,9),true,(52157/500000)⟩, ⟨areaIndex (5,8,9),true,(351273/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[109, 1, 3, 264, 297, 296, 18],⟨areaIndex (0,1,7),true,(129227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[244, 256, 259, 261, 7, 13],⟨areaIndex (3,8,9),true,(109613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[214, 2, 253, 3, 295, 19, 293],⟨areaIndex (0,2,7),true,(129599/1000000)⟩⟩, .regular ⟨.polynomial 17,[293, 288, 5],⟨areaIndex (0,3,9),true,(366067/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 268, 8],⟨areaIndex (2,4,5),true,(336783/1000000)⟩⟩, .regular ⟨.polynomial 28,[265, 3, 257],⟨areaIndex (3,4,9),true,(295613/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[234, 8, 257],⟨areaIndex (3,5,9),true,(24549/62500)⟩⟩, .regular ⟨.polynomial 23,[290, 0, 284, 275, 234],⟨areaIndex (1,3,9),true,(52159/500000)⟩⟩,
   .regular ⟨.polynomial 24,[268, 1, 2, 266, 251],⟨areaIndex (3,8,9),true,(54809/500000)⟩⟩, .regular ⟨.polynomial 25,[142, 296, 271, 6, 4, 299, 236],⟨areaIndex (0,4,7),true,(2067/15625)⟩⟩,
   .regular ⟨.polynomial 27,[270, 1, 262],⟨areaIndex (3,4,9),true,(147809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[259, 285, 1, 10, 7, 3, 0],⟨areaIndex (3,7,9),true,(180077/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(180077/1000000)⟩, ⟨areaIndex (3,4,9),true,(147809/500000)⟩, ⟨areaIndex (0,4,7),true,(2067/15625)⟩,
   ⟨areaIndex (3,8,9),true,(54809/500000)⟩, ⟨areaIndex (1,3,9),true,(52159/500000)⟩, ⟨areaIndex (3,5,9),true,(24549/62500)⟩,
   ⟨areaIndex (3,4,9),true,(295613/1000000)⟩, ⟨areaIndex (2,4,5),true,(336783/1000000)⟩, ⟨areaIndex (0,3,9),true,(366067/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(129599/1000000)⟩, ⟨areaIndex (3,8,9),true,(109613/1000000)⟩, ⟨areaIndex (0,1,7),true,(129227/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[255, 267, 270, 272, 1, 5],⟨areaIndex (3,8,9),true,(109619/1000000)⟩⟩, .regular ⟨.polynomial 17,[303, 298, 1],⟨areaIndex (0,3,9),true,(366077/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[274, 1, 266],⟨areaIndex (3,4,9),true,(295619/1000000)⟩⟩, .regular ⟨.polynomial 21,[243, 3, 266],⟨areaIndex (3,5,9),true,(196397/500000)⟩⟩,
   .regular ⟨.polynomial 24,[276, 0, 1, 274, 259],⟨areaIndex (3,8,9),true,(5481/50000)⟩⟩, .regular ⟨.polynomial 27,[277, 0, 269],⟨areaIndex (3,4,9),true,(14781/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(14781/50000)⟩, ⟨areaIndex (3,8,9),true,(5481/50000)⟩, ⟨areaIndex (3,5,9),true,(196397/500000)⟩,
   ⟨areaIndex (3,4,9),true,(295619/1000000)⟩, ⟨areaIndex (0,3,9),true,(366077/1000000)⟩, ⟨areaIndex (3,8,9),true,(109619/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(366077/1000000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(14781/50000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpmmStage1
