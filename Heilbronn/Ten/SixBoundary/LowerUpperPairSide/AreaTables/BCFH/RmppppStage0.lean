module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(192827/250000)), ((119863/1000000),(667273/1000000)), ((21133/200000),(192827/250000)), ((35959/100000),(907/1000)), ((71/100),(1)), ((119863/1000000),(743661/1000000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(119993903/125000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(786373165853/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(147030451/1000000000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(101174621267/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(53829/125000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119993903/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (786373165853/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898825378733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (147030451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (101174621267/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (53829/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 8 2 3 4 5

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 7 1 3 5 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 5 0 2 4 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 7 8 2 3 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,2,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,3,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (2,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,5,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,2,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,4,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,3,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (3,5,7) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 5 0 3 4 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,2,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation32 : Relation := .fan (0,3,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 8 0 2 3 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 7 2 3 5 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 28, 16],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 22, 16],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 18, 32, 23, 3],⟨areaIndex (1,5,8),true,(210713/1000000)⟩⟩, .regular ⟨.polynomial 3,[26, 19, 24, 22, 4],⟨areaIndex (4,5,8),true,(11783/125000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 0, 41, 25, 2],⟨areaIndex (0,5,8),true,(102529/1000000)⟩⟩, .regular ⟨.polynomial 5,[31, 0, 24, 45, 30, 42, 5],⟨areaIndex (0,3,8),true,(116417/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 26, 22, 39, 34, 28, 5],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩, .regular ⟨.polynomial 7,[49, 23, 44, 32, 47, 26, 15],⟨areaIndex (2,4,8),true,(29663/200000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 21, 27, 28, 33, 22, 8],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 9,[50, 47, 2],⟨areaIndex (0,2,3),true,(346373/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 5, 26],⟨areaIndex (0,3,5),true,(155973/500000)⟩⟩, .regular ⟨.polynomial 11,[48, 6, 7],⟨areaIndex (0,4,5),true,(289793/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(289793/1000000)⟩, ⟨areaIndex (0,3,5),true,(155973/500000)⟩, ⟨areaIndex (0,2,3),true,(346373/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (2,4,8),true,(29663/200000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(116417/1000000)⟩, ⟨areaIndex (0,5,8),true,(102529/1000000)⟩, ⟨areaIndex (4,5,8),true,(11783/125000)⟩,
   ⟨areaIndex (1,5,8),true,(210713/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 39, 3],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 13,[13, 5, 9],⟨areaIndex (2,5,8),false,(319499/500000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 5, 27],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩, .support 15 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [47, 1] ⟨areaIndex (1,2,5),true,(104727/1000000)⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (0,2,5),true,(289793/1000000)⟩⟩, .regular ⟨.polynomial 17,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[30, 11, 56, 59, 55, 10, 36],⟨areaIndex (4,7,8),true,(98723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[28, 39, 55, 60, 58, 45, 37],⟨areaIndex (3,4,7),true,(96973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[27, 16, 15, 57, 31, 30],⟨areaIndex (0,2,8),false,(761811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[28, 17, 16, 58, 11, 47, 46],⟨areaIndex (2,3,8),true,(3361/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[29, 18, 17, 59, 60, 2, 7],⟨areaIndex (3,7,8),true,(2903/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[26, 43, 50, 56, 54, 49, 41],⟨areaIndex (3,4,7),true,(207/2000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(207/2000)⟩, ⟨areaIndex (3,7,8),true,(2903/25000)⟩, ⟨areaIndex (2,3,8),true,(3361/15625)⟩,
   ⟨areaIndex (0,2,8),false,(761811/1000000)⟩, ⟨areaIndex (3,4,7),true,(96973/1000000)⟩, ⟨areaIndex (4,7,8),true,(98723/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(289793/1000000)⟩, ⟨areaIndex (1,2,5),true,(104727/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(56303/200000)⟩, ⟨areaIndex (2,5,8),false,(319499/500000)⟩, ⟨areaIndex (1,3,8),true,(56303/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[26, 40, 21, 11, 26],⟨areaIndex (1,5,8),false,(76957/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[27, 41, 22, 12, 9, 7],⟨areaIndex (2,5,8),false,(554107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[8, 42, 47, 4, 9, 15],⟨areaIndex (0,5,8),true,(125671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[9, 43, 48, 5, 33, 31],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[10, 44, 49, 6, 63, 30],⟨areaIndex (1,3,8),false,(574523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 45, 50, 7, 11],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[12, 46, 51, 8, 56, 30],⟨areaIndex (2,4,8),false,(483577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[13, 47, 52, 9, 54, 50],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[6, 45, 52, 54, 15, 72],⟨areaIndex (0,2,7),true,(11933/125000)⟩⟩, .regular ⟨.polynomial 18,[53, 10],⟨areaIndex (2,3,5),true,(71597/100000)⟩⟩,
   .regular ⟨.polynomial 19,[54, 15],⟨areaIndex (2,4,5),true,(698573/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 71, 55],⟨areaIndex (0,2,8),true,(35183/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(35183/125000)⟩, ⟨areaIndex (2,4,5),true,(698573/1000000)⟩, ⟨areaIndex (2,3,5),true,(71597/100000)⟩,
   ⟨areaIndex (0,2,7),true,(11933/125000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,4,8),false,(483577/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,3,8),false,(574523/1000000)⟩, ⟨areaIndex (1,2,8),false,(671139/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(125671/1000000)⟩, ⟨areaIndex (2,5,8),false,(554107/1000000)⟩, ⟨areaIndex (1,5,8),false,(76957/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[73, 9, 4],⟨areaIndex (0,4,5),true,(159219/500000)⟩⟩, .regular ⟨.polynomial 22,[66, 64, 14],⟨areaIndex (1,3,8),true,(7553/25000)⟩⟩,
   .regular ⟨.polynomial 23,[54, 15, 51],⟨areaIndex (3,5,7),true,(7553/25000)⟩⟩, .regular ⟨.polynomial 24,[82, 60, 22, 71, 18],⟨areaIndex (1,2,5),true,(140191/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 60, 4, 62, 14],⟨areaIndex (0,2,7),true,(47939/500000)⟩⟩, .regular ⟨.polynomial 26,[83, 59, 78, 67, 10],⟨areaIndex (0,3,4),true,(13199/125000)⟩⟩,
   .regular ⟨.polynomial 27,[25, 10, 5, 63, 42],⟨areaIndex (0,5,8),true,(66787/500000)⟩⟩, .regular ⟨.polynomial 2,[3, 59, 73, 64, 25],⟨areaIndex (1,5,8),true,(113927/500000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 60, 65, 63, 26],⟨areaIndex (4,5,8),true,(25059/250000)⟩⟩, .regular ⟨.polynomial 28,[3, 66, 63, 28, 82, 11, 45],⟨areaIndex (0,3,8),true,(69759/500000)⟩⟩,
   .regular ⟨.polynomial 6,[76, 66, 62, 79, 8, 68, 21],⟨areaIndex (2,3,7),true,(4113/25000)⟩⟩, .regular ⟨.polynomial 7,[89, 63, 84, 13, 11, 66, 55],⟨areaIndex (2,4,8),true,(150897/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(150897/1000000)⟩, ⟨areaIndex (2,3,7),true,(4113/25000)⟩, ⟨areaIndex (0,3,8),true,(69759/500000)⟩,
   ⟨areaIndex (4,5,8),true,(25059/250000)⟩, ⟨areaIndex (1,5,8),true,(113927/500000)⟩, ⟨areaIndex (0,5,8),true,(66787/500000)⟩,
   ⟨areaIndex (0,3,4),true,(13199/125000)⟩, ⟨areaIndex (0,2,7),true,(47939/500000)⟩, ⟨areaIndex (1,2,5),true,(140191/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(7553/25000)⟩, ⟨areaIndex (1,3,8),true,(7553/25000)⟩, ⟨areaIndex (0,4,5),true,(159219/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[7, 84, 68],⟨areaIndex (0,2,8),true,(140939/500000)⟩⟩, .regular ⟨.polynomial 10,[3, 6, 65],⟨areaIndex (0,3,5),true,(91523/250000)⟩⟩,
   .regular ⟨.polynomial 11,[87, 7, 5],⟨areaIndex (0,4,5),true,(32681/100000)⟩⟩, .regular ⟨.polynomial 30,[53, 13, 67],⟨areaIndex (1,5,8),false,(595051/1000000)⟩⟩,
   .support 31 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [84, 23] ⟨areaIndex (1,2,3),true,(122311/1000000)⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(32681/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[66, 7, 92, 13, 91, 6, 72],⟨areaIndex (4,7,8),true,(9899/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[62, 10, 12, 92, 66, 65],⟨areaIndex (0,2,8),false,(30201/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[63, 11, 13, 93, 94, 32, 17],⟨areaIndex (3,7,8),true,(1873/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[29, 77, 84, 90, 88, 83, 75],⟨areaIndex (3,4,7),true,(104009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[60, 74, 14, 20, 5, 24],⟨areaIndex (2,3,8),true,(28743/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[61, 75, 15, 21, 19, 41],⟨areaIndex (2,5,8),false,(265951/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(265951/500000)⟩, ⟨areaIndex (2,3,8),true,(28743/125000)⟩, ⟨areaIndex (3,4,7),true,(104009/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1873/15625)⟩, ⟨areaIndex (0,2,8),false,(30201/40000)⟩, ⟨areaIndex (4,7,8),true,(9899/100000)⟩,
   ⟨areaIndex (0,2,5),true,(32681/100000)⟩, ⟨areaIndex (1,2,3),true,(122311/1000000)⟩, ⟨areaIndex (1,5,8),false,(595051/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(32681/100000)⟩, ⟨areaIndex (0,3,5),true,(91523/250000)⟩, ⟨areaIndex (0,2,8),true,(140939/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[42, 76, 81, 1, 6, 10],⟨areaIndex (0,5,8),true,(73061/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[43, 77, 82, 2, 8, 63],⟨areaIndex (1,3,8),false,(285759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[2, 75, 82, 84, 8, 13],⟨areaIndex (0,2,7),true,(4257/40000)⟩⟩, .regular ⟨.polynomial 18,[83, 6],⟨areaIndex (2,3,5),true,(359861/500000)⟩⟩,
   .regular ⟨.polynomial 19,[84, 9],⟨areaIndex (2,4,5),true,(17471/25000)⟩⟩, .regular ⟨.polynomial 20,[2, 101, 85],⟨areaIndex (0,2,8),true,(11697/40000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 5, 82],⟨areaIndex (0,3,5),true,(4733/12500)⟩⟩, .regular ⟨.polynomial 22,[96, 94, 10],⟨areaIndex (1,3,8),true,(19117/62500)⟩⟩,
   .regular ⟨.polynomial 23,[84, 11, 81],⟨areaIndex (3,5,7),true,(19117/62500)⟩⟩, .regular ⟨.polynomial 24,[112, 90, 15, 101, 13],⟨areaIndex (1,2,5),true,(155129/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 90, 4, 92, 10],⟨areaIndex (0,2,7),true,(108269/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 87, 4, 92, 53],⟨areaIndex (0,5,8),true,(74991/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(74991/500000)⟩, ⟨areaIndex (0,2,7),true,(108269/1000000)⟩, ⟨areaIndex (1,2,5),true,(155129/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(19117/62500)⟩, ⟨areaIndex (1,3,8),true,(19117/62500)⟩, ⟨areaIndex (0,3,5),true,(4733/12500)⟩,
   ⟨areaIndex (0,2,8),true,(11697/40000)⟩, ⟨areaIndex (2,4,5),true,(17471/25000)⟩, ⟨areaIndex (2,3,5),true,(359861/500000)⟩,
   ⟨areaIndex (0,2,7),true,(4257/40000)⟩, ⟨areaIndex (1,3,8),false,(285759/500000)⟩, ⟨areaIndex (0,5,8),true,(73061/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[2, 88, 102, 93, 54],⟨areaIndex (1,5,8),true,(45877/200000)⟩⟩, .regular ⟨.polynomial 3,[8, 89, 94, 92, 55],⟨areaIndex (4,5,8),true,(100263/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[32, 95, 92, 20, 111, 10, 74],⟨areaIndex (0,3,8),true,(143819/1000000)⟩⟩, .regular ⟨.polynomial 6,[105, 95, 91, 108, 7, 97, 23],⟨areaIndex (2,3,7),true,(42701/250000)⟩⟩,
   .regular ⟨.polynomial 7,[118, 92, 113, 12, 10, 95, 84],⟨areaIndex (2,4,8),true,(152451/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 113, 97],⟨areaIndex (0,2,8),true,(294269/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 6, 94],⟨areaIndex (0,3,5),true,(386801/1000000)⟩⟩, .regular ⟨.polynomial 11,[116, 7, 5],⟨areaIndex (0,4,5),true,(68649/200000)⟩⟩,
   .regular ⟨.polynomial 30,[82, 12, 96],⟨areaIndex (1,5,8),false,(591299/1000000)⟩⟩, .support 31 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [113, 19] ⟨areaIndex (1,2,3),true,(123131/1000000)⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(68649/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[95, 7, 121, 12, 120, 6, 101],⟨areaIndex (4,7,8),true,(99151/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99151/1000000)⟩, ⟨areaIndex (0,2,5),true,(68649/200000)⟩, ⟨areaIndex (1,2,3),true,(123131/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(591299/1000000)⟩, ⟨areaIndex (0,4,5),true,(68649/200000)⟩, ⟨areaIndex (0,3,5),true,(386801/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(294269/1000000)⟩, ⟨areaIndex (2,4,8),true,(152451/1000000)⟩, ⟨areaIndex (2,3,7),true,(42701/250000)⟩,
   ⟨areaIndex (0,3,8),true,(143819/1000000)⟩, ⟨areaIndex (4,5,8),true,(100263/1000000)⟩, ⟨areaIndex (1,5,8),true,(45877/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[91, 10, 12, 121, 95, 94],⟨areaIndex (0,2,8),false,(150999/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[92, 11, 13, 122, 123, 27, 16],⟨areaIndex (3,7,8),true,(60321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[88, 102, 13, 18, 4, 22],⟨areaIndex (2,3,8),true,(233893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[89, 103, 14, 19, 17, 69],⟨areaIndex (2,5,8),false,(263531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[70, 104, 109, 1, 5, 9],⟨areaIndex (0,5,8),true,(154177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[71, 105, 110, 2, 7, 91],⟨areaIndex (1,3,8),false,(285717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[2, 103, 110, 112, 7, 12],⟨areaIndex (0,2,7),true,(112489/1000000)⟩⟩, .regular ⟨.polynomial 18,[111, 5],⟨areaIndex (2,3,5),true,(180123/250000)⟩⟩,
   .regular ⟨.polynomial 19,[112, 8],⟨areaIndex (2,4,5),true,(699001/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 131, 17],⟨areaIndex (0,2,3),true,(376293/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 130, 114],⟨areaIndex (0,2,8),true,(298489/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 6, 111],⟨areaIndex (0,3,5),true,(97749/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(97749/250000)⟩, ⟨areaIndex (0,2,8),true,(298489/1000000)⟩, ⟨areaIndex (0,2,3),true,(376293/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(699001/1000000)⟩, ⟨areaIndex (2,3,5),true,(180123/250000)⟩, ⟨areaIndex (0,2,7),true,(112489/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(285717/500000)⟩, ⟨areaIndex (0,5,8),true,(154177/1000000)⟩, ⟨areaIndex (2,5,8),false,(263531/500000)⟩,
   ⟨areaIndex (2,3,8),true,(233893/1000000)⟩, ⟨areaIndex (3,7,8),true,(60321/500000)⟩, ⟨areaIndex (0,2,8),false,(150999/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[125, 123, 10],⟨areaIndex (1,3,8),true,(153321/500000)⟩⟩, .regular ⟨.polynomial 23,[113, 11, 110],⟨areaIndex (3,5,7),true,(153321/500000)⟩⟩,
   .regular ⟨.polynomial 24,[141, 119, 15, 130, 13],⟨areaIndex (1,2,5),true,(161209/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 119, 4, 121, 11],⟨areaIndex (0,2,7),true,(113233/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 116, 4, 121, 82],⟨areaIndex (0,5,8),true,(38867/250000)⟩⟩, .regular ⟨.polynomial 2,[2, 117, 131, 122, 83],⟨areaIndex (1,5,8),true,(230009/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 118, 123, 121, 84],⟨areaIndex (4,5,8),true,(2507/25000)⟩⟩, .regular ⟨.polynomial 28,[61, 124, 121, 20, 140, 11, 103],⟨areaIndex (0,3,8),true,(72817/500000)⟩⟩,
   .regular ⟨.polynomial 6,[134, 124, 120, 137, 7, 126, 23],⟨areaIndex (2,3,7),true,(21501/125000)⟩⟩, .regular ⟨.polynomial 35,[11, 2, 13, 142, 22, 123, 113],⟨areaIndex (2,4,8),true,(155273/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 142, 126],⟨areaIndex (0,2,8),true,(299233/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 6, 123],⟨areaIndex (0,3,5),true,(197051/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(197051/500000)⟩, ⟨areaIndex (0,2,8),true,(299233/1000000)⟩, ⟨areaIndex (2,4,8),true,(155273/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(21501/125000)⟩, ⟨areaIndex (0,3,8),true,(72817/500000)⟩, ⟨areaIndex (4,5,8),true,(2507/25000)⟩,
   ⟨areaIndex (1,5,8),true,(230009/1000000)⟩, ⟨areaIndex (0,5,8),true,(38867/250000)⟩, ⟨areaIndex (0,2,7),true,(113233/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(161209/1000000)⟩, ⟨areaIndex (3,5,7),true,(153321/500000)⟩, ⟨areaIndex (1,3,8),true,(153321/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 11,[145, 7, 5],⟨areaIndex (0,4,5),true,(87187/250000)⟩⟩, .regular ⟨.polynomial 30,[111, 12, 125],⟨areaIndex (1,5,8),false,(590529/1000000)⟩⟩,
   .support 31 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [142, 20] ⟨areaIndex (1,2,3),true,(61577/500000)⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(87187/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[124, 7, 150, 12, 149, 6, 130],⟨areaIndex (4,7,8),true,(99443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[120, 10, 12, 150, 124, 123],⟨areaIndex (0,2,8),false,(30199/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[121, 11, 13, 151, 152, 56, 16],⟨areaIndex (3,7,8),true,(30203/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[117, 131, 13, 18, 4, 23],⟨areaIndex (2,3,8),true,(234693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[118, 132, 14, 19, 17, 98],⟨areaIndex (2,5,8),false,(262893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[99, 133, 138, 1, 5, 9],⟨areaIndex (0,5,8),true,(156987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[100, 134, 139, 2, 7, 120],⟨areaIndex (1,3,8),false,(571431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[2, 132, 139, 141, 7, 12],⟨areaIndex (0,2,7),true,(114613/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(114613/1000000)⟩, ⟨areaIndex (1,3,8),false,(571431/1000000)⟩, ⟨areaIndex (0,5,8),true,(156987/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(262893/500000)⟩, ⟨areaIndex (2,3,8),true,(234693/1000000)⟩, ⟨areaIndex (3,7,8),true,(30203/250000)⟩,
   ⟨areaIndex (0,2,8),false,(30199/40000)⟩, ⟨areaIndex (4,7,8),true,(99443/1000000)⟩, ⟨areaIndex (0,2,5),true,(87187/250000)⟩,
   ⟨areaIndex (1,2,3),true,(61577/500000)⟩, ⟨areaIndex (1,5,8),false,(590529/1000000)⟩, ⟨areaIndex (0,4,5),true,(87187/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[140, 5],⟨areaIndex (2,3,5),true,(360331/500000)⟩⟩, .regular ⟨.polynomial 19,[141, 8],⟨areaIndex (2,4,5),true,(699293/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 160, 17],⟨areaIndex (0,2,3),true,(379621/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 159, 143],⟨areaIndex (0,2,8),true,(300613/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 6, 140],⟨areaIndex (0,3,5),true,(395621/1000000)⟩⟩, .regular ⟨.polynomial 22,[154, 152, 10],⟨areaIndex (1,3,8),true,(76703/250000)⟩⟩,
   .regular ⟨.polynomial 23,[142, 11, 139],⟨areaIndex (3,5,7),true,(76703/250000)⟩⟩, .regular ⟨.polynomial 24,[170, 148, 15, 159, 13],⟨areaIndex (1,2,5),true,(163247/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 148, 4, 150, 11],⟨areaIndex (0,2,7),true,(114857/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 145, 3, 8, 131],⟨areaIndex (2,3,8),true,(234869/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 146, 5, 151, 112],⟨areaIndex (0,5,8),true,(31491/200000)⟩⟩, .regular ⟨.polynomial 2,[3, 147, 161, 152, 113],⟨areaIndex (1,5,8),true,(115109/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(115109/500000)⟩, ⟨areaIndex (0,5,8),true,(31491/200000)⟩, ⟨areaIndex (2,3,8),true,(234869/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(114857/1000000)⟩, ⟨areaIndex (1,2,5),true,(163247/1000000)⟩, ⟨areaIndex (3,5,7),true,(76703/250000)⟩,
   ⟨areaIndex (1,3,8),true,(76703/250000)⟩, ⟨areaIndex (0,3,5),true,(395621/1000000)⟩, ⟨areaIndex (0,2,8),true,(300613/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(379621/1000000)⟩, ⟨areaIndex (2,4,5),true,(699293/1000000)⟩, ⟨areaIndex (2,3,5),true,(360331/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 3,[10, 148, 153, 151, 114],⟨areaIndex (4,5,8),true,(10031/100000)⟩⟩, .regular ⟨.polynomial 28,[91, 154, 151, 21, 170, 12, 133],⟨areaIndex (0,3,8),true,(18279/125000)⟩⟩,
   .regular ⟨.polynomial 6,[164, 154, 150, 167, 8, 156, 24],⟨areaIndex (2,3,7),true,(172259/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 2, 14, 172, 23, 153, 143],⟨areaIndex (2,4,8),true,(31253/200000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 172, 156],⟨areaIndex (0,2,8),true,(300857/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 6, 153],⟨areaIndex (0,3,5),true,(396687/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[175, 7, 5],⟨areaIndex (0,4,5),true,(70153/200000)⟩⟩, .regular ⟨.polynomial 30,[141, 13, 155],⟨areaIndex (1,5,8),false,(590359/1000000)⟩⟩,
   .support 31 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [172, 21] ⟨areaIndex (1,2,3),true,(24631/200000)⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(70153/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[154, 7, 180, 13, 179, 6, 160],⟨areaIndex (4,7,8),true,(19909/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[150, 10, 12, 180, 154, 153],⟨areaIndex (0,2,8),false,(754941/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(754941/1000000)⟩, ⟨areaIndex (4,7,8),true,(19909/200000)⟩, ⟨areaIndex (0,2,5),true,(70153/200000)⟩,
   ⟨areaIndex (1,2,3),true,(24631/200000)⟩, ⟨areaIndex (1,5,8),false,(590359/1000000)⟩, ⟨areaIndex (0,4,5),true,(70153/200000)⟩,
   ⟨areaIndex (0,3,5),true,(396687/1000000)⟩, ⟨areaIndex (0,2,8),true,(300857/1000000)⟩, ⟨areaIndex (2,4,8),true,(31253/200000)⟩,
   ⟨areaIndex (2,3,7),true,(172259/1000000)⟩, ⟨areaIndex (0,3,8),true,(18279/125000)⟩, ⟨areaIndex (4,5,8),true,(10031/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[151, 11, 13, 181, 182, 86, 17],⟨areaIndex (3,7,8),true,(120861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[147, 161, 13, 19, 17, 127],⟨areaIndex (2,5,8),false,(262719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[128, 162, 167, 16, 4, 8],⟨areaIndex (0,5,8),true,(157989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[1, 160, 167, 169, 5, 10],⟨areaIndex (0,2,7),true,(115333/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[168, 3],⟨areaIndex (2,3,5),true,(720711/1000000)⟩⟩, .regular ⟨.polynomial 19,[169, 6],⟨areaIndex (2,4,5),true,(139879/200000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 188, 15],⟨areaIndex (0,2,3),true,(23787/62500)⟩⟩, .regular ⟨.polynomial 20,[3, 187, 171],⟨areaIndex (0,2,8),true,(301333/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 5, 168],⟨areaIndex (0,3,5),true,(397221/1000000)⟩⟩, .regular ⟨.polynomial 22,[182, 180, 8],⟨areaIndex (1,3,8),true,(306861/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[170, 9, 167],⟨areaIndex (3,5,7),true,(306861/1000000)⟩⟩, .regular ⟨.polynomial 24,[198, 176, 13, 187, 11],⟨areaIndex (1,2,5),true,(41/250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(41/250)⟩, ⟨areaIndex (3,5,7),true,(306861/1000000)⟩, ⟨areaIndex (1,3,8),true,(306861/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(397221/1000000)⟩, ⟨areaIndex (0,2,8),true,(301333/1000000)⟩, ⟨areaIndex (0,2,3),true,(23787/62500)⟩,
   ⟨areaIndex (2,4,5),true,(139879/200000)⟩, ⟨areaIndex (2,3,5),true,(720711/1000000)⟩, ⟨areaIndex (0,2,7),true,(115333/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(157989/1000000)⟩, ⟨areaIndex (2,5,8),false,(262719/500000)⟩, ⟨areaIndex (3,7,8),true,(120861/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[14, 176, 4, 178, 10],⟨areaIndex (0,2,7),true,(57709/500000)⟩⟩, .regular ⟨.polynomial 36,[16, 173, 3, 8, 159],⟨areaIndex (2,3,8),true,(5873/25000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 174, 5, 179, 140],⟨areaIndex (0,5,8),true,(79077/500000)⟩⟩, .regular ⟨.polynomial 2,[3, 175, 189, 180, 141],⟨areaIndex (1,5,8),true,(46059/200000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 176, 181, 179, 142],⟨areaIndex (4,5,8),true,(627/6250)⟩⟩, .regular ⟨.polynomial 28,[119, 182, 179, 19, 198, 12, 161],⟨areaIndex (0,3,8),true,(2929/20000)⟩⟩,
   .regular ⟨.polynomial 6,[192, 182, 178, 195, 8, 184, 22],⟨areaIndex (2,3,7),true,(172317/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 2, 14, 200, 21, 181, 171],⟨areaIndex (2,4,8),true,(78299/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 200, 184],⟨areaIndex (0,2,8),true,(150709/500000)⟩⟩, .regular ⟨.polynomial 10,[3, 6, 181],⟨areaIndex (0,3,5),true,(99401/250000)⟩⟩,
   .regular ⟨.polynomial 11,[203, 7, 5],⟨areaIndex (0,4,5),true,(175737/500000)⟩⟩, .regular ⟨.polynomial 30,[169, 13, 183],⟨areaIndex (1,5,8),false,(59031/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(59031/100000)⟩, ⟨areaIndex (0,4,5),true,(175737/500000)⟩, ⟨areaIndex (0,3,5),true,(99401/250000)⟩,
   ⟨areaIndex (0,2,8),true,(150709/500000)⟩, ⟨areaIndex (2,4,8),true,(78299/500000)⟩, ⟨areaIndex (2,3,7),true,(172317/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(2929/20000)⟩, ⟨areaIndex (4,5,8),true,(627/6250)⟩, ⟨areaIndex (1,5,8),true,(46059/200000)⟩,
   ⟨areaIndex (0,5,8),true,(79077/500000)⟩, ⟨areaIndex (2,3,8),true,(5873/25000)⟩, ⟨areaIndex (0,2,7),true,(57709/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(175737/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[181, 6, 207, 12, 206, 5, 187],⟨areaIndex (4,7,8),true,(4979/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[177, 9, 11, 207, 181, 180],⟨areaIndex (0,2,8),false,(75493/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[178, 10, 12, 208, 209, 113, 16],⟨areaIndex (3,7,8),true,(120877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[174, 188, 12, 18, 16, 154],⟨areaIndex (2,5,8),false,(525323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[155, 189, 194, 15, 4, 7],⟨areaIndex (0,5,8),true,(19793/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[1, 187, 194, 196, 5, 9],⟨areaIndex (0,2,7),true,(1806/15625)⟩⟩, .regular ⟨.polynomial 18,[195, 3],⟨areaIndex (2,3,5),true,(720727/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[196, 6],⟨areaIndex (2,4,5),true,(69943/100000)⟩⟩, .regular ⟨.polynomial 34,[2, 215, 14],⟨areaIndex (0,2,3),true,(380901/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 214, 198],⟨areaIndex (0,2,8),true,(18849/62500)⟩⟩, .regular ⟨.polynomial 32,[17, 5, 195],⟨areaIndex (0,3,5),true,(198897/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(198897/500000)⟩, ⟨areaIndex (0,2,8),true,(18849/62500)⟩, ⟨areaIndex (0,2,3),true,(380901/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(69943/100000)⟩, ⟨areaIndex (2,3,5),true,(720727/1000000)⟩, ⟨areaIndex (0,2,7),true,(1806/15625)⟩,
   ⟨areaIndex (0,5,8),true,(19793/125000)⟩, ⟨areaIndex (2,5,8),false,(525323/1000000)⟩, ⟨areaIndex (3,7,8),true,(120877/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(75493/100000)⟩, ⟨areaIndex (4,7,8),true,(4979/50000)⟩, ⟨areaIndex (0,2,5),true,(175737/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 22,[209, 207, 8],⟨areaIndex (1,3,8),true,(306877/1000000)⟩⟩, .regular ⟨.polynomial 23,[197, 9, 194],⟨areaIndex (3,5,7),true,(306877/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[225, 203, 13, 214, 11],⟨areaIndex (1,2,5),true,(20533/125000)⟩⟩, .regular ⟨.polynomial 25,[14, 203, 4, 205, 10],⟨areaIndex (0,2,7),true,(115613/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[43, 200, 3, 8, 186],⟨areaIndex (2,3,8),true,(234937/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 201, 5, 206, 167],⟨areaIndex (0,5,8),true,(158403/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 202, 216, 207, 168],⟨areaIndex (1,5,8),true,(115161/500000)⟩⟩, .regular ⟨.polynomial 3,[10, 203, 208, 206, 169],⟨areaIndex (4,5,8),true,(25081/250000)⟩⟩,
   .regular ⟨.polynomial 28,[146, 209, 206, 19, 225, 12, 188],⟨areaIndex (0,3,8),true,(146527/1000000)⟩⟩, .regular ⟨.polynomial 6,[219, 209, 205, 222, 8, 211, 21],⟨areaIndex (2,3,7),true,(86167/500000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 2, 14, 227, 21, 208, 198],⟨areaIndex (2,4,8),true,(19589/125000)⟩⟩, .regular ⟨.polynomial 29,[7, 227, 211],⟨areaIndex (0,2,8),true,(301613/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(301613/1000000)⟩, ⟨areaIndex (2,4,8),true,(19589/125000)⟩, ⟨areaIndex (2,3,7),true,(86167/500000)⟩,
   ⟨areaIndex (0,3,8),true,(146527/1000000)⟩, ⟨areaIndex (4,5,8),true,(25081/250000)⟩, ⟨areaIndex (1,5,8),true,(115161/500000)⟩,
   ⟨areaIndex (0,5,8),true,(158403/1000000)⟩, ⟨areaIndex (2,3,8),true,(234937/1000000)⟩, ⟨areaIndex (0,2,7),true,(115613/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(20533/125000)⟩, ⟨areaIndex (3,5,7),true,(306877/1000000)⟩, ⟨areaIndex (1,3,8),true,(306877/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 10,[3, 6, 208],⟨areaIndex (0,3,5),true,(39793/100000)⟩⟩, .regular ⟨.polynomial 11,[230, 7, 5],⟨areaIndex (0,4,5),true,(351727/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[196, 13, 210],⟨areaIndex (1,5,8),false,(295147/500000)⟩⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(351727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[208, 6, 234, 12, 233, 5, 214],⟨areaIndex (4,7,8),true,(12449/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[204, 9, 11, 234, 208, 207],⟨areaIndex (0,2,8),false,(30197/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[205, 10, 12, 235, 236, 140, 16],⟨areaIndex (3,7,8),true,(60441/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[201, 215, 12, 18, 16, 181],⟨areaIndex (2,5,8),false,(525283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[182, 216, 221, 15, 4, 7],⟨areaIndex (0,5,8),true,(15847/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[1, 214, 221, 223, 5, 9],⟨areaIndex (0,2,7),true,(14459/125000)⟩⟩,
   .regular ⟨.polynomial 18,[222, 3],⟨areaIndex (2,3,5),true,(180183/250000)⟩⟩, .regular ⟨.polynomial 19,[223, 6],⟨areaIndex (2,4,5),true,(349721/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(349721/500000)⟩, ⟨areaIndex (2,3,5),true,(180183/250000)⟩, ⟨areaIndex (0,2,7),true,(14459/125000)⟩,
   ⟨areaIndex (0,5,8),true,(15847/100000)⟩, ⟨areaIndex (2,5,8),false,(525283/1000000)⟩, ⟨areaIndex (3,7,8),true,(60441/500000)⟩,
   ⟨areaIndex (0,2,8),false,(30197/40000)⟩, ⟨areaIndex (4,7,8),true,(12449/125000)⟩, ⟨areaIndex (0,2,5),true,(351727/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(295147/500000)⟩, ⟨areaIndex (0,4,5),true,(351727/1000000)⟩, ⟨areaIndex (0,3,5),true,(39793/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[2, 242, 14],⟨areaIndex (0,2,3),true,(190503/500000)⟩⟩, .regular ⟨.polynomial 20,[3, 241, 225],⟨areaIndex (0,2,8),true,(37709/125000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 5, 222],⟨areaIndex (0,3,5),true,(397997/1000000)⟩⟩, .regular ⟨.polynomial 22,[236, 234, 8],⟨areaIndex (1,3,8),true,(153441/500000)⟩⟩,
   .regular ⟨.polynomial 23,[224, 9, 221],⟨areaIndex (3,5,7),true,(153441/500000)⟩⟩, .regular ⟨.polynomial 24,[252, 230, 13, 241, 11],⟨areaIndex (1,2,5),true,(164359/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 230, 4, 232, 10],⟨areaIndex (0,2,7),true,(57841/500000)⟩⟩, .regular ⟨.polynomial 36,[70, 227, 3, 8, 213],⟨areaIndex (2,3,8),true,(117471/500000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 228, 5, 233, 194],⟨areaIndex (0,5,8),true,(158491/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 229, 243, 234, 195],⟨areaIndex (1,5,8),true,(57583/250000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 230, 235, 233, 196],⟨areaIndex (4,5,8),true,(4013/40000)⟩⟩, .regular ⟨.polynomial 28,[173, 236, 233, 19, 252, 12, 215],⟨areaIndex (0,3,8),true,(73277/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(73277/500000)⟩, ⟨areaIndex (4,5,8),true,(4013/40000)⟩, ⟨areaIndex (1,5,8),true,(57583/250000)⟩,
   ⟨areaIndex (0,5,8),true,(158491/1000000)⟩, ⟨areaIndex (2,3,8),true,(117471/500000)⟩, ⟨areaIndex (0,2,7),true,(57841/500000)⟩,
   ⟨areaIndex (1,2,5),true,(164359/1000000)⟩, ⟨areaIndex (3,5,7),true,(153441/500000)⟩, ⟨areaIndex (1,3,8),true,(153441/500000)⟩,
   ⟨areaIndex (0,3,5),true,(397997/1000000)⟩, ⟨areaIndex (0,2,8),true,(37709/125000)⟩, ⟨areaIndex (0,2,3),true,(190503/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 6,[246, 236, 232, 249, 8, 238, 21],⟨areaIndex (2,3,7),true,(172339/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 2, 14, 254, 21, 235, 225],⟨areaIndex (2,4,8),true,(156751/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 254, 238],⟨areaIndex (0,2,8),true,(150841/500000)⟩⟩, .regular ⟨.polynomial 10,[3, 6, 235],⟨areaIndex (0,3,5),true,(79609/200000)⟩⟩,
   .regular ⟨.polynomial 11,[257, 7, 5],⟨areaIndex (0,4,5),true,(43977/125000)⟩⟩, .regular ⟨.polynomial 30,[223, 13, 237],⟨areaIndex (1,5,8),false,(590289/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(43977/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[235, 6, 261, 12, 260, 5, 241],⟨areaIndex (4,7,8),true,(24899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[231, 9, 11, 261, 235, 234],⟨areaIndex (0,2,8),false,(188731/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[232, 10, 12, 262, 263, 167, 16],⟨areaIndex (3,7,8),true,(30221/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[228, 242, 12, 18, 16, 208],⟨areaIndex (2,5,8),false,(52527/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[209, 243, 248, 15, 4, 7],⟨areaIndex (0,5,8),true,(31703/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(31703/200000)⟩, ⟨areaIndex (2,5,8),false,(52527/100000)⟩, ⟨areaIndex (3,7,8),true,(30221/250000)⟩,
   ⟨areaIndex (0,2,8),false,(188731/250000)⟩, ⟨areaIndex (4,7,8),true,(24899/250000)⟩, ⟨areaIndex (0,2,5),true,(43977/125000)⟩,
   ⟨areaIndex (1,5,8),false,(590289/1000000)⟩, ⟨areaIndex (0,4,5),true,(43977/125000)⟩, ⟨areaIndex (0,3,5),true,(79609/200000)⟩,
   ⟨areaIndex (0,2,8),true,(150841/500000)⟩, ⟨areaIndex (2,4,8),true,(156751/1000000)⟩, ⟨areaIndex (2,3,7),true,(172339/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[1, 241, 248, 250, 5, 9],⟨areaIndex (0,2,7),true,(57851/500000)⟩⟩, .regular ⟨.polynomial 18,[249, 3],⟨areaIndex (2,3,5),true,(360367/500000)⟩⟩,
   .regular ⟨.polynomial 19,[250, 6],⟨areaIndex (2,4,5),true,(349723/500000)⟩⟩, .regular ⟨.polynomial 34,[2, 269, 14],⟨areaIndex (0,2,3),true,(381041/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 268, 252],⟨areaIndex (0,2,8),true,(150851/500000)⟩⟩, .regular ⟨.polynomial 32,[17, 5, 249],⟨areaIndex (0,3,5),true,(398069/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[263, 261, 8],⟨areaIndex (1,3,8),true,(76721/250000)⟩⟩, .regular ⟨.polynomial 23,[251, 9, 248],⟨areaIndex (3,5,7),true,(76721/250000)⟩⟩,
   .regular ⟨.polynomial 24,[279, 257, 13, 268, 11],⟨areaIndex (1,2,5),true,(20549/125000)⟩⟩, .regular ⟨.polynomial 25,[14, 257, 4, 259, 10],⟨areaIndex (0,2,7),true,(57853/500000)⟩⟩,
   .regular ⟨.polynomial 36,[97, 254, 3, 8, 240],⟨areaIndex (2,3,8),true,(3671/15625)⟩⟩, .regular ⟨.polynomial 33,[16, 255, 5, 260, 221],⟨areaIndex (0,5,8),true,(79261/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(79261/500000)⟩, ⟨areaIndex (2,3,8),true,(3671/15625)⟩, ⟨areaIndex (0,2,7),true,(57853/500000)⟩,
   ⟨areaIndex (1,2,5),true,(20549/125000)⟩, ⟨areaIndex (3,5,7),true,(76721/250000)⟩, ⟨areaIndex (1,3,8),true,(76721/250000)⟩,
   ⟨areaIndex (0,3,5),true,(398069/1000000)⟩, ⟨areaIndex (0,2,8),true,(150851/500000)⟩, ⟨areaIndex (0,2,3),true,(381041/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(349723/500000)⟩, ⟨areaIndex (2,3,5),true,(360367/500000)⟩, ⟨areaIndex (0,2,7),true,(57851/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 2,[3, 256, 270, 261, 222],⟨areaIndex (1,5,8),true,(46067/200000)⟩⟩, .regular ⟨.polynomial 28,[199, 262, 259, 18, 278, 11, 241],⟨areaIndex (0,3,8),true,(146563/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[272, 262, 258, 275, 7, 264, 20],⟨areaIndex (2,3,7),true,(172341/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 28, 13, 280, 20, 261, 251],⟨areaIndex (2,4,8),true,(31353/200000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 280, 264],⟨areaIndex (0,2,8),true,(150853/500000)⟩⟩, .regular ⟨.polynomial 10,[3, 5, 261],⟨areaIndex (0,3,5),true,(79617/200000)⟩⟩,
   .regular ⟨.polynomial 11,[283, 6, 31],⟨areaIndex (0,4,5),true,(351847/1000000)⟩⟩, .regular ⟨.polynomial 30,[249, 12, 263],⟨areaIndex (1,5,8),false,(590287/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(351847/1000000)⟩⟩, .regular ⟨.polynomial 37,[18],⟨areaIndex (2,3,4),false,(150277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[262, 7, 288, 12, 287, 6, 268],⟨areaIndex (4,7,8),true,(99597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[258, 36, 11, 288, 289, 193, 15],⟨areaIndex (3,7,8),true,(24177/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(24177/200000)⟩, ⟨areaIndex (4,7,8),true,(99597/1000000)⟩, ⟨areaIndex (2,3,4),false,(150277/500000)⟩,
   ⟨areaIndex (0,2,5),true,(351847/1000000)⟩, ⟨areaIndex (1,5,8),false,(590287/1000000)⟩, ⟨areaIndex (0,4,5),true,(351847/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(79617/200000)⟩, ⟨areaIndex (0,2,8),true,(150853/500000)⟩, ⟨areaIndex (2,4,8),true,(31353/200000)⟩,
   ⟨areaIndex (2,3,7),true,(172341/1000000)⟩, ⟨areaIndex (0,3,8),true,(146563/1000000)⟩, ⟨areaIndex (1,5,8),true,(46067/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[254, 268, 11, 17, 15, 234],⟨areaIndex (2,5,8),false,(105053/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[235, 269, 274, 14, 4, 7],⟨areaIndex (0,5,8),true,(15853/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[1, 267, 274, 276, 5, 9],⟨areaIndex (0,2,7),true,(115713/1000000)⟩⟩, .regular ⟨.polynomial 18,[275, 3],⟨areaIndex (2,3,5),true,(144147/200000)⟩⟩,
   .regular ⟨.polynomial 19,[276, 5],⟨areaIndex (2,4,5),true,(699447/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 295, 14],⟨areaIndex (0,2,3),true,(190527/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 294, 278],⟨areaIndex (0,2,8),true,(301713/1000000)⟩⟩, .regular ⟨.polynomial 32,[17, 5, 275],⟨areaIndex (0,3,5),true,(398093/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[289, 287, 8],⟨areaIndex (1,3,8),true,(61377/200000)⟩⟩, .regular ⟨.polynomial 23,[277, 9, 274],⟨areaIndex (3,5,7),true,(61377/200000)⟩⟩,
   .regular ⟨.polynomial 24,[305, 283, 13, 294, 37],⟨areaIndex (1,2,5),true,(164403/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 283, 4, 285, 10],⟨areaIndex (0,2,7),true,(23143/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(23143/200000)⟩, ⟨areaIndex (1,2,5),true,(164403/1000000)⟩, ⟨areaIndex (3,5,7),true,(61377/200000)⟩,
   ⟨areaIndex (1,3,8),true,(61377/200000)⟩, ⟨areaIndex (0,3,5),true,(398093/1000000)⟩, ⟨areaIndex (0,2,8),true,(301713/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(190527/500000)⟩, ⟨areaIndex (2,4,5),true,(699447/1000000)⟩, ⟨areaIndex (2,3,5),true,(144147/200000)⟩,
   ⟨areaIndex (0,2,7),true,(115713/1000000)⟩, ⟨areaIndex (0,5,8),true,(15853/100000)⟩, ⟨areaIndex (2,5,8),false,(105053/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[123, 280, 3, 8, 266],⟨areaIndex (2,3,8),true,(46989/200000)⟩⟩, .regular ⟨.polynomial 38,[9, 282, 289, 284, 15],⟨areaIndex (3,5,9),true,(15737/62500)⟩⟩,
   .regular ⟨.polynomial 33,[17, 282, 6, 287, 248],⟨areaIndex (0,5,8),true,(158533/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 283, 297, 288, 249],⟨areaIndex (1,5,8),true,(3599/15625)⟩⟩,
   .regular ⟨.polynomial 39,[12, 295, 284, 301, 289, 297, 238],⟨areaIndex (1,5,7),true,(2968/15625)⟩⟩, .regular ⟨.polynomial 28,[227, 290, 287, 20, 306, 13, 269],⟨areaIndex (0,3,8),true,(146567/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[300, 290, 286, 303, 9, 292, 22],⟨areaIndex (2,3,7),true,(86171/500000)⟩⟩, .regular ⟨.polynomial 35,[13, 56, 15, 308, 22, 289, 279],⟨areaIndex (2,4,8),true,(15677/100000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 5, 288],⟨areaIndex (0,3,5),true,(3981/10000)⟩⟩, .regular ⟨.polynomial 11,[310, 6, 58],⟨areaIndex (0,4,5),true,(175929/500000)⟩⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (0,2,5),true,(175929/500000)⟩⟩, .regular ⟨.polynomial 17,[19],⟨areaIndex (3,4,5),false,(55853/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(55853/200000)⟩, ⟨areaIndex (0,2,5),true,(175929/500000)⟩, ⟨areaIndex (0,4,5),true,(175929/500000)⟩,
   ⟨areaIndex (0,3,5),true,(3981/10000)⟩, ⟨areaIndex (2,4,8),true,(15677/100000)⟩, ⟨areaIndex (2,3,7),true,(86171/500000)⟩,
   ⟨areaIndex (0,3,8),true,(146567/1000000)⟩, ⟨areaIndex (1,5,7),true,(2968/15625)⟩, ⟨areaIndex (1,5,8),true,(3599/15625)⟩,
   ⟨areaIndex (0,5,8),true,(158533/1000000)⟩, ⟨areaIndex (3,5,9),true,(15737/62500)⟩, ⟨areaIndex (2,3,8),true,(46989/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[19],⟨areaIndex (2,3,4),false,(300553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[289, 6, 315, 13, 314, 5, 295],⟨areaIndex (4,7,8),true,(49799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[280, 294, 10, 17, 15, 260],⟨areaIndex (2,5,8),false,(525263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, true⟩,[261, 17, 301, 8, 4, 6],⟨areaIndex (0,5,7),true,(159871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[262, 296, 301, 15, 5, 7],⟨areaIndex (0,5,8),true,(19817/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 294, 301, 303, 24, 9],⟨areaIndex (2,4,7),true,(37899/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(37899/250000)⟩, ⟨areaIndex (0,5,8),true,(19817/125000)⟩, ⟨areaIndex (0,5,7),true,(159871/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(525263/1000000)⟩, ⟨areaIndex (4,7,8),true,(49799/500000)⟩, ⟨areaIndex (2,3,4),false,(300553/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(175929/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(159871/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(19817/125000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,5,7),true,(2968/15625)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(300553/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(699447/1000000)⟩, ⟨areaIndex (2,4,7),true,(37899/250000)⟩, ⟨areaIndex (2,4,8),true,(15677/100000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(55853/200000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(15737/62500)⟩, ⟨areaIndex (4,7,8),true,(49799/500000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppStage0
