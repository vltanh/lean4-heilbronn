module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(600877/1000000)), ((21139/200000),(284091/500000)), ((265321/500000),(881577/1000000)), ((236861/500000),(907/1000)), ((265321/500000),(881577/1000000)), ((259493/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((222001/1000000),(729981/1000000)), ((119863/1000000),(325261/500000)), ((90063/500000),(332991/500000)), ((405187/1000000),(890249/1000000)), ((71/100),(1)), ((119863/1000000),(341089/500000))]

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
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(475325147/500000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,8),false,(345364087309/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(189745294797/250000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(870747995971/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(387405289193/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(29513747/200000000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(129252004029/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(265321/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (475325147/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (345364087309/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (189745294797/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (870747995971/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (387405289193/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (29513747/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (129252004029/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (265321/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 5 0 3 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 7 1 3 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 0 2 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 7 8 2 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,2,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,3,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,5,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation33 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 1 7 2 3 5 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (4,5,7) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 29, 17],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 23, 17],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 33, 46, 37, 15],⟨areaIndex (1,2,5),true,(94463/1000000)⟩⟩, .regular ⟨.polynomial 3,[47, 27, 41, 0, 5],⟨areaIndex (0,2,5),true,(103107/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 21, 35, 26, 5],⟨areaIndex (1,5,8),true,(106459/500000)⟩⟩, .regular ⟨.polynomial 5,[29, 22, 27, 25, 6],⟨areaIndex (4,5,8),true,(47593/500000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 0, 43, 28, 4],⟨areaIndex (0,5,8),true,(51517/500000)⟩⟩, .regular ⟨.polynomial 7,[47, 29, 26, 3, 44, 33, 7],⟨areaIndex (0,3,8),true,(62497/500000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 29, 25, 42, 37, 31, 7],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩, .regular ⟨.polynomial 9,[52, 26, 46, 35, 50, 29, 18],⟨areaIndex (2,4,8),true,(79441/500000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 24, 30, 31, 36, 25, 10],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 11,[53, 50, 2],⟨areaIndex (0,2,3),true,(346373/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(346373/1000000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (2,4,8),true,(79441/500000)⟩,
   ⟨areaIndex (2,3,7),true,(160373/1000000)⟩, ⟨areaIndex (0,3,8),true,(62497/500000)⟩, ⟨areaIndex (0,5,8),true,(51517/500000)⟩,
   ⟨areaIndex (4,5,8),true,(47593/500000)⟩, ⟨areaIndex (1,5,8),true,(106459/500000)⟩, ⟨areaIndex (0,2,5),true,(103107/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(94463/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4, 5, 29],⟨areaIndex (0,3,5),true,(80257/250000)⟩⟩, .regular ⟨.polynomial 13,[50, 6, 7],⟨areaIndex (0,4,5),true,(14561/50000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 42, 3],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 15,[15, 5, 9],⟨areaIndex (2,5,8),false,(627509/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[33, 5, 30],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩, .support 17 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [50, 1] ⟨areaIndex (1,2,5),true,(107861/1000000)⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (0,2,5),true,(14561/50000)⟩⟩, .regular ⟨.polynomial 19,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[32, 11, 59, 62, 57, 10, 39],⟨areaIndex (4,7,8),true,(25009/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[31, 42, 57, 63, 61, 48, 40],⟨areaIndex (3,4,7),true,(100557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[30, 16, 15, 59, 10, 49, 48],⟨areaIndex (2,3,8),true,(1723/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[31, 17, 16, 60, 62, 1, 6],⟨areaIndex (3,7,8),true,(58299/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(58299/500000)⟩, ⟨areaIndex (2,3,8),true,(1723/8000)⟩, ⟨areaIndex (3,4,7),true,(100557/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(25009/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(14561/50000)⟩,
   ⟨areaIndex (1,2,5),true,(107861/1000000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩, ⟨areaIndex (2,5,8),false,(627509/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(56303/200000)⟩, ⟨areaIndex (0,4,5),true,(14561/50000)⟩, ⟨areaIndex (0,3,5),true,(80257/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[28, 45, 52, 58, 56, 51, 43],⟨areaIndex (3,4,7),true,(10377/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[28, 42, 20, 10, 70, 37, 36],⟨areaIndex (0,2,8),false,(376633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[29, 43, 21, 11, 29],⟨areaIndex (1,5,8),false,(76957/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[30, 44, 22, 12, 9, 7],⟨areaIndex (2,5,8),false,(553813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[8, 45, 50, 5, 9, 15],⟨areaIndex (0,5,8),true,(128611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[9, 46, 51, 6, 36, 34],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[10, 47, 52, 7, 65, 33],⟨areaIndex (1,3,8),false,(574523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 48, 53, 8, 11],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[4, 46, 53, 55, 13, 73],⟨areaIndex (0,2,7),true,(19151/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 47, 54, 56, 57, 23],⟨areaIndex (2,4,7),true,(143221/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 10],⟨areaIndex (2,3,5),true,(22389/31250)⟩⟩, .regular ⟨.polynomial 21,[56, 14],⟨areaIndex (2,4,5),true,(349943/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(349943/500000)⟩, ⟨areaIndex (2,3,5),true,(22389/31250)⟩, ⟨areaIndex (2,4,7),true,(143221/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(19151/200000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,3,8),false,(574523/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(671139/1000000)⟩, ⟨areaIndex (0,5,8),true,(128611/1000000)⟩, ⟨areaIndex (2,5,8),false,(553813/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(76957/125000)⟩, ⟨areaIndex (0,2,8),false,(376633/500000)⟩, ⟨areaIndex (3,4,7),true,(10377/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[3, 72, 57],⟨areaIndex (0,2,8),true,(56351/200000)⟩⟩, .regular ⟨.polynomial 23,[29, 8, 54],⟨areaIndex (0,3,5),true,(69321/200000)⟩⟩,
   .regular ⟨.polynomial 24,[68, 66, 14],⟨areaIndex (1,3,8),true,(151299/500000)⟩⟩, .regular ⟨.polynomial 25,[56, 15, 53],⟨areaIndex (3,5,7),true,(151299/500000)⟩⟩,
   .regular ⟨.polynomial 26,[85, 62, 21, 73, 14],⟨areaIndex (1,2,5),true,(14231/100000)⟩⟩, .regular ⟨.polynomial 27,[84, 64, 22, 7, 41],⟨areaIndex (0,2,7),true,(10329/100000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 63, 32, 65, 14],⟨areaIndex (2,4,7),true,(14421/100000)⟩⟩, .regular ⟨.polynomial 29,[24, 60, 5, 65, 23],⟨areaIndex (0,5,8),true,(68239/500000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 61, 75, 66, 24],⟨areaIndex (1,5,8),true,(228071/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 62, 67, 65, 25],⟨areaIndex (4,5,8),true,(10037/100000)⟩⟩,
   .regular ⟨.polynomial 7,[86, 68, 65, 27, 83, 11, 46],⟨areaIndex (0,3,8),true,(147207/1000000)⟩⟩, .regular ⟨.polynomial 8,[78, 68, 64, 81, 8, 70, 20],⟨areaIndex (2,3,7),true,(10287/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(10287/62500)⟩, ⟨areaIndex (0,3,8),true,(147207/1000000)⟩, ⟨areaIndex (4,5,8),true,(10037/100000)⟩,
   ⟨areaIndex (1,5,8),true,(228071/1000000)⟩, ⟨areaIndex (0,5,8),true,(68239/500000)⟩, ⟨areaIndex (2,4,7),true,(14421/100000)⟩,
   ⟨areaIndex (0,2,7),true,(10329/100000)⟩, ⟨areaIndex (1,2,5),true,(14231/100000)⟩, ⟨areaIndex (3,5,7),true,(151299/500000)⟩,
   ⟨areaIndex (1,3,8),true,(151299/500000)⟩, ⟨areaIndex (0,3,5),true,(69321/200000)⟩, ⟨areaIndex (0,2,8),true,(56351/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 9,[91, 65, 85, 13, 11, 68, 57],⟨areaIndex (2,4,8),true,(32309/200000)⟩⟩, .regular ⟨.polynomial 12,[2, 5, 66],⟨areaIndex (0,3,5),true,(75337/200000)⟩⟩,
   .regular ⟨.polynomial 13,[87, 6, 4],⟨areaIndex (0,4,5),true,(41231/125000)⟩⟩, .regular ⟨.polynomial 30,[54, 12, 68],⟨areaIndex (1,5,8),false,(594573/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 31, 66],⟨areaIndex (4,5,7),true,(146703/500000)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [86, 22] ⟨areaIndex (1,2,3),true,(122311/1000000)⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (0,2,5),true,(41231/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[67, 7, 94, 13, 92, 6, 74],⟨areaIndex (4,7,8),true,(627/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[64, 10, 12, 93, 95, 31, 16],⟨areaIndex (3,7,8),true,(7501/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[27, 78, 85, 91, 89, 84, 76],⟨areaIndex (3,4,7),true,(26021/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[61, 75, 13, 19, 103, 70, 69],⟨areaIndex (0,2,8),false,(751247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[62, 76, 14, 20, 5, 24],⟨areaIndex (2,3,8),true,(46087/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(46087/200000)⟩, ⟨areaIndex (0,2,8),false,(751247/1000000)⟩, ⟨areaIndex (3,4,7),true,(26021/250000)⟩,
   ⟨areaIndex (3,7,8),true,(7501/62500)⟩, ⟨areaIndex (4,7,8),true,(627/6250)⟩, ⟨areaIndex (0,2,5),true,(41231/125000)⟩,
   ⟨areaIndex (1,2,3),true,(122311/1000000)⟩, ⟨areaIndex (4,5,7),true,(146703/500000)⟩, ⟨areaIndex (1,5,8),false,(594573/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(41231/125000)⟩, ⟨areaIndex (0,3,5),true,(75337/200000)⟩, ⟨areaIndex (2,4,8),true,(32309/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[63, 77, 15, 21, 19, 40],⟨areaIndex (2,5,8),false,(106253/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[41, 78, 83, 1, 6, 11],⟨areaIndex (0,5,8),true,(37423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[42, 79, 84, 2, 8, 65],⟨areaIndex (1,3,8),false,(285759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[63, 10, 86, 20, 106, 8],⟨areaIndex (0,2,7),true,(6871/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 78, 85, 87, 28, 15],⟨areaIndex (2,4,7),true,(37699/250000)⟩⟩, .regular ⟨.polynomial 20,[86, 8],⟨areaIndex (2,3,5),true,(359933/500000)⟩⟩,
   .regular ⟨.polynomial 21,[87, 10],⟨areaIndex (2,4,5),true,(70017/100000)⟩⟩, .regular ⟨.polynomial 22,[3, 103, 88],⟨areaIndex (0,2,8),true,(4624/15625)⟩⟩,
   .regular ⟨.polynomial 23,[21, 6, 85],⟨areaIndex (0,3,5),true,(389899/1000000)⟩⟩, .regular ⟨.polynomial 24,[99, 97, 12],⟨areaIndex (1,3,8),true,(9563/31250)⟩⟩,
   .regular ⟨.polynomial 25,[87, 13, 84],⟨areaIndex (3,5,7),true,(9563/31250)⟩⟩, .regular ⟨.polynomial 26,[116, 93, 16, 104, 12],⟨areaIndex (1,2,5),true,(78519/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(78519/500000)⟩, ⟨areaIndex (3,5,7),true,(9563/31250)⟩, ⟨areaIndex (1,3,8),true,(9563/31250)⟩,
   ⟨areaIndex (0,3,5),true,(389899/1000000)⟩, ⟨areaIndex (0,2,8),true,(4624/15625)⟩, ⟨areaIndex (2,4,5),true,(70017/100000)⟩,
   ⟨areaIndex (2,3,5),true,(359933/500000)⟩, ⟨areaIndex (2,4,7),true,(37699/250000)⟩, ⟨areaIndex (0,2,7),true,(6871/62500)⟩,
   ⟨areaIndex (1,3,8),false,(285759/500000)⟩, ⟨areaIndex (0,5,8),true,(37423/250000)⟩, ⟨areaIndex (2,5,8),false,(106253/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 27,[115, 95, 17, 7, 72],⟨areaIndex (0,2,7),true,(281/2500)⟩⟩, .regular ⟨.polynomial 28,[6, 94, 24, 96, 12],⟨areaIndex (2,4,7),true,(75423/500000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 91, 5, 96, 54],⟨areaIndex (0,5,8),true,(153757/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 92, 106, 97, 55],⟨areaIndex (1,5,8),true,(229581/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 93, 98, 96, 56],⟨areaIndex (4,5,8),true,(251/2500)⟩⟩, .regular ⟨.polynomial 7,[117, 99, 96, 22, 114, 11, 77],⟨areaIndex (0,3,8),true,(75821/500000)⟩⟩,
   .regular ⟨.polynomial 8,[109, 99, 95, 112, 8, 101, 26],⟨areaIndex (2,3,7),true,(170963/1000000)⟩⟩, .regular ⟨.polynomial 9,[122, 96, 116, 13, 11, 99, 88],⟨areaIndex (2,4,8),true,(32681/200000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 5, 97],⟨areaIndex (0,3,5),true,(398399/1000000)⟩⟩, .regular ⟨.polynomial 13,[118, 6, 4],⟨areaIndex (0,4,5),true,(347157/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[85, 12, 99],⟨areaIndex (1,5,8),false,(118231/200000)⟩⟩, .regular ⟨.polynomial 31,[6, 27, 97],⟨areaIndex (4,5,7),true,(7343/25000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(7343/25000)⟩, ⟨areaIndex (1,5,8),false,(118231/200000)⟩, ⟨areaIndex (0,4,5),true,(347157/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(398399/1000000)⟩, ⟨areaIndex (2,4,8),true,(32681/200000)⟩, ⟨areaIndex (2,3,7),true,(170963/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(75821/500000)⟩, ⟨areaIndex (4,5,8),true,(251/2500)⟩, ⟨areaIndex (1,5,8),true,(229581/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(153757/1000000)⟩, ⟨areaIndex (2,4,7),true,(75423/500000)⟩, ⟨areaIndex (0,2,7),true,(281/2500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 32 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [117, 21] ⟨areaIndex (1,2,3),true,(123131/1000000)⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (0,2,5),true,(347157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[98, 7, 125, 13, 123, 6, 105],⟨areaIndex (4,7,8),true,(100519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[95, 10, 12, 124, 126, 29, 16],⟨areaIndex (3,7,8),true,(15091/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[91, 105, 12, 18, 133, 100, 99],⟨areaIndex (0,2,8),false,(18773/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[92, 106, 13, 19, 4, 23],⟨areaIndex (2,3,8),true,(117021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[93, 107, 14, 20, 18, 70],⟨areaIndex (2,5,8),false,(526751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[71, 108, 113, 1, 5, 10],⟨areaIndex (0,5,8),true,(79073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[72, 109, 114, 2, 7, 95],⟨areaIndex (1,3,8),false,(285717/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[93, 9, 116, 19, 136, 7],⟨areaIndex (0,2,7),true,(5769/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 108, 115, 117, 27, 14],⟨areaIndex (2,4,7),true,(152467/1000000)⟩⟩, .regular ⟨.polynomial 20,[116, 7],⟨areaIndex (2,3,5),true,(360289/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(360289/500000)⟩, ⟨areaIndex (2,4,7),true,(152467/1000000)⟩, ⟨areaIndex (0,2,7),true,(5769/50000)⟩,
   ⟨areaIndex (1,3,8),false,(285717/500000)⟩, ⟨areaIndex (0,5,8),true,(79073/500000)⟩, ⟨areaIndex (2,5,8),false,(526751/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(117021/500000)⟩, ⟨areaIndex (0,2,8),false,(18773/25000)⟩, ⟨areaIndex (3,7,8),true,(15091/125000)⟩,
   ⟨areaIndex (4,7,8),true,(100519/1000000)⟩, ⟨areaIndex (0,2,5),true,(347157/1000000)⟩, ⟨areaIndex (1,2,3),true,(123131/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[117, 9],⟨areaIndex (2,4,5),true,(700369/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 133, 118],⟨areaIndex (0,2,8),true,(15069/50000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 6, 115],⟨areaIndex (0,3,5),true,(100697/250000)⟩⟩, .regular ⟨.polynomial 24,[129, 127, 11],⟨areaIndex (1,3,8),true,(38341/125000)⟩⟩,
   .regular ⟨.polynomial 25,[117, 12, 114],⟨areaIndex (3,5,7),true,(38341/125000)⟩⟩, .regular ⟨.polynomial 26,[146, 123, 15, 134, 12],⟨areaIndex (1,2,5),true,(163537/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[145, 125, 16, 7, 102],⟨areaIndex (0,2,7),true,(116019/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 124, 23, 126, 12],⟨areaIndex (2,4,7),true,(76251/500000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 121, 5, 126, 84],⟨areaIndex (0,5,8),true,(19937/125000)⟩⟩, .regular ⟨.polynomial 4,[3, 122, 136, 127, 85],⟨areaIndex (1,5,8),true,(28781/125000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 123, 128, 126, 86],⟨areaIndex (4,5,8),true,(5021/50000)⟩⟩, .regular ⟨.polynomial 7,[147, 129, 126, 21, 144, 11, 107],⟨areaIndex (0,3,8),true,(153543/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(153543/1000000)⟩, ⟨areaIndex (4,5,8),true,(5021/50000)⟩, ⟨areaIndex (1,5,8),true,(28781/125000)⟩,
   ⟨areaIndex (0,5,8),true,(19937/125000)⟩, ⟨areaIndex (2,4,7),true,(76251/500000)⟩, ⟨areaIndex (0,2,7),true,(116019/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(163537/1000000)⟩, ⟨areaIndex (3,5,7),true,(38341/125000)⟩, ⟨areaIndex (1,3,8),true,(38341/125000)⟩,
   ⟨areaIndex (0,3,5),true,(100697/250000)⟩, ⟨areaIndex (0,2,8),true,(15069/50000)⟩, ⟨areaIndex (2,4,5),true,(700369/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 8,[139, 129, 125, 142, 8, 131, 25],⟨areaIndex (2,3,7),true,(5377/31250)⟩⟩, .regular ⟨.polynomial 9,[152, 126, 146, 13, 11, 129, 118],⟨areaIndex (2,4,8),true,(20507/125000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 5, 127],⟨areaIndex (0,3,5),true,(406039/1000000)⟩⟩, .regular ⟨.polynomial 13,[148, 6, 4],⟨areaIndex (0,4,5),true,(88229/250000)⟩⟩,
   .regular ⟨.polynomial 30,[115, 12, 129],⟨areaIndex (1,5,8),false,(590443/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 26, 127],⟨areaIndex (4,5,7),true,(293939/1000000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [147, 21] ⟨areaIndex (1,2,3),true,(61577/500000)⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (0,2,5),true,(88229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[128, 7, 155, 13, 153, 6, 135],⟨areaIndex (4,7,8),true,(100589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[125, 10, 12, 154, 156, 59, 16],⟨areaIndex (3,7,8),true,(24179/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[121, 135, 12, 18, 163, 130, 129],⟨areaIndex (0,2,8),false,(750851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[122, 136, 13, 19, 4, 23],⟨areaIndex (2,3,8),true,(117391/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(117391/500000)⟩, ⟨areaIndex (0,2,8),false,(750851/1000000)⟩, ⟨areaIndex (3,7,8),true,(24179/200000)⟩,
   ⟨areaIndex (4,7,8),true,(100589/1000000)⟩, ⟨areaIndex (0,2,5),true,(88229/250000)⟩, ⟨areaIndex (1,2,3),true,(61577/500000)⟩,
   ⟨areaIndex (4,5,7),true,(293939/1000000)⟩, ⟨areaIndex (1,5,8),false,(590443/1000000)⟩, ⟨areaIndex (0,4,5),true,(88229/250000)⟩,
   ⟨areaIndex (0,3,5),true,(406039/1000000)⟩, ⟨areaIndex (2,4,8),true,(20507/125000)⟩, ⟨areaIndex (2,3,7),true,(5377/31250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[123, 137, 14, 20, 18, 100],⟨areaIndex (2,5,8),false,(32843/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[101, 138, 143, 1, 5, 10],⟨areaIndex (0,5,8),true,(161087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[102, 139, 144, 2, 7, 125],⟨areaIndex (1,3,8),false,(571431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[123, 9, 146, 19, 166, 7],⟨areaIndex (0,2,7),true,(117029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 138, 145, 147, 27, 14],⟨areaIndex (2,4,7),true,(19123/125000)⟩⟩, .regular ⟨.polynomial 20,[146, 7],⟨areaIndex (2,3,5),true,(144149/200000)⟩⟩,
   .regular ⟨.polynomial 21,[147, 9],⟨areaIndex (2,4,5),true,(700439/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 163, 148],⟨areaIndex (0,2,8),true,(303029/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 6, 145],⟨areaIndex (0,3,5),true,(40763/100000)⟩⟩, .regular ⟨.polynomial 24,[159, 157, 11],⟨areaIndex (1,3,8),true,(61379/200000)⟩⟩,
   .regular ⟨.polynomial 25,[147, 12, 144],⟨areaIndex (3,5,7),true,(61379/200000)⟩⟩, .regular ⟨.polynomial 26,[176, 153, 15, 164, 12],⟨areaIndex (1,2,5),true,(41423/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(41423/250000)⟩, ⟨areaIndex (3,5,7),true,(61379/200000)⟩, ⟨areaIndex (1,3,8),true,(61379/200000)⟩,
   ⟨areaIndex (0,3,5),true,(40763/100000)⟩, ⟨areaIndex (0,2,8),true,(303029/1000000)⟩, ⟨areaIndex (2,4,5),true,(700439/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(144149/200000)⟩, ⟨areaIndex (2,4,7),true,(19123/125000)⟩, ⟨areaIndex (0,2,7),true,(117029/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(571431/1000000)⟩, ⟨areaIndex (0,5,8),true,(161087/1000000)⟩, ⟨areaIndex (2,5,8),false,(32843/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[175, 155, 16, 7, 132],⟨areaIndex (0,2,7),true,(117221/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 154, 23, 156, 12],⟨areaIndex (2,4,7),true,(38249/250000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 151, 4, 8, 137],⟨areaIndex (2,3,8),true,(46991/200000)⟩⟩, .regular ⟨.polynomial 29,[19, 152, 6, 157, 115],⟨areaIndex (0,5,8),true,(20197/125000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 153, 167, 158, 116],⟨areaIndex (1,5,8),true,(57617/250000)⟩⟩, .regular ⟨.polynomial 5,[10, 154, 159, 157, 117],⟨areaIndex (4,5,8),true,(100427/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[178, 160, 157, 22, 175, 12, 138],⟨areaIndex (0,3,8),true,(19271/125000)⟩⟩, .regular ⟨.polynomial 8,[170, 160, 156, 173, 9, 162, 26],⟨areaIndex (2,3,7),true,(86149/500000)⟩⟩,
   .regular ⟨.polynomial 9,[183, 157, 177, 14, 12, 160, 149],⟨areaIndex (2,4,8),true,(164247/1000000)⟩⟩, .regular ⟨.polynomial 12,[2, 5, 158],⟨areaIndex (0,3,5),true,(51093/125000)⟩⟩,
   .regular ⟨.polynomial 13,[179, 6, 4],⟨areaIndex (0,4,5),true,(355003/1000000)⟩⟩, .regular ⟨.polynomial 30,[146, 13, 160],⟨areaIndex (1,5,8),false,(147569/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(147569/250000)⟩, ⟨areaIndex (0,4,5),true,(355003/1000000)⟩, ⟨areaIndex (0,3,5),true,(51093/125000)⟩,
   ⟨areaIndex (2,4,8),true,(164247/1000000)⟩, ⟨areaIndex (2,3,7),true,(86149/500000)⟩, ⟨areaIndex (0,3,8),true,(19271/125000)⟩,
   ⟨areaIndex (4,5,8),true,(100427/1000000)⟩, ⟨areaIndex (1,5,8),true,(57617/250000)⟩, ⟨areaIndex (0,5,8),true,(20197/125000)⟩,
   ⟨areaIndex (2,3,8),true,(46991/200000)⟩, ⟨areaIndex (2,4,7),true,(38249/250000)⟩, ⟨areaIndex (0,2,7),true,(117221/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 31,[6, 27, 158],⟨areaIndex (4,5,7),true,(4594/15625)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [178, 22] ⟨areaIndex (1,2,3),true,(24631/200000)⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (0,2,5),true,(355003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[159, 7, 186, 14, 184, 6, 166],⟨areaIndex (4,7,8),true,(100609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[156, 10, 12, 185, 187, 90, 17],⟨areaIndex (3,7,8),true,(24189/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[152, 166, 12, 19, 194, 161, 160],⟨areaIndex (0,2,8),false,(150167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[153, 167, 13, 20, 18, 130],⟨areaIndex (2,5,8),false,(525133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[131, 168, 173, 16, 4, 9],⟨areaIndex (0,5,8),true,(162133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[152, 7, 175, 18, 195, 5],⟨areaIndex (0,2,7),true,(29397/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 167, 174, 176, 26, 12],⟨areaIndex (2,4,7),true,(76567/500000)⟩⟩,
   .regular ⟨.polynomial 20,[175, 5],⟨areaIndex (2,3,5),true,(144159/200000)⟩⟩, .regular ⟨.polynomial 21,[176, 7],⟨areaIndex (2,4,5),true,(700459/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(700459/1000000)⟩, ⟨areaIndex (2,3,5),true,(144159/200000)⟩, ⟨areaIndex (2,4,7),true,(76567/500000)⟩,
   ⟨areaIndex (0,2,7),true,(29397/250000)⟩, ⟨areaIndex (0,5,8),true,(162133/1000000)⟩, ⟨areaIndex (2,5,8),false,(525133/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(150167/200000)⟩, ⟨areaIndex (3,7,8),true,(24189/200000)⟩, ⟨areaIndex (4,7,8),true,(100609/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(355003/1000000)⟩, ⟨areaIndex (1,2,3),true,(24631/200000)⟩, ⟨areaIndex (4,5,7),true,(4594/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[3, 192, 177],⟨areaIndex (0,2,8),true,(75897/250000)⟩⟩, .regular ⟨.polynomial 23,[18, 5, 174],⟨areaIndex (0,3,5),true,(409301/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[188, 186, 9],⟨areaIndex (1,3,8),true,(61389/200000)⟩⟩, .regular ⟨.polynomial 25,[176, 10, 173],⟨areaIndex (3,5,7),true,(61389/200000)⟩⟩,
   .regular ⟨.polynomial 26,[205, 182, 13, 193, 10],⟨areaIndex (1,2,5),true,(166471/1000000)⟩⟩, .regular ⟨.polynomial 27,[204, 184, 14, 7, 161],⟨areaIndex (0,2,7),true,(29411/250000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 183, 21, 185, 11],⟨areaIndex (2,4,7),true,(153137/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 180, 4, 8, 166],⟨areaIndex (2,3,8),true,(235007/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 181, 6, 186, 144],⟨areaIndex (0,5,8),true,(2536/15625)⟩⟩, .regular ⟨.polynomial 4,[4, 182, 196, 187, 145],⟨areaIndex (1,5,8),true,(57637/250000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 183, 188, 186, 146],⟨areaIndex (4,5,8),true,(100429/1000000)⟩⟩, .regular ⟨.polynomial 7,[207, 189, 186, 20, 204, 12, 167],⟨areaIndex (0,3,8),true,(77197/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(77197/500000)⟩, ⟨areaIndex (4,5,8),true,(100429/1000000)⟩, ⟨areaIndex (1,5,8),true,(57637/250000)⟩,
   ⟨areaIndex (0,5,8),true,(2536/15625)⟩, ⟨areaIndex (2,3,8),true,(235007/1000000)⟩, ⟨areaIndex (2,4,7),true,(153137/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(29411/250000)⟩, ⟨areaIndex (1,2,5),true,(166471/1000000)⟩, ⟨areaIndex (3,5,7),true,(61389/200000)⟩,
   ⟨areaIndex (1,3,8),true,(61389/200000)⟩, ⟨areaIndex (0,3,5),true,(409301/1000000)⟩, ⟨areaIndex (0,2,8),true,(75897/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 8,[199, 189, 185, 202, 9, 191, 24],⟨areaIndex (2,3,7),true,(86177/500000)⟩⟩, .regular ⟨.polynomial 9,[212, 186, 206, 14, 12, 189, 178],⟨areaIndex (2,4,8),true,(20539/125000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 5, 187],⟨areaIndex (0,3,5),true,(204849/500000)⟩⟩, .regular ⟨.polynomial 13,[208, 6, 4],⟨areaIndex (0,4,5),true,(355733/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[175, 13, 189],⟨areaIndex (1,5,8),false,(295113/500000)⟩⟩, .regular ⟨.polynomial 31,[6, 25, 187],⟨areaIndex (4,5,7),true,(147019/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (0,2,5),true,(355733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[187, 6, 214, 13, 212, 5, 194],⟨areaIndex (4,7,8),true,(12577/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[184, 9, 11, 213, 215, 118, 16],⟨areaIndex (3,7,8),true,(120961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[180, 194, 11, 18, 222, 189, 188],⟨areaIndex (0,2,8),false,(750831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[181, 195, 12, 19, 17, 158],⟨areaIndex (2,5,8),false,(262507/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[159, 196, 201, 15, 4, 8],⟨areaIndex (0,5,8),true,(162501/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(162501/1000000)⟩, ⟨areaIndex (2,5,8),false,(262507/500000)⟩, ⟨areaIndex (0,2,8),false,(750831/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(120961/1000000)⟩, ⟨areaIndex (4,7,8),true,(12577/125000)⟩, ⟨areaIndex (0,2,5),true,(355733/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(147019/500000)⟩, ⟨areaIndex (1,5,8),false,(295113/500000)⟩, ⟨areaIndex (0,4,5),true,(355733/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(204849/500000)⟩, ⟨areaIndex (2,4,8),true,(20539/125000)⟩, ⟨areaIndex (2,3,7),true,(86177/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[180, 6, 203, 17, 223, 5],⟨areaIndex (0,2,7),true,(29443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 195, 202, 204, 25, 11],⟨areaIndex (2,4,7),true,(153183/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[203, 5],⟨areaIndex (2,3,5),true,(720811/1000000)⟩⟩, .regular ⟨.polynomial 21,[204, 7],⟨areaIndex (2,4,5),true,(350233/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 220, 205],⟨areaIndex (0,2,8),true,(75943/250000)⟩⟩, .regular ⟨.polynomial 23,[17, 5, 202],⟨areaIndex (0,3,5),true,(81979/200000)⟩⟩,
   .regular ⟨.polynomial 24,[216, 214, 9],⟨areaIndex (1,3,8),true,(306961/1000000)⟩⟩, .regular ⟨.polynomial 25,[204, 10, 201],⟨areaIndex (3,5,7),true,(306961/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[233, 210, 13, 221, 10],⟨areaIndex (1,2,5),true,(166743/1000000)⟩⟩, .regular ⟨.polynomial 27,[232, 212, 14, 7, 189],⟨areaIndex (0,2,7),true,(117791/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 211, 20, 213, 11],⟨areaIndex (2,4,7),true,(30637/200000)⟩⟩, .regular ⟨.polynomial 33,[45, 208, 4, 8, 194],⟨areaIndex (2,3,8),true,(14689/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(14689/62500)⟩, ⟨areaIndex (2,4,7),true,(30637/200000)⟩, ⟨areaIndex (0,2,7),true,(117791/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(166743/1000000)⟩, ⟨areaIndex (3,5,7),true,(306961/1000000)⟩, ⟨areaIndex (1,3,8),true,(306961/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(81979/200000)⟩, ⟨areaIndex (0,2,8),true,(75943/250000)⟩, ⟨areaIndex (2,4,5),true,(350233/500000)⟩,
   ⟨areaIndex (2,3,5),true,(720811/1000000)⟩, ⟨areaIndex (2,4,7),true,(153183/1000000)⟩, ⟨areaIndex (0,2,7),true,(29443/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 29,[17, 209, 6, 214, 172],⟨areaIndex (0,5,8),true,(81281/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 210, 224, 215, 173],⟨areaIndex (1,5,8),true,(14411/62500)⟩⟩,
   .regular ⟨.polynomial 5,[10, 211, 216, 214, 174],⟨areaIndex (4,5,8),true,(10043/100000)⟩⟩, .regular ⟨.polynomial 7,[235, 217, 214, 20, 232, 12, 195],⟨areaIndex (0,3,8),true,(154473/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[227, 217, 213, 230, 9, 219, 23],⟨areaIndex (2,3,7),true,(172371/1000000)⟩⟩, .regular ⟨.polynomial 9,[240, 214, 234, 14, 12, 217, 206],⟨areaIndex (2,4,8),true,(164333/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 5, 215],⟨areaIndex (0,3,5),true,(82007/200000)⟩⟩, .regular ⟨.polynomial 13,[236, 6, 4],⟨areaIndex (0,4,5),true,(44499/125000)⟩⟩,
   .regular ⟨.polynomial 30,[203, 13, 217],⟨areaIndex (1,5,8),false,(59021/100000)⟩⟩, .regular ⟨.polynomial 31,[6, 25, 215],⟨areaIndex (4,5,7),true,(147023/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (0,2,5),true,(44499/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[215, 6, 242, 13, 240, 5, 222],⟨areaIndex (4,7,8),true,(50309/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(50309/500000)⟩, ⟨areaIndex (0,2,5),true,(44499/125000)⟩, ⟨areaIndex (4,5,7),true,(147023/500000)⟩,
   ⟨areaIndex (1,5,8),false,(59021/100000)⟩, ⟨areaIndex (0,4,5),true,(44499/125000)⟩, ⟨areaIndex (0,3,5),true,(82007/200000)⟩,
   ⟨areaIndex (2,4,8),true,(164333/1000000)⟩, ⟨areaIndex (2,3,7),true,(172371/1000000)⟩, ⟨areaIndex (0,3,8),true,(154473/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(10043/100000)⟩, ⟨areaIndex (1,5,8),true,(14411/62500)⟩, ⟨areaIndex (0,5,8),true,(81281/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[212, 9, 11, 241, 243, 146, 16],⟨areaIndex (3,7,8),true,(120967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[208, 222, 11, 18, 250, 217, 216],⟨areaIndex (0,2,8),false,(750829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[209, 223, 12, 19, 17, 186],⟨areaIndex (2,5,8),false,(262487/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[187, 224, 229, 15, 4, 8],⟨areaIndex (0,5,8),true,(162631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[208, 6, 231, 17, 251, 5],⟨areaIndex (0,2,7),true,(29459/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 223, 230, 232, 25, 11],⟨areaIndex (2,4,7),true,(383/2500)⟩⟩,
   .regular ⟨.polynomial 20,[231, 5],⟨areaIndex (2,3,5),true,(720817/1000000)⟩⟩, .regular ⟨.polynomial 21,[232, 7],⟨areaIndex (2,4,5),true,(175117/250000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 248, 233],⟨areaIndex (0,2,8),true,(75959/250000)⟩⟩, .regular ⟨.polynomial 23,[17, 5, 230],⟨areaIndex (0,3,5),true,(51263/125000)⟩⟩,
   .regular ⟨.polynomial 24,[244, 242, 9],⟨areaIndex (1,3,8),true,(306967/1000000)⟩⟩, .regular ⟨.polynomial 25,[232, 10, 229],⟨areaIndex (3,5,7),true,(306967/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(306967/1000000)⟩, ⟨areaIndex (1,3,8),true,(306967/1000000)⟩, ⟨areaIndex (0,3,5),true,(51263/125000)⟩,
   ⟨areaIndex (0,2,8),true,(75959/250000)⟩, ⟨areaIndex (2,4,5),true,(175117/250000)⟩, ⟨areaIndex (2,3,5),true,(720817/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(383/2500)⟩, ⟨areaIndex (0,2,7),true,(29459/250000)⟩, ⟨areaIndex (0,5,8),true,(162631/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(262487/500000)⟩, ⟨areaIndex (0,2,8),false,(750829/1000000)⟩, ⟨areaIndex (3,7,8),true,(120967/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[261, 238, 13, 249, 10],⟨areaIndex (1,2,5),true,(4171/25000)⟩⟩, .regular ⟨.polynomial 27,[260, 240, 14, 7, 217],⟨areaIndex (0,2,7),true,(117843/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[72, 235, 3, 7, 221],⟨areaIndex (2,3,8),true,(23503/100000)⟩⟩, .regular ⟨.polynomial 29,[16, 236, 5, 241, 199],⟨areaIndex (0,5,8),true,(162653/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 237, 251, 242, 200],⟨areaIndex (1,5,8),true,(115293/500000)⟩⟩, .regular ⟨.polynomial 34,[10, 249, 238, 255, 243, 251, 189],⟨areaIndex (1,5,7),true,(94983/500000)⟩⟩,
   .regular ⟨.polynomial 7,[262, 244, 241, 19, 259, 11, 222],⟨areaIndex (0,3,8),true,(154501/1000000)⟩⟩, .regular ⟨.polynomial 8,[254, 244, 240, 257, 8, 246, 22],⟨areaIndex (2,3,7),true,(172377/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[267, 241, 261, 13, 11, 244, 233],⟨areaIndex (2,4,8),true,(8217/50000)⟩⟩, .regular ⟨.polynomial 12,[2, 5, 242],⟨areaIndex (0,3,5),true,(205077/500000)⟩⟩,
   .regular ⟨.polynomial 13,[263, 6, 31],⟨areaIndex (0,4,5),true,(356083/1000000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (0,2,5),true,(356083/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(356083/1000000)⟩, ⟨areaIndex (0,4,5),true,(356083/1000000)⟩, ⟨areaIndex (0,3,5),true,(205077/500000)⟩,
   ⟨areaIndex (2,4,8),true,(8217/50000)⟩, ⟨areaIndex (2,3,7),true,(172377/1000000)⟩, ⟨areaIndex (0,3,8),true,(154501/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(94983/500000)⟩, ⟨areaIndex (1,5,8),true,(115293/500000)⟩, ⟨areaIndex (0,5,8),true,(162653/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(23503/100000)⟩, ⟨areaIndex (0,2,7),true,(117843/1000000)⟩, ⟨areaIndex (1,2,5),true,(4171/25000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[240, 4, 267, 10, 265, 3, 247],⟨areaIndex (4,7,8),true,(100619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[237, 34, 9, 266, 268, 171, 13],⟨areaIndex (3,7,8),true,(120969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[233, 247, 9, 15, 13, 210],⟨areaIndex (2,5,8),false,(524959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[211, 248, 253, 12, 3, 5],⟨areaIndex (0,5,8),true,(162677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 246, 253, 255, 20, 7],⟨areaIndex (2,4,7),true,(76603/500000)⟩⟩, .regular ⟨.polynomial 20,[254, 3],⟨areaIndex (2,3,5),true,(720819/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[255, 5],⟨areaIndex (2,4,5),true,(700469/1000000)⟩⟩, .regular ⟨.polynomial 23,[12, 3, 252],⟨areaIndex (0,3,5),true,(205089/500000)⟩⟩,
   .regular ⟨.polynomial 24,[266, 264, 6],⟨areaIndex (1,3,8),true,(306969/1000000)⟩⟩, .regular ⟨.polynomial 25,[254, 7, 251],⟨areaIndex (3,5,7),true,(306969/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[43, 9, 252],⟨areaIndex (4,5,7),true,(294049/1000000)⟩⟩, .regular ⟨.polynomial 26,[284, 261, 11, 272, 33],⟨areaIndex (1,2,5),true,(83437/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(83437/500000)⟩, ⟨areaIndex (4,5,7),true,(294049/1000000)⟩, ⟨areaIndex (3,5,7),true,(306969/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(306969/1000000)⟩, ⟨areaIndex (0,3,5),true,(205089/500000)⟩, ⟨areaIndex (2,4,5),true,(700469/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(720819/1000000)⟩, ⟨areaIndex (2,4,7),true,(76603/500000)⟩, ⟨areaIndex (0,5,8),true,(162677/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(524959/1000000)⟩, ⟨areaIndex (3,7,8),true,(120969/1000000)⟩, ⟨areaIndex (4,7,8),true,(100619/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 33,[94, 257, 3, 6, 243],⟨areaIndex (2,3,8),true,(29379/125000)⟩⟩, .regular ⟨.polynomial 29,[13, 258, 5, 263, 221],⟨areaIndex (0,5,8),true,(32537/200000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 259, 273, 264, 222],⟨areaIndex (1,5,8),true,(23059/100000)⟩⟩, .regular ⟨.polynomial 7,[283, 265, 262, 15, 280, 9, 243],⟨areaIndex (0,3,8),true,(15451/100000)⟩⟩,
   .regular ⟨.polynomial 12,[0, 2, 261],⟨areaIndex (0,3,5),true,(82039/200000)⟩⟩, .regular ⟨.polynomial 13,[282, 3, 50],⟨areaIndex (0,4,5),true,(71223/200000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (0,2,5),true,(71223/200000)⟩⟩, .regular ⟨.polynomial 36,[12],⟨areaIndex (2,3,4),false,(299531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[256, 53, 6, 285, 287, 190, 10],⟨areaIndex (3,7,8),true,(12097/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[252, 266, 6, 12, 294, 261, 260],⟨areaIndex (0,2,8),false,(187707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[230, 267, 272, 9, 3, 5],⟨areaIndex (0,5,8),true,(162693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[251, 12, 274, 18, 294, 4],⟨areaIndex (0,2,7),true,(58933/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(58933/500000)⟩, ⟨areaIndex (0,5,8),true,(162693/1000000)⟩, ⟨areaIndex (0,2,8),false,(187707/250000)⟩,
   ⟨areaIndex (3,7,8),true,(12097/100000)⟩, ⟨areaIndex (2,3,4),false,(299531/1000000)⟩, ⟨areaIndex (0,2,5),true,(71223/200000)⟩,
   ⟨areaIndex (0,4,5),true,(71223/200000)⟩, ⟨areaIndex (0,3,5),true,(82039/200000)⟩, ⟨areaIndex (0,3,8),true,(15451/100000)⟩,
   ⟨areaIndex (1,5,8),true,(23059/100000)⟩, ⟨areaIndex (0,5,8),true,(32537/200000)⟩, ⟨areaIndex (2,3,8),true,(29379/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[273, 3],⟨areaIndex (2,3,5),true,(36041/50000)⟩⟩, .regular ⟨.polynomial 22,[1, 289, 274],⟨areaIndex (0,2,8),true,(151933/500000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 3, 271],⟨areaIndex (0,3,5),true,(410203/1000000)⟩⟩, .regular ⟨.polynomial 24,[285, 283, 6],⟨areaIndex (1,3,8),true,(30697/100000)⟩⟩,
   .regular ⟨.polynomial 26,[301, 278, 9, 289, 6],⟨areaIndex (1,2,5),true,(83443/500000)⟩⟩, .regular ⟨.polynomial 33,[111, 274, 1, 4, 260],⟨areaIndex (2,3,8),true,(235033/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 276, 283, 278, 10],⟨areaIndex (3,5,9),true,(252679/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 276, 4, 281, 239],⟨areaIndex (0,5,8),true,(20337/125000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 277, 291, 282, 240],⟨areaIndex (1,5,8),true,(230591/1000000)⟩⟩, .regular ⟨.polynomial 7,[301, 283, 280, 14, 298, 8, 261],⟨areaIndex (0,3,8),true,(77257/500000)⟩⟩,
   .regular ⟨.polynomial 9,[305, 279, 299, 9, 8, 282, 271],⟨areaIndex (2,4,8),true,(20543/125000)⟩⟩, .regular ⟨.polynomial 12,[1, 3, 280],⟨areaIndex (0,3,5),true,(41021/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(41021/100000)⟩, ⟨areaIndex (2,4,8),true,(20543/125000)⟩, ⟨areaIndex (0,3,8),true,(77257/500000)⟩,
   ⟨areaIndex (1,5,8),true,(230591/1000000)⟩, ⟨areaIndex (0,5,8),true,(20337/125000)⟩, ⟨areaIndex (3,5,9),true,(252679/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(235033/1000000)⟩, ⟨areaIndex (1,2,5),true,(83443/500000)⟩, ⟨areaIndex (1,3,8),true,(30697/100000)⟩,
   ⟨areaIndex (0,3,5),true,(410203/1000000)⟩, ⟨areaIndex (0,2,8),true,(151933/500000)⟩, ⟨areaIndex (2,3,5),true,(36041/50000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 13,[301, 4, 69],⟨areaIndex (0,4,5),true,(178063/500000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (0,2,5),true,(178063/500000)⟩⟩,
   .regular ⟨.polynomial 19,[13],⟨areaIndex (3,4,5),false,(13959/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[270, 284, 6, 11, 10, 247],⟨areaIndex (2,5,8),false,(65619/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[248, 285, 290, 10, 2, 4],⟨areaIndex (0,5,8),true,(162699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 283, 290, 292, 34, 6],⟨areaIndex (2,4,7),true,(153209/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(153209/1000000)⟩, ⟨areaIndex (0,5,8),true,(162699/1000000)⟩, ⟨areaIndex (2,5,8),false,(65619/125000)⟩,
   ⟨areaIndex (3,4,5),false,(13959/50000)⟩, ⟨areaIndex (0,2,5),true,(178063/500000)⟩, ⟨areaIndex (0,4,5),true,(178063/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(178063/500000)⟩, ⟨areaIndex (0,3,5),true,(41021/100000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(162699/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,5,7),true,(94983/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(36041/50000)⟩,
   ⟨areaIndex (2,4,5),true,(700469/1000000)⟩, ⟨areaIndex (2,4,7),true,(153209/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(13959/50000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(252679/1000000)⟩]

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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppStage1
