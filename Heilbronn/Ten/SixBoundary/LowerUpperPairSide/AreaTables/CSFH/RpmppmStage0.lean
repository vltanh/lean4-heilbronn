module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(907/1000)), ((119863/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,8),false,(75584938217/100000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (75584938217/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .affine (2,4,5,8)

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .affine (3,4,5,8)

def clause4 : Clause := [(relation4.index facts true).getD []]

def terms5 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause5 : Clause := [(terms5.index facts).getD []]

theorem clause5_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause5).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms6 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms7 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation8 : Relation := .fan (0,3,4) 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .fan (0,3,5) 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (2,8,9) 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .fan (3,4,5) 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 8 0 3 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 2 3 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation23 : Relation := .fan (0,4,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 7 2 3 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   clause5_holds S hs,
   clause6_holds S hs,
   clause7_holds S hs,
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 22, 13],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[29, 14, 25, 18, 2],⟨areaIndex (2,5,8),true,(176747/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[28, 15, 24, 19, 1],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 1, 16],⟨areaIndex (2,4,8),false,(61183/100000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 21, 17],⟨areaIndex (3,4,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 5,[43],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 6,[1],⟨areaIndex (2,3,5),false,(712163/1000000)⟩⟩, .regular ⟨.polynomial 7,[31],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[14, 24, 42, 47, 49, 33, 28],⟨areaIndex (2,7,9),true,(23177/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[14, 22, 44, 45, 13, 12],⟨areaIndex (0,8,9),false,(154929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 20, 43, 44, 50, 7, 29],⟨areaIndex (3,4,7),true,(116391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[13, 24, 9, 33, 40, 6],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(51793/500000)⟩, ⟨areaIndex (3,4,7),true,(116391/1000000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩,
   ⟨areaIndex (2,7,9),true,(23177/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(712163/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(287837/1000000)⟩, ⟨areaIndex (2,4,8),false,(61183/100000)⟩,
   ⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (2,5,8),true,(176747/1000000)⟩, ⟨areaIndex (2,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[8, 24, 33, 35, 6, 50, 47],⟨areaIndex (0,5,7),true,(29909/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[14, 26, 30, 1, 56, 55, 7],⟨areaIndex (0,2,8),true,(246501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,3, true⟩,[15, 27, 31, 2, 22, 21],⟨areaIndex (0,3,8),false,(183751/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[16, 28, 32, 3, 7, 8],⟨areaIndex (2,3,8),false,(106817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[17, 29, 33, 4, 45, 18],⟨areaIndex (2,4,8),false,(581961/1000000)⟩⟩, .regular ⟨.polynomial 8,[56, 54, 6],⟨areaIndex (0,3,4),true,(302391/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[57, 5, 36],⟨areaIndex (0,3,5),true,(67109/200000)⟩⟩, .regular ⟨.polynomial 10,[40, 10, 29],⟨areaIndex (2,8,9),true,(60377/200000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 37, 33],⟨areaIndex (3,4,5),true,(144793/500000)⟩⟩, .regular ⟨.polynomial 12,[65, 45, 15, 52, 30],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 13,[54, 46, 0, 51, 15],⟨areaIndex (1,2,4),true,(6731/62500)⟩⟩, .regular ⟨.polynomial 14,[47, 44, 46, 21, 6],⟨areaIndex (2,5,7),true,(139149/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(139149/1000000)⟩, ⟨areaIndex (1,2,4),true,(6731/62500)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩,
   ⟨areaIndex (3,4,5),true,(144793/500000)⟩, ⟨areaIndex (2,8,9),true,(60377/200000)⟩, ⟨areaIndex (0,3,5),true,(67109/200000)⟩,
   ⟨areaIndex (0,3,4),true,(302391/1000000)⟩, ⟨areaIndex (2,4,8),false,(581961/1000000)⟩, ⟨areaIndex (2,3,8),false,(106817/200000)⟩,
   ⟨areaIndex (0,3,8),false,(183751/250000)⟩, ⟨areaIndex (0,2,8),true,(246501/1000000)⟩, ⟨areaIndex (0,5,7),true,(29909/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 15,[67, 43, 6, 49, 16],⟨areaIndex (0,3,9),true,(161809/1000000)⟩⟩, .regular ⟨.polynomial 16,[53, 44, 50, 4, 17],⟨areaIndex (3,5,9),true,(6701/31250)⟩⟩,
   .regular ⟨.polynomial 17,[55, 39, 48, 5, 28],⟨areaIndex (3,4,8),true,(5207/50000)⟩⟩, .regular ⟨.polynomial 18,[8, 40, 65, 44, 28],⟨areaIndex (0,5,8),true,(48929/500000)⟩⟩,
   .regular ⟨.polynomial 19,[67, 8, 43, 14, 3, 49, 12],⟨areaIndex (0,7,9),true,(24733/200000)⟩⟩, .regular ⟨.polynomial 20,[72, 40, 10, 50, 23, 45, 22],⟨areaIndex (0,7,8),true,(110289/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[66, 2, 43],⟨areaIndex (0,4,5),true,(141929/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 48, 44],⟨areaIndex (3,4,5),true,(14507/50000)⟩⟩,
   .support 22 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [12, 15] ⟨areaIndex (2,4,9),true,(130149/1000000)⟩, .regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(141929/500000)⟩⟩,
   .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(35493/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[20, 51, 5, 74, 76, 60, 15],⟨areaIndex (2,7,9),true,(11943/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(11943/100000)⟩, ⟨areaIndex (2,3,5),false,(35493/50000)⟩, ⟨areaIndex (0,2,5),true,(141929/500000)⟩,
   ⟨areaIndex (2,4,9),true,(130149/1000000)⟩, ⟨areaIndex (3,4,5),true,(14507/50000)⟩, ⟨areaIndex (0,4,5),true,(141929/500000)⟩,
   ⟨areaIndex (0,7,8),true,(110289/1000000)⟩, ⟨areaIndex (0,7,9),true,(24733/200000)⟩, ⟨areaIndex (0,5,8),true,(48929/500000)⟩,
   ⟨areaIndex (3,4,8),true,(5207/50000)⟩, ⟨areaIndex (3,5,9),true,(6701/31250)⟩, ⟨areaIndex (0,3,9),true,(161809/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[26, 46, 7, 6, 18, 9, 55],⟨areaIndex (3,4,7),true,(29979/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[21, 53, 58, 64, 3, 18, 9],⟨areaIndex (0,5,7),true,(85817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[40, 52, 14, 61, 63, 57, 12],⟨areaIndex (3,7,9),true,(10581/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[41, 52, 37, 61, 68, 7],⟨areaIndex (3,4,8),true,(20863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[41, 53, 57, 0, 83, 82, 6],⟨areaIndex (0,2,8),true,(24743/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[42, 54, 58, 1, 22, 10],⟨areaIndex (0,5,8),true,(98631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[43, 55, 59, 2, 34, 7],⟨areaIndex (2,3,8),false,(106503/200000)⟩⟩, .regular ⟨.polynomial 8,[82, 80, 6],⟨areaIndex (0,3,4),true,(76479/250000)⟩⟩,
   .regular ⟨.polynomial 9,[83, 6, 62],⟨areaIndex (0,3,5),true,(178817/500000)⟩⟩, .regular ⟨.polynomial 23,[81, 3, 58],⟨areaIndex (0,4,5),true,(284631/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 10, 56],⟨areaIndex (2,8,9),true,(30543/100000)⟩⟩, .regular ⟨.polynomial 11,[7, 64, 60],⟨areaIndex (3,4,5),true,(58063/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(58063/200000)⟩, ⟨areaIndex (2,8,9),true,(30543/100000)⟩, ⟨areaIndex (0,4,5),true,(284631/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(178817/500000)⟩, ⟨areaIndex (0,3,4),true,(76479/250000)⟩, ⟨areaIndex (2,3,8),false,(106503/200000)⟩,
   ⟨areaIndex (0,5,8),true,(98631/1000000)⟩, ⟨areaIndex (0,2,8),true,(24743/100000)⟩, ⟨areaIndex (3,4,8),true,(20863/200000)⟩,
   ⟨areaIndex (3,7,9),true,(10581/100000)⟩, ⟨areaIndex (0,5,7),true,(85817/500000)⟩, ⟨areaIndex (3,4,7),true,(29979/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 12,[92, 72, 14, 25, 57],⟨areaIndex (1,2,5),true,(6743/62500)⟩⟩, .regular ⟨.polynomial 13,[81, 73, 0, 78, 14],⟨areaIndex (1,2,4),true,(2723/25000)⟩⟩,
   .regular ⟨.polynomial 15,[93, 69, 6, 75, 42],⟨areaIndex (0,3,9),true,(509/3125)⟩⟩, .regular ⟨.polynomial 16,[79, 70, 76, 3, 43],⟨areaIndex (3,5,9),true,(214653/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[81, 65, 74, 4, 54],⟨areaIndex (3,4,8),true,(104371/1000000)⟩⟩, .regular ⟨.polynomial 24,[77, 72, 20, 5, 53],⟨areaIndex (2,3,4),true,(24217/200000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 67, 8, 71, 55],⟨areaIndex (0,5,8),true,(1598/15625)⟩⟩, .regular ⟨.polynomial 19,[94, 8, 16, 14, 4, 76, 12],⟨areaIndex (0,7,9),true,(130951/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[99, 67, 11, 77, 22, 72, 21],⟨areaIndex (0,7,8),true,(114177/1000000)⟩⟩, .regular ⟨.polynomial 21,[93, 2, 70],⟨areaIndex (0,4,5),true,(18017/62500)⟩⟩,
   .regular ⟨.polynomial 4,[5, 75, 71],⟨areaIndex (3,4,5),true,(290371/1000000)⟩⟩, .support 22 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [12, 42] ⟨areaIndex (2,4,9),true,(131677/1000000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(131677/1000000)⟩, ⟨areaIndex (3,4,5),true,(290371/1000000)⟩, ⟨areaIndex (0,4,5),true,(18017/62500)⟩,
   ⟨areaIndex (0,7,8),true,(114177/1000000)⟩, ⟨areaIndex (0,7,9),true,(130951/1000000)⟩, ⟨areaIndex (0,5,8),true,(1598/15625)⟩,
   ⟨areaIndex (2,3,4),true,(24217/200000)⟩, ⟨areaIndex (3,4,8),true,(104371/1000000)⟩, ⟨areaIndex (3,5,9),true,(214653/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(509/3125)⟩, ⟨areaIndex (1,2,4),true,(2723/25000)⟩, ⟨areaIndex (1,2,5),true,(6743/62500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(18017/62500)⟩⟩, .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(709629/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8],⟨areaIndex (2,4,5),false,(175783/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[48, 79, 6, 102, 104, 88, 16],⟨areaIndex (2,7,9),true,(59939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[54, 74, 8, 7, 20, 11, 83],⟨areaIndex (3,4,7),true,(120483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[22, 81, 86, 92, 4, 20, 10],⟨areaIndex (0,5,7),true,(22419/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 80, 42, 89, 91, 85, 14],⟨areaIndex (3,7,9),true,(6617/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[4, 80, 65, 89, 13, 8],⟨areaIndex (3,4,8),true,(52493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[69, 81, 85, 0, 111, 110, 7],⟨areaIndex (0,2,8),true,(124143/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[70, 82, 86, 1, 24, 11],⟨areaIndex (0,5,8),true,(25713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[71, 83, 87, 2, 62, 8],⟨areaIndex (2,3,8),false,(266179/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[72, 84, 88, 3, 17, 8],⟨areaIndex (2,4,8),false,(579723/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(579723/1000000)⟩, ⟨areaIndex (2,3,8),false,(266179/500000)⟩, ⟨areaIndex (0,5,8),true,(25713/250000)⟩,
   ⟨areaIndex (0,2,8),true,(124143/500000)⟩, ⟨areaIndex (3,4,8),true,(52493/500000)⟩, ⟨areaIndex (3,7,9),true,(6617/62500)⟩,
   ⟨areaIndex (0,5,7),true,(22419/125000)⟩, ⟨areaIndex (3,4,7),true,(120483/1000000)⟩, ⟨areaIndex (2,7,9),true,(59939/500000)⟩,
   ⟨areaIndex (2,4,5),false,(175783/200000)⟩, ⟨areaIndex (2,3,5),false,(709629/1000000)⟩, ⟨areaIndex (0,2,5),true,(18017/62500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[111, 109, 7],⟨areaIndex (0,3,4),true,(306483/1000000)⟩⟩, .regular ⟨.polynomial 9,[112, 7, 91],⟨areaIndex (0,3,5),true,(45669/125000)⟩⟩,
   .regular ⟨.polynomial 23,[110, 4, 87],⟨areaIndex (0,4,5),true,(72213/250000)⟩⟩, .regular ⟨.polynomial 10,[96, 11, 85],⟨areaIndex (2,8,9),true,(152939/500000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 93, 89],⟨areaIndex (3,4,5),true,(145493/500000)⟩⟩, .regular ⟨.polynomial 12,[121, 101, 16, 27, 86],⟨areaIndex (1,2,5),true,(27207/250000)⟩⟩,
   .regular ⟨.polynomial 13,[110, 102, 0, 24, 16],⟨areaIndex (1,2,4),true,(109521/1000000)⟩⟩, .regular ⟨.polynomial 14,[103, 100, 102, 77, 7],⟨areaIndex (2,5,7),true,(69843/500000)⟩⟩,
   .regular ⟨.polynomial 15,[123, 99, 7, 105, 72],⟨areaIndex (0,3,9),true,(40763/250000)⟩⟩, .regular ⟨.polynomial 16,[109, 100, 106, 4, 73],⟨areaIndex (3,5,9),true,(214857/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[28, 95, 104, 5, 19],⟨areaIndex (3,4,8),true,(105181/1000000)⟩⟩, .regular ⟨.polynomial 24,[107, 102, 23, 6, 83],⟨areaIndex (2,3,4),true,(24343/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(24343/200000)⟩, ⟨areaIndex (3,4,8),true,(105181/1000000)⟩, ⟨areaIndex (3,5,9),true,(214857/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(40763/250000)⟩, ⟨areaIndex (2,5,7),true,(69843/500000)⟩, ⟨areaIndex (1,2,4),true,(109521/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(27207/250000)⟩, ⟨areaIndex (3,4,5),true,(145493/500000)⟩, ⟨areaIndex (2,8,9),true,(152939/500000)⟩,
   ⟨areaIndex (0,4,5),true,(72213/250000)⟩, ⟨areaIndex (0,3,5),true,(45669/125000)⟩, ⟨areaIndex (0,3,4),true,(306483/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[10, 97, 9, 101, 85],⟨areaIndex (0,5,8),true,(104173/1000000)⟩⟩, .regular ⟨.polynomial 19,[124, 9, 18, 16, 4, 106, 14],⟨areaIndex (0,7,9),true,(131297/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[129, 97, 12, 107, 25, 102, 24],⟨areaIndex (0,7,8),true,(28951/250000)⟩⟩, .regular ⟨.polynomial 21,[123, 2, 100],⟨areaIndex (0,4,5),true,(290173/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 105, 101],⟨areaIndex (3,4,5),true,(291181/1000000)⟩⟩, .support 22 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [13, 17] ⟨areaIndex (2,4,9),true,(6627/50000)⟩,
   .regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(290173/1000000)⟩⟩, .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(708819/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8],⟨areaIndex (2,4,5),false,(175657/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[78, 109, 6, 132, 134, 118, 17],⟨areaIndex (2,7,9),true,(23987/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[84, 104, 8, 7, 21, 11, 113],⟨areaIndex (3,4,7),true,(60347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[24, 111, 116, 122, 4, 21, 10],⟨areaIndex (0,5,7),true,(45573/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(45573/250000)⟩, ⟨areaIndex (3,4,7),true,(60347/500000)⟩, ⟨areaIndex (2,7,9),true,(23987/200000)⟩,
   ⟨areaIndex (2,4,5),false,(175657/200000)⟩, ⟨areaIndex (2,3,5),false,(708819/1000000)⟩, ⟨areaIndex (0,2,5),true,(290173/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(6627/50000)⟩, ⟨areaIndex (3,4,5),true,(291181/1000000)⟩, ⟨areaIndex (0,4,5),true,(290173/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(28951/250000)⟩, ⟨areaIndex (0,7,9),true,(131297/1000000)⟩, ⟨areaIndex (0,5,8),true,(104173/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 110, 16, 119, 121, 115, 14],⟨areaIndex (3,7,9),true,(105903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[4, 110, 95, 119, 13, 8],⟨areaIndex (3,4,8),true,(52693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[99, 111, 115, 0, 141, 140, 7],⟨areaIndex (0,2,8),true,(248669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[100, 112, 116, 1, 25, 11],⟨areaIndex (0,5,8),true,(104383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[101, 113, 117, 2, 92, 8],⟨areaIndex (2,3,8),false,(265903/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[102, 114, 118, 3, 17, 8],⟨areaIndex (2,4,8),false,(579193/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[141, 139, 7],⟨areaIndex (0,3,4),true,(153347/500000)⟩⟩, .regular ⟨.polynomial 9,[142, 7, 121],⟨areaIndex (0,3,5),true,(92073/250000)⟩⟩,
   .regular ⟨.polynomial 23,[140, 4, 117],⟨areaIndex (0,4,5),true,(290383/1000000)⟩⟩, .regular ⟨.polynomial 10,[126, 11, 115],⟨areaIndex (2,8,9),true,(61187/200000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 123, 119],⟨areaIndex (3,4,5),true,(145693/500000)⟩⟩, .regular ⟨.polynomial 12,[151, 131, 16, 28, 116],⟨areaIndex (1,2,5),true,(109261/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(109261/1000000)⟩, ⟨areaIndex (3,4,5),true,(145693/500000)⟩, ⟨areaIndex (2,8,9),true,(61187/200000)⟩,
   ⟨areaIndex (0,4,5),true,(290383/1000000)⟩, ⟨areaIndex (0,3,5),true,(92073/250000)⟩, ⟨areaIndex (0,3,4),true,(153347/500000)⟩,
   ⟨areaIndex (2,4,8),false,(579193/1000000)⟩, ⟨areaIndex (2,3,8),false,(265903/500000)⟩, ⟨areaIndex (0,5,8),true,(104383/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(248669/1000000)⟩, ⟨areaIndex (3,4,8),true,(52693/500000)⟩, ⟨areaIndex (3,7,9),true,(105903/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 13,[140, 132, 0, 24, 16],⟨areaIndex (1,2,4),true,(109817/1000000)⟩⟩, .regular ⟨.polynomial 14,[133, 130, 132, 107, 7],⟨areaIndex (2,5,7),true,(69907/500000)⟩⟩,
   .regular ⟨.polynomial 15,[153, 129, 7, 135, 102],⟨areaIndex (0,3,9),true,(40779/250000)⟩⟩, .regular ⟨.polynomial 16,[139, 130, 136, 4, 103],⟨areaIndex (3,5,9),true,(214979/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[28, 125, 134, 5, 19],⟨areaIndex (3,4,8),true,(105451/1000000)⟩⟩, .regular ⟨.polynomial 24,[137, 132, 23, 6, 113],⟨areaIndex (2,3,4),true,(4883/40000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 127, 9, 131, 115],⟨areaIndex (0,5,8),true,(20977/200000)⟩⟩, .regular ⟨.polynomial 19,[154, 9, 18, 16, 4, 136, 14],⟨areaIndex (0,7,9),true,(26309/200000)⟩⟩,
   .regular ⟨.polynomial 20,[159, 127, 12, 137, 25, 132, 24],⟨areaIndex (0,7,8),true,(29143/250000)⟩⟩, .regular ⟨.polynomial 21,[153, 2, 130],⟨areaIndex (0,4,5),true,(58177/200000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 135, 131],⟨areaIndex (3,4,5),true,(291451/1000000)⟩⟩, .support 22 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [13, 17] ⟨areaIndex (2,4,9),true,(132723/1000000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(132723/1000000)⟩, ⟨areaIndex (3,4,5),true,(291451/1000000)⟩, ⟨areaIndex (0,4,5),true,(58177/200000)⟩,
   ⟨areaIndex (0,7,8),true,(29143/250000)⟩, ⟨areaIndex (0,7,9),true,(26309/200000)⟩, ⟨areaIndex (0,5,8),true,(20977/200000)⟩,
   ⟨areaIndex (2,3,4),true,(4883/40000)⟩, ⟨areaIndex (3,4,8),true,(105451/1000000)⟩, ⟨areaIndex (3,5,9),true,(214979/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(40779/250000)⟩, ⟨areaIndex (2,5,7),true,(69907/500000)⟩, ⟨areaIndex (1,2,4),true,(109817/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(58177/200000)⟩⟩, .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(708549/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8],⟨areaIndex (2,4,5),false,(35117/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[108, 139, 6, 162, 164, 148, 17],⟨areaIndex (2,7,9),true,(59971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[114, 134, 8, 7, 21, 11, 143],⟨areaIndex (3,4,7),true,(120769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[24, 141, 146, 152, 4, 21, 10],⟨areaIndex (0,5,7),true,(7339/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 140, 16, 149, 151, 145, 14],⟨areaIndex (3,7,9),true,(105921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[4, 140, 125, 149, 13, 8],⟨areaIndex (3,4,8),true,(105553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[129, 141, 145, 0, 171, 170, 7],⟨areaIndex (0,2,8),true,(124407/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[130, 142, 146, 1, 25, 11],⟨areaIndex (0,5,8),true,(20993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[131, 143, 147, 2, 122, 8],⟨areaIndex (2,3,8),false,(265811/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[132, 144, 148, 3, 17, 8],⟨areaIndex (2,4,8),false,(57889/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(57889/100000)⟩, ⟨areaIndex (2,3,8),false,(265811/500000)⟩, ⟨areaIndex (0,5,8),true,(20993/200000)⟩,
   ⟨areaIndex (0,2,8),true,(124407/500000)⟩, ⟨areaIndex (3,4,8),true,(105553/1000000)⟩, ⟨areaIndex (3,7,9),true,(105921/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(7339/40000)⟩, ⟨areaIndex (3,4,7),true,(120769/1000000)⟩, ⟨areaIndex (2,7,9),true,(59971/500000)⟩,
   ⟨areaIndex (2,4,5),false,(35117/40000)⟩, ⟨areaIndex (2,3,5),false,(708549/1000000)⟩, ⟨areaIndex (0,2,5),true,(58177/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 8,[171, 169, 7],⟨areaIndex (0,3,4),true,(306769/1000000)⟩⟩, .regular ⟨.polynomial 9,[172, 7, 151],⟨areaIndex (0,3,5),true,(14779/40000)⟩⟩,
   .regular ⟨.polynomial 23,[170, 4, 147],⟨areaIndex (0,4,5),true,(58193/200000)⟩⟩, .regular ⟨.polynomial 10,[156, 11, 145],⟨areaIndex (2,8,9),true,(152971/500000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 153, 149],⟨areaIndex (3,4,5),true,(291553/1000000)⟩⟩, .regular ⟨.polynomial 12,[181, 161, 16, 28, 146],⟨areaIndex (1,2,5),true,(109447/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[170, 162, 0, 24, 16],⟨areaIndex (1,2,4),true,(54973/500000)⟩⟩, .regular ⟨.polynomial 14,[163, 160, 162, 137, 7],⟨areaIndex (2,5,7),true,(139887/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[183, 159, 7, 165, 132],⟨areaIndex (0,3,9),true,(163139/1000000)⟩⟩, .regular ⟨.polynomial 16,[169, 160, 166, 4, 133],⟨areaIndex (3,5,9),true,(215029/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[28, 155, 164, 5, 19],⟨areaIndex (3,4,8),true,(21117/200000)⟩⟩, .regular ⟨.polynomial 24,[167, 162, 23, 6, 143],⟨areaIndex (2,3,4),true,(30541/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(30541/250000)⟩, ⟨areaIndex (3,4,8),true,(21117/200000)⟩, ⟨areaIndex (3,5,9),true,(215029/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(163139/1000000)⟩, ⟨areaIndex (2,5,7),true,(139887/1000000)⟩, ⟨areaIndex (1,2,4),true,(54973/500000)⟩,
   ⟨areaIndex (1,2,5),true,(109447/1000000)⟩, ⟨areaIndex (3,4,5),true,(291553/1000000)⟩, ⟨areaIndex (2,8,9),true,(152971/500000)⟩,
   ⟨areaIndex (0,4,5),true,(58193/200000)⟩, ⟨areaIndex (0,3,5),true,(14779/40000)⟩, ⟨areaIndex (0,3,4),true,(306769/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[10, 157, 9, 161, 145],⟨areaIndex (0,5,8),true,(52583/500000)⟩⟩, .regular ⟨.polynomial 19,[184, 9, 18, 16, 4, 166, 14],⟨areaIndex (0,7,9),true,(131633/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[189, 157, 12, 167, 25, 162, 24],⟨areaIndex (0,7,8),true,(23373/200000)⟩⟩, .regular ⟨.polynomial 21,[183, 2, 160],⟨areaIndex (0,4,5),true,(145583/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 165, 161],⟨areaIndex (3,4,5),true,(58317/200000)⟩⟩, .support 22 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [13, 17] ⟨areaIndex (2,4,9),true,(132817/1000000)⟩,
   .regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(145583/500000)⟩⟩, .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(141683/200000)⟩⟩,
   .regular ⟨.polynomial 7,[8],⟨areaIndex (2,4,5),false,(219459/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[138, 169, 6, 192, 194, 178, 17],⟨areaIndex (2,7,9),true,(119943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[144, 164, 8, 7, 21, 11, 173],⟨areaIndex (3,4,7),true,(60401/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[24, 171, 176, 182, 4, 21, 10],⟨areaIndex (0,5,7),true,(183941/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(183941/1000000)⟩, ⟨areaIndex (3,4,7),true,(60401/500000)⟩, ⟨areaIndex (2,7,9),true,(119943/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(219459/250000)⟩, ⟨areaIndex (2,3,5),false,(141683/200000)⟩, ⟨areaIndex (0,2,5),true,(145583/500000)⟩,
   ⟨areaIndex (2,4,9),true,(132817/1000000)⟩, ⟨areaIndex (3,4,5),true,(58317/200000)⟩, ⟨areaIndex (0,4,5),true,(145583/500000)⟩,
   ⟨areaIndex (0,7,8),true,(23373/200000)⟩, ⟨areaIndex (0,7,9),true,(131633/1000000)⟩, ⟨areaIndex (0,5,8),true,(52583/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 170, 16, 179, 181, 175, 14],⟨areaIndex (3,7,9),true,(13241/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[4, 170, 155, 179, 13, 8],⟨areaIndex (3,4,8),true,(21123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[159, 171, 175, 0, 201, 200, 7],⟨areaIndex (0,2,8),true,(31109/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[160, 172, 176, 1, 25, 11],⟨areaIndex (0,5,8),true,(52599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[161, 173, 177, 2, 152, 8],⟨areaIndex (2,3,8),false,(53153/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[162, 174, 178, 3, 17, 8],⟨areaIndex (2,4,8),false,(115763/200000)⟩⟩,
   .regular ⟨.polynomial 8,[201, 199, 7],⟨areaIndex (0,3,4),true,(153401/500000)⟩⟩, .regular ⟨.polynomial 9,[202, 7, 181],⟨areaIndex (0,3,5),true,(369941/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[200, 4, 177],⟨areaIndex (0,4,5),true,(145599/500000)⟩⟩, .regular ⟨.polynomial 10,[186, 11, 175],⟨areaIndex (2,8,9),true,(305943/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 183, 179],⟨areaIndex (3,4,5),true,(58323/200000)⟩⟩, .regular ⟨.polynomial 12,[211, 191, 16, 28, 176],⟨areaIndex (1,2,5),true,(27381/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(27381/250000)⟩, ⟨areaIndex (3,4,5),true,(58323/200000)⟩, ⟨areaIndex (2,8,9),true,(305943/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(145599/500000)⟩, ⟨areaIndex (0,3,5),true,(369941/1000000)⟩, ⟨areaIndex (0,3,4),true,(153401/500000)⟩,
   ⟨areaIndex (2,4,8),false,(115763/200000)⟩, ⟨areaIndex (2,3,8),false,(53153/100000)⟩, ⟨areaIndex (0,5,8),true,(52599/500000)⟩,
   ⟨areaIndex (0,2,8),true,(31109/125000)⟩, ⟨areaIndex (3,4,8),true,(21123/200000)⟩, ⟨areaIndex (3,7,9),true,(13241/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[200, 192, 0, 24, 16],⟨areaIndex (1,2,4),true,(54997/500000)⟩⟩, .regular ⟨.polynomial 14,[193, 190, 192, 167, 7],⟨areaIndex (2,5,7),true,(27981/200000)⟩⟩,
   .regular ⟨.polynomial 15,[213, 189, 7, 195, 162],⟨areaIndex (0,3,9),true,(163149/1000000)⟩⟩, .regular ⟨.polynomial 16,[199, 190, 196, 4, 163],⟨areaIndex (3,5,9),true,(26881/125000)⟩⟩,
   .regular ⟨.polynomial 17,[28, 185, 194, 5, 19],⟨areaIndex (3,4,8),true,(169/1600)⟩⟩, .regular ⟨.polynomial 24,[197, 192, 23, 6, 173],⟨areaIndex (2,3,4),true,(61103/500000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 187, 9, 191, 175],⟨areaIndex (0,5,8),true,(105277/1000000)⟩⟩, .regular ⟨.polynomial 19,[214, 9, 18, 16, 4, 196, 14],⟨areaIndex (0,7,9),true,(16459/125000)⟩⟩,
   .regular ⟨.polynomial 20,[219, 187, 12, 197, 25, 192, 24],⟨areaIndex (0,7,8),true,(23397/200000)⟩⟩, .regular ⟨.polynomial 21,[213, 2, 190],⟨areaIndex (0,4,5),true,(291277/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 195, 191],⟨areaIndex (3,4,5),true,(2333/8000)⟩⟩, .support 22 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [13, 17] ⟨areaIndex (2,4,9),true,(132839/1000000)⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(132839/1000000)⟩, ⟨areaIndex (3,4,5),true,(2333/8000)⟩, ⟨areaIndex (0,4,5),true,(291277/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(23397/200000)⟩, ⟨areaIndex (0,7,9),true,(16459/125000)⟩, ⟨areaIndex (0,5,8),true,(105277/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(61103/500000)⟩, ⟨areaIndex (3,4,8),true,(169/1600)⟩, ⟨areaIndex (3,5,9),true,(26881/125000)⟩,
   ⟨areaIndex (0,3,9),true,(163149/1000000)⟩, ⟨areaIndex (2,5,7),true,(27981/200000)⟩, ⟨areaIndex (1,2,4),true,(54997/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(291277/1000000)⟩⟩, .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(5667/8000)⟩⟩,
   .regular ⟨.polynomial 7,[8],⟨areaIndex (2,4,5),false,(438897/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[173, 193, 7, 6, 20, 10, 202],⟨areaIndex (3,4,7),true,(120813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[23, 200, 205, 211, 3, 20, 9],⟨areaIndex (0,5,7),true,(2877/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[2, 199, 15, 208, 210, 204, 13],⟨areaIndex (3,7,9),true,(10593/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[3, 199, 184, 208, 12, 7],⟨areaIndex (3,4,8),true,(52819/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[188, 200, 204, 0, 230, 229, 6],⟨areaIndex (0,2,8),true,(124447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[189, 201, 205, 1, 24, 10],⟨areaIndex (0,5,8),true,(10529/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[190, 202, 206, 2, 181, 7],⟨areaIndex (2,3,8),false,(531503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[191, 203, 207, 3, 16, 7],⟨areaIndex (2,4,8),false,(28939/50000)⟩⟩, .regular ⟨.polynomial 8,[230, 228, 7],⟨areaIndex (0,3,4),true,(306813/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(306813/1000000)⟩, ⟨areaIndex (2,4,8),false,(28939/50000)⟩, ⟨areaIndex (2,3,8),false,(531503/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(10529/100000)⟩, ⟨areaIndex (0,2,8),true,(124447/500000)⟩, ⟨areaIndex (3,4,8),true,(52819/500000)⟩,
   ⟨areaIndex (3,7,9),true,(10593/100000)⟩, ⟨areaIndex (0,5,7),true,(2877/15625)⟩, ⟨areaIndex (3,4,7),true,(120813/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(438897/500000)⟩, ⟨areaIndex (2,3,5),false,(5667/8000)⟩, ⟨areaIndex (0,2,5),true,(291277/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 9,[231, 7, 210],⟨areaIndex (0,3,5),true,(23133/62500)⟩⟩, .regular ⟨.polynomial 23,[229, 4, 206],⟨areaIndex (0,4,5),true,(29129/100000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 211, 207],⟨areaIndex (3,4,5),true,(145819/500000)⟩⟩, .regular ⟨.polynomial 12,[239, 219, 14, 26, 204],⟨areaIndex (1,2,5),true,(54777/500000)⟩⟩,
   .regular ⟨.polynomial 13,[228, 220, 0, 22, 14],⟨areaIndex (1,2,4),true,(27503/250000)⟩⟩, .regular ⟨.polynomial 14,[221, 218, 220, 195, 6],⟨areaIndex (2,5,7),true,(69957/500000)⟩⟩,
   .regular ⟨.polynomial 15,[241, 217, 6, 223, 190],⟨areaIndex (0,3,9),true,(10197/62500)⟩⟩, .regular ⟨.polynomial 16,[227, 218, 224, 4, 191],⟨areaIndex (3,5,9),true,(43011/200000)⟩⟩,
   .regular ⟨.polynomial 17,[26, 213, 222, 5, 17],⟨areaIndex (3,4,8),true,(52821/500000)⟩⟩, .regular ⟨.polynomial 24,[225, 220, 21, 6, 201],⟨areaIndex (2,3,4),true,(122217/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 215, 8, 219, 203],⟨areaIndex (0,5,8),true,(52661/500000)⟩⟩, .regular ⟨.polynomial 19,[242, 37, 17, 15, 4, 224, 13],⟨areaIndex (0,7,9),true,(26337/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(26337/200000)⟩, ⟨areaIndex (0,5,8),true,(52661/500000)⟩, ⟨areaIndex (2,3,4),true,(122217/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(52821/500000)⟩, ⟨areaIndex (3,5,9),true,(43011/200000)⟩, ⟨areaIndex (0,3,9),true,(10197/62500)⟩,
   ⟨areaIndex (2,5,7),true,(69957/500000)⟩, ⟨areaIndex (1,2,4),true,(27503/250000)⟩, ⟨areaIndex (1,2,5),true,(54777/500000)⟩,
   ⟨areaIndex (3,4,5),true,(145819/500000)⟩, ⟨areaIndex (0,4,5),true,(29129/100000)⟩, ⟨areaIndex (0,3,5),true,(23133/62500)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[247, 215, 11, 225, 23, 220, 22],⟨areaIndex (0,7,8),true,(117031/1000000)⟩⟩, .regular ⟨.polynomial 21,[241, 2, 218],⟨areaIndex (0,4,5),true,(145661/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 223, 219],⟨areaIndex (3,4,5),true,(145821/500000)⟩⟩, .support 22 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [41, 16] ⟨areaIndex (2,4,9),true,(2657/20000)⟩,
   .regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(145661/500000)⟩⟩, .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(354179/500000)⟩⟩,
   .regular ⟨.polynomial 7,[8],⟨areaIndex (2,4,5),false,(877783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[201, 221, 7, 6, 19, 10, 230],⟨areaIndex (3,4,7),true,(60409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[22, 228, 233, 239, 3, 19, 9],⟨areaIndex (0,5,7),true,(92101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[2, 227, 15, 236, 238, 232, 13],⟨areaIndex (3,7,9),true,(105931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[3, 227, 212, 236, 12, 7],⟨areaIndex (3,4,8),true,(52823/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[4, 228, 213, 237, 240, 234, 15],⟨areaIndex (3,8,9),true,(65897/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(65897/500000)⟩, ⟨areaIndex (3,4,8),true,(52823/500000)⟩, ⟨areaIndex (3,7,9),true,(105931/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(92101/500000)⟩, ⟨areaIndex (3,4,7),true,(60409/500000)⟩, ⟨areaIndex (2,4,5),false,(877783/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(354179/500000)⟩, ⟨areaIndex (0,2,5),true,(145661/500000)⟩, ⟨areaIndex (2,4,9),true,(2657/20000)⟩,
   ⟨areaIndex (3,4,5),true,(145821/500000)⟩, ⟨areaIndex (0,4,5),true,(145661/500000)⟩, ⟨areaIndex (0,7,8),true,(117031/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[217, 229, 233, 1, 259, 258, 7],⟨areaIndex (0,2,8),true,(248903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[218, 230, 234, 2, 24, 11],⟨areaIndex (0,5,8),true,(105327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[219, 231, 235, 3, 210, 8],⟨areaIndex (2,3,8),false,(531491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[220, 232, 236, 4, 17, 8],⟨areaIndex (2,4,8),false,(578771/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[259, 257, 8],⟨areaIndex (0,3,4),true,(153409/500000)⟩⟩, .regular ⟨.polynomial 9,[260, 8, 239],⟨areaIndex (0,3,5),true,(185101/500000)⟩⟩,
   .regular ⟨.polynomial 23,[258, 4, 235],⟨areaIndex (0,4,5),true,(291327/1000000)⟩⟩, .regular ⟨.polynomial 11,[8, 240, 236],⟨areaIndex (3,4,5),true,(145823/500000)⟩⟩,
   .regular ⟨.polynomial 12,[268, 248, 15, 27, 233],⟨areaIndex (1,2,5),true,(54783/500000)⟩⟩, .regular ⟨.polynomial 13,[257, 249, 0, 23, 15],⟨areaIndex (1,2,4),true,(55009/500000)⟩⟩,
   .regular ⟨.polynomial 15,[269, 245, 5, 251, 218],⟨areaIndex (0,3,9),true,(81577/500000)⟩⟩, .regular ⟨.polynomial 16,[255, 246, 252, 3, 219],⟨areaIndex (3,5,9),true,(107529/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(107529/500000)⟩, ⟨areaIndex (0,3,9),true,(81577/500000)⟩, ⟨areaIndex (1,2,4),true,(55009/500000)⟩,
   ⟨areaIndex (1,2,5),true,(54783/500000)⟩, ⟨areaIndex (3,4,5),true,(145823/500000)⟩, ⟨areaIndex (0,4,5),true,(291327/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(185101/500000)⟩, ⟨areaIndex (0,3,4),true,(153409/500000)⟩, ⟨areaIndex (2,4,8),false,(578771/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(531491/1000000)⟩, ⟨areaIndex (0,5,8),true,(105327/1000000)⟩, ⟨areaIndex (0,2,8),true,(248903/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 17,[26, 241, 250, 4, 17],⟨areaIndex (3,4,8),true,(105647/1000000)⟩⟩, .regular ⟨.polynomial 24,[253, 248, 21, 5, 229],⟨areaIndex (2,3,4),true,(61111/500000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 243, 7, 247, 231],⟨areaIndex (0,5,8),true,(105339/1000000)⟩⟩, .regular ⟨.polynomial 19,[270, 65, 17, 14, 4, 252, 12],⟨areaIndex (0,7,9),true,(13169/100000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 255, 66, 20, 257, 244, 13],⟨areaIndex (4,7,9),true,(1361/12500)⟩⟩, .regular ⟨.polynomial 21,[269, 2, 246],⟨areaIndex (0,4,5),true,(291339/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 251, 247],⟨areaIndex (3,4,5),true,(291647/1000000)⟩⟩, .support 22 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [69, 15] ⟨areaIndex (2,4,9),true,(132853/1000000)⟩,
   .regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(291339/1000000)⟩⟩, .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(708353/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8],⟨areaIndex (2,4,5),false,(438889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[243, 6, 7, 276, 283, 13, 269],⟨areaIndex (1,2,7),true,(47773/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47773/500000)⟩, ⟨areaIndex (2,4,5),false,(438889/500000)⟩, ⟨areaIndex (2,3,5),false,(708353/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(291339/1000000)⟩, ⟨areaIndex (2,4,9),true,(132853/1000000)⟩, ⟨areaIndex (3,4,5),true,(291647/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(291339/1000000)⟩, ⟨areaIndex (4,7,9),true,(1361/12500)⟩, ⟨areaIndex (0,7,9),true,(13169/100000)⟩,
   ⟨areaIndex (0,5,8),true,(105339/1000000)⟩, ⟨areaIndex (2,3,4),true,(61111/500000)⟩, ⟨areaIndex (3,4,8),true,(105647/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[21, 256, 261, 267, 3, 18, 9],⟨areaIndex (0,5,7),true,(18423/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[2, 254, 239, 263, 11, 6],⟨areaIndex (3,4,8),true,(6603/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[243, 255, 259, 0, 20, 8],⟨areaIndex (0,5,8),true,(105341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[244, 256, 260, 1, 235, 5],⟨areaIndex (2,3,8),false,(16609/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[245, 257, 261, 2, 14, 5],⟨areaIndex (2,4,8),false,(578767/1000000)⟩⟩, .regular ⟨.polynomial 9,[284, 4, 263],⟨areaIndex (0,3,5),true,(37023/100000)⟩⟩,
   .regular ⟨.polynomial 23,[282, 3, 259],⟨areaIndex (0,4,5),true,(291341/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 264, 260],⟨areaIndex (3,4,5),true,(4557/15625)⟩⟩,
   .regular ⟨.polynomial 12,[292, 272, 11, 22, 257],⟨areaIndex (1,2,5),true,(10957/100000)⟩⟩, .regular ⟨.polynomial 13,[281, 273, 0, 19, 11],⟨areaIndex (1,2,4),true,(110021/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[274, 271, 273, 248, 5],⟨areaIndex (2,5,7),true,(139917/1000000)⟩⟩, .regular ⟨.polynomial 17,[21, 264, 273, 3, 12],⟨areaIndex (3,4,8),true,(105649/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(105649/1000000)⟩, ⟨areaIndex (2,5,7),true,(139917/1000000)⟩, ⟨areaIndex (1,2,4),true,(110021/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(10957/100000)⟩, ⟨areaIndex (3,4,5),true,(4557/15625)⟩, ⟨areaIndex (0,4,5),true,(291341/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(37023/100000)⟩, ⟨areaIndex (2,4,8),false,(578767/1000000)⟩, ⟨areaIndex (2,3,8),false,(16609/31250)⟩,
   ⟨areaIndex (0,5,8),true,(105341/1000000)⟩, ⟨areaIndex (3,4,8),true,(6603/62500)⟩, ⟨areaIndex (0,5,7),true,(18423/100000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 24,[276, 271, 16, 4, 252],⟨areaIndex (2,3,4),true,(7639/62500)⟩⟩, .regular ⟨.polynomial 18,[7, 266, 6, 270, 254],⟨areaIndex (0,5,8),true,(52673/500000)⟩⟩,
   .regular ⟨.polynomial 21,[290, 0, 267],⟨areaIndex (0,4,5),true,(145673/500000)⟩⟩, .regular ⟨.polynomial 5,[0],⟨areaIndex (0,2,5),true,(145673/500000)⟩⟩,
   .regular ⟨.polynomial 7,[3],⟨areaIndex (2,4,5),false,(54861/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[13, 273, 278, 284, 1, 11, 3],⟨areaIndex (0,5,7),true,(184241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[1, 272, 7, 281, 1],⟨areaIndex (4,5,7),false,(644859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[260, 272, 276, 7, 13, 4],⟨areaIndex (0,5,8),true,(105347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 271, 272, 273, 10, 11, 20],⟨areaIndex (1,2,8),true,(12457/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(12457/125000)⟩, ⟨areaIndex (0,5,8),true,(105347/1000000)⟩, ⟨areaIndex (4,5,7),false,(644859/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(184241/1000000)⟩, ⟨areaIndex (2,4,5),false,(54861/62500)⟩, ⟨areaIndex (0,2,5),true,(145673/500000)⟩,
   ⟨areaIndex (0,4,5),true,(145673/500000)⟩, ⟨areaIndex (0,5,8),true,(52673/500000)⟩, ⟨areaIndex (2,3,4),true,(7639/62500)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(145673/500000)⟩, ⟨areaIndex (0,3,5),true,(37023/100000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(81577/500000)⟩, ⟨areaIndex (0,4,5),true,(145673/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(184241/1000000)⟩, ⟨areaIndex (0,5,8),true,(105347/1000000)⟩, ⟨areaIndex (1,2,7),true,(47773/500000)⟩,
   ⟨areaIndex (1,2,8),true,(12457/125000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(107529/500000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmppmStage0
