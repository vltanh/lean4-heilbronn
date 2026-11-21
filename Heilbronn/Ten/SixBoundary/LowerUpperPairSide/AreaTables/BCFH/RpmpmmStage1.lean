module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(634993/1000000)), ((21139/200000),(530957/1000000)), ((123679/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((123679/250000),(881577/1000000)), ((48487/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19871/62500),(356389/500000)), ((306517/1000000),(656063/1000000)), ((154273/1000000),(17069/25000)), ((278727/500000),(907/1000)), ((71/100),(1)), ((119863/1000000),(180689/250000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(115175012637/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(146497175947/200000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,4),false,(91706325371/125000000000)⟩, ⟨areaIndex (0,2,8),false,(775759536929/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(84824987363/200000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(29431961227/100000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(89656881583/200000000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(123679/250000)⟩, ⟨areaIndex (0,2,3),true,(33293674629/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (115175012637/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (146497175947/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (91706325371/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (775759536929/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (84824987363/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (29431961227/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (89656881583/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (123679/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (33293674629/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .affine (0,4,5,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (1,2,4,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def terms8 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation11 : Relation := .fan (0,4,5) 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .fan (1,2,4) 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (1,3,4) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 7 0 2 4 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation18 : Relation := .fan (1,2,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   clause8_holds S hs,
   clause9_holds S hs,
   clause10_holds S hs,
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 18, 11],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 21, 12],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[42, 37, 41, 38, 9],⟨areaIndex (0,2,7),true,(3859/40000)⟩⟩, .regular ⟨.polynomial 2,[24, 20, 23, 22, 1],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[43, 15, 38, 25, 10],⟨areaIndex (2,4,8),true,(71239/500000)⟩⟩, .regular ⟨.polynomial 4,[35, 16, 33, 17, 5],⟨areaIndex (1,5,8),true,(4797/40000)⟩⟩,
   .regular ⟨.polynomial 5,[44, 17, 40, 24, 5],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 6,[41, 0, 18],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[39, 35, 4],⟨areaIndex (1,2,4),true,(291223/1000000)⟩⟩, .regular ⟨.polynomial 8,[1],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[26],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 10,[32],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(287837/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(291223/1000000)⟩, ⟨areaIndex (0,4,5),true,(287837/1000000)⟩, ⟨areaIndex (0,5,8),true,(101837/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(4797/40000)⟩, ⟨areaIndex (2,4,8),true,(71239/500000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(3859/40000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[20, 29, 45, 9, 49, 37, 27],⟨areaIndex (3,4,7),true,(23669/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[20, 0, 48, 49, 56, 45, 4],⟨areaIndex (1,2,7),true,(118127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[20, 25, 7, 48, 4, 15],⟨areaIndex (2,5,8),false,(635747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,1,2, true⟩,[17, 26, 9, 41, 20, 19],⟨areaIndex (1,2,8),false,(694033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[5, 29, 35, 39, 59, 58, 57],⟨areaIndex (0,1,7),true,(100501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[18, 28, 35, 12, 7, 9],⟨areaIndex (0,5,8),true,(60729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 28, 35, 37, 39, 13],⟨areaIndex (2,4,7),true,(122363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[4, 29, 36, 38, 44, 35, 34],⟨areaIndex (3,4,7),true,(123927/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[54, 2, 31],⟨areaIndex (0,4,5),true,(153729/500000)⟩⟩, .regular ⟨.polynomial 12,[7, 48, 2],⟨areaIndex (1,2,4),true,(33349/100000)⟩⟩,
   .regular ⟨.polynomial 13,[51, 49, 2],⟨areaIndex (1,3,4),true,(309927/1000000)⟩⟩, .regular ⟨.polynomial 14,[47, 37, 45, 39, 11],⟨areaIndex (3,5,9),true,(106847/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(106847/500000)⟩, ⟨areaIndex (1,3,4),true,(309927/1000000)⟩, ⟨areaIndex (1,2,4),true,(33349/100000)⟩,
   ⟨areaIndex (0,4,5),true,(153729/500000)⟩, ⟨areaIndex (3,4,7),true,(123927/1000000)⟩, ⟨areaIndex (2,4,7),true,(122363/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(60729/500000)⟩, ⟨areaIndex (0,1,7),true,(100501/1000000)⟩, ⟨areaIndex (1,2,8),false,(694033/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(635747/1000000)⟩, ⟨areaIndex (1,2,7),true,(118127/1000000)⟩, ⟨areaIndex (3,4,7),true,(23669/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 15,[14, 35, 3, 42, 25],⟨areaIndex (0,5,8),true,(31917/250000)⟩⟩, .regular ⟨.polynomial 16,[46, 8, 4, 11, 15, 52, 34],⟨areaIndex (1,5,7),true,(150679/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 1, 37],⟨areaIndex (0,4,5),true,(78417/250000)⟩⟩, .support 17 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [5, 30] ⟨areaIndex (1,2,3),true,(18941/200000)⟩,
   .regular ⟨.polynomial 8,[1],⟨areaIndex (0,2,5),true,(78417/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[36, 9, 64, 65, 72, 1, 7],⟨areaIndex (1,2,7),true,(123701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[36, 41, 5, 64, 13, 57, 4],⟨areaIndex (1,7,8),true,(25203/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[37, 42, 6, 65, 2, 32],⟨areaIndex (2,5,8),false,(632651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[16, 49, 1, 2, 9, 57, 47],⟨areaIndex (3,4,7),true,(393/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[34, 44, 51, 28, 4, 6],⟨areaIndex (0,5,8),true,(66179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 44, 51, 53, 55, 29],⟨areaIndex (2,4,7),true,(61481/500000)⟩⟩, .regular ⟨.polynomial 11,[69, 1, 46],⟨areaIndex (0,4,5),true,(159179/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(159179/500000)⟩, ⟨areaIndex (2,4,7),true,(61481/500000)⟩, ⟨areaIndex (0,5,8),true,(66179/500000)⟩,
   ⟨areaIndex (3,4,7),true,(393/3125)⟩, ⟨areaIndex (2,5,8),false,(632651/1000000)⟩, ⟨areaIndex (1,7,8),true,(25203/250000)⟩,
   ⟨areaIndex (1,2,7),true,(123701/1000000)⟩, ⟨areaIndex (0,2,5),true,(78417/250000)⟩, ⟨areaIndex (1,2,3),true,(18941/200000)⟩,
   ⟨areaIndex (0,4,5),true,(78417/250000)⟩, ⟨areaIndex (1,5,7),true,(150679/1000000)⟩, ⟨areaIndex (0,5,8),true,(31917/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 12,[6, 63, 1],⟨areaIndex (1,2,4),true,(339663/1000000)⟩⟩, .regular ⟨.polynomial 13,[66, 64, 4],⟨areaIndex (1,3,4),true,(3897/12500)⟩⟩,
   .regular ⟨.polynomial 15,[9, 49, 2, 56, 39],⟨areaIndex (0,5,8),true,(133843/1000000)⟩⟩, .regular ⟨.polynomial 16,[60, 22, 3, 9, 10, 66, 48],⟨areaIndex (1,5,7),true,(156877/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[74, 1, 51],⟨areaIndex (0,4,5),true,(319843/1000000)⟩⟩, .support 17 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [4, 44] ⟨areaIndex (1,2,3),true,(48229/500000)⟩,
   .regular ⟨.polynomial 8,[1],⟨areaIndex (0,2,5),true,(319843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[50, 10, 78, 79, 86, 1, 6],⟨areaIndex (1,2,7),true,(62353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[50, 55, 5, 78, 27, 71, 4],⟨areaIndex (1,7,8),true,(20311/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[51, 56, 6, 79, 2, 46],⟨areaIndex (2,5,8),false,(631911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[30, 63, 1, 2, 8, 71, 61],⟨areaIndex (3,4,7),true,(126033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[48, 58, 65, 42, 4, 6],⟨areaIndex (0,5,8),true,(33741/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(33741/250000)⟩, ⟨areaIndex (3,4,7),true,(126033/1000000)⟩, ⟨areaIndex (2,5,8),false,(631911/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(20311/200000)⟩, ⟨areaIndex (1,2,7),true,(62353/500000)⟩, ⟨areaIndex (0,2,5),true,(319843/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(48229/500000)⟩, ⟨areaIndex (0,4,5),true,(319843/1000000)⟩, ⟨areaIndex (1,5,7),true,(156877/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(133843/1000000)⟩, ⟨areaIndex (1,3,4),true,(3897/12500)⟩, ⟨areaIndex (1,2,4),true,(339663/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 58, 65, 67, 69, 43],⟨areaIndex (2,4,7),true,(61553/500000)⟩⟩, .regular ⟨.polynomial 11,[83, 1, 60],⟨areaIndex (0,4,5),true,(80241/250000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 77, 1],⟨areaIndex (1,2,4),true,(85203/250000)⟩⟩, .regular ⟨.polynomial 13,[80, 78, 4],⟨areaIndex (1,3,4),true,(312033/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 63, 2, 70, 53],⟨areaIndex (0,5,8),true,(135319/1000000)⟩⟩, .regular ⟨.polynomial 16,[74, 36, 3, 9, 10, 80, 62],⟨areaIndex (1,5,7),true,(7913/50000)⟩⟩,
   .regular ⟨.polynomial 6,[88, 1, 65],⟨areaIndex (0,4,5),true,(321319/1000000)⟩⟩, .support 17 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [4, 58] ⟨areaIndex (1,2,3),true,(6049/62500)⟩,
   .regular ⟨.polynomial 8,[1],⟨areaIndex (0,2,5),true,(321319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[64, 10, 92, 93, 100, 1, 6],⟨areaIndex (1,2,7),true,(124893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[64, 69, 5, 92, 41, 85, 4],⟨areaIndex (1,7,8),true,(101721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[65, 70, 6, 93, 2, 60],⟨areaIndex (2,5,8),false,(315867/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(315867/500000)⟩, ⟨areaIndex (1,7,8),true,(101721/1000000)⟩, ⟨areaIndex (1,2,7),true,(124893/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(321319/1000000)⟩, ⟨areaIndex (1,2,3),true,(6049/62500)⟩, ⟨areaIndex (0,4,5),true,(321319/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(7913/50000)⟩, ⟨areaIndex (0,5,8),true,(135319/1000000)⟩, ⟨areaIndex (1,3,4),true,(312033/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(85203/250000)⟩, ⟨areaIndex (0,4,5),true,(80241/250000)⟩, ⟨areaIndex (2,4,7),true,(61553/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[44, 77, 1, 2, 8, 85, 75],⟨areaIndex (3,4,7),true,(31519/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[62, 72, 79, 56, 4, 6],⟨areaIndex (0,5,8),true,(135587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 72, 79, 81, 83, 57],⟨areaIndex (2,4,7),true,(123141/1000000)⟩⟩, .regular ⟨.polynomial 11,[97, 1, 74],⟨areaIndex (0,4,5),true,(321587/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 91, 1],⟨areaIndex (1,2,4),true,(170517/500000)⟩⟩, .regular ⟨.polynomial 13,[94, 92, 4],⟨areaIndex (1,3,4),true,(78019/250000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 77, 2, 84, 67],⟨areaIndex (0,5,8),true,(16959/125000)⟩⟩, .regular ⟨.polynomial 16,[88, 50, 3, 9, 10, 94, 76],⟨areaIndex (1,5,7),true,(158573/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[102, 1, 79],⟨areaIndex (0,4,5),true,(40209/125000)⟩⟩, .support 17 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [4, 72] ⟨areaIndex (1,2,3),true,(96847/1000000)⟩,
   .regular ⟨.polynomial 8,[1],⟨areaIndex (0,2,5),true,(40209/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[78, 10, 106, 107, 114, 1, 6],⟨areaIndex (1,2,7),true,(124929/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(124929/1000000)⟩, ⟨areaIndex (0,2,5),true,(40209/125000)⟩, ⟨areaIndex (1,2,3),true,(96847/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(40209/125000)⟩, ⟨areaIndex (1,5,7),true,(158573/1000000)⟩, ⟨areaIndex (0,5,8),true,(16959/125000)⟩,
   ⟨areaIndex (1,3,4),true,(78019/250000)⟩, ⟨areaIndex (1,2,4),true,(170517/500000)⟩, ⟨areaIndex (0,4,5),true,(321587/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(123141/1000000)⟩, ⟨areaIndex (0,5,8),true,(135587/1000000)⟩, ⟨areaIndex (3,4,7),true,(31519/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[78, 83, 5, 106, 55, 99, 4],⟨areaIndex (1,7,8),true,(50879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[79, 84, 6, 107, 2, 74],⟨areaIndex (2,5,8),false,(631691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[58, 91, 1, 2, 8, 99, 89],⟨areaIndex (3,4,7),true,(126083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[76, 86, 93, 70, 4, 6],⟨areaIndex (0,5,8),true,(16967/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 86, 93, 95, 97, 71],⟨areaIndex (2,4,7),true,(123149/1000000)⟩⟩, .regular ⟨.polynomial 11,[111, 1, 88],⟨areaIndex (0,4,5),true,(40217/125000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 105, 1],⟨areaIndex (1,2,4),true,(170539/500000)⟩⟩, .regular ⟨.polynomial 13,[108, 106, 4],⟨areaIndex (1,3,4),true,(312083/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 91, 2, 98, 81],⟨areaIndex (0,5,8),true,(33939/250000)⟩⟩, .regular ⟨.polynomial 16,[102, 64, 3, 9, 10, 108, 90],⟨areaIndex (1,5,7),true,(39661/250000)⟩⟩,
   .regular ⟨.polynomial 6,[116, 1, 93],⟨areaIndex (0,4,5),true,(80439/250000)⟩⟩, .support 17 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [4, 86] ⟨areaIndex (1,2,3),true,(4843/50000)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(4843/50000)⟩, ⟨areaIndex (0,4,5),true,(80439/250000)⟩, ⟨areaIndex (1,5,7),true,(39661/250000)⟩,
   ⟨areaIndex (0,5,8),true,(33939/250000)⟩, ⟨areaIndex (1,3,4),true,(312083/1000000)⟩, ⟨areaIndex (1,2,4),true,(170539/500000)⟩,
   ⟨areaIndex (0,4,5),true,(40217/125000)⟩, ⟨areaIndex (2,4,7),true,(123149/1000000)⟩, ⟨areaIndex (0,5,8),true,(16967/125000)⟩,
   ⟨areaIndex (3,4,7),true,(126083/1000000)⟩, ⟨areaIndex (2,5,8),false,(631691/1000000)⟩, ⟨areaIndex (1,7,8),true,(50879/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 8,[1],⟨areaIndex (0,2,5),true,(80439/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[92, 10, 120, 121, 128, 1, 6],⟨areaIndex (1,2,7),true,(15617/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[92, 97, 5, 120, 69, 113, 4],⟨areaIndex (1,7,8),true,(101767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[93, 98, 6, 121, 2, 88],⟨areaIndex (2,5,8),false,(631681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[72, 105, 1, 2, 8, 113, 103],⟨areaIndex (3,4,7),true,(31521/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[90, 100, 107, 84, 4, 6],⟨areaIndex (0,5,8),true,(135771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 100, 107, 109, 111, 85],⟨areaIndex (2,4,7),true,(123151/1000000)⟩⟩, .regular ⟨.polynomial 11,[125, 1, 102],⟨areaIndex (0,4,5),true,(321771/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 119, 1],⟨areaIndex (1,2,4),true,(341087/1000000)⟩⟩, .regular ⟨.polynomial 13,[122, 120, 4],⟨areaIndex (1,3,4),true,(78021/250000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 105, 2, 112, 95],⟨areaIndex (0,5,8),true,(4243/31250)⟩⟩, .regular ⟨.polynomial 16,[116, 78, 3, 9, 10, 122, 104],⟨areaIndex (1,5,7),true,(7933/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(7933/50000)⟩, ⟨areaIndex (0,5,8),true,(4243/31250)⟩, ⟨areaIndex (1,3,4),true,(78021/250000)⟩,
   ⟨areaIndex (1,2,4),true,(341087/1000000)⟩, ⟨areaIndex (0,4,5),true,(321771/1000000)⟩, ⟨areaIndex (2,4,7),true,(123151/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(135771/1000000)⟩, ⟨areaIndex (3,4,7),true,(31521/250000)⟩, ⟨areaIndex (2,5,8),false,(631681/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(101767/1000000)⟩, ⟨areaIndex (1,2,7),true,(15617/125000)⟩, ⟨areaIndex (0,2,5),true,(80439/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 17 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [3, 99] ⟨areaIndex (1,2,3),true,(48431/500000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[104, 8, 132, 133, 140, 0, 4],⟨areaIndex (1,2,7),true,(124937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[104, 109, 3, 132, 81, 125, 2],⟨areaIndex (1,7,8),true,(101769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[83, 116, 0, 1, 5, 124, 114],⟨areaIndex (3,4,7),true,(25217/200000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 127, 9],⟨areaIndex (1,2,4),true,(10659/31250)⟩⟩, .support 17 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [0, 104] ⟨areaIndex (1,2,3),true,(96863/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[109, 2, 137, 138, 145, 0, 1],⟨areaIndex (1,2,7),true,(62469/500000)⟩⟩, .regular ⟨.polynomial 18,[0, 4, 120],⟨areaIndex (1,2,8),true,(319707/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(319707/1000000)⟩, ⟨areaIndex (1,2,7),true,(62469/500000)⟩, ⟨areaIndex (1,2,3),true,(96863/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(10659/31250)⟩, ⟨areaIndex (3,4,7),true,(25217/200000)⟩, ⟨areaIndex (1,7,8),true,(101769/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(124937/1000000)⟩, ⟨areaIndex (1,2,3),true,(48431/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,8),true,(319707/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(101769/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(106847/500000)⟩]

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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmStage1
