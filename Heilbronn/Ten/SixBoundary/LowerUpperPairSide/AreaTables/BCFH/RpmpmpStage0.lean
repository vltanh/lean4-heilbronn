module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmpStage0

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) true, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,3,8),false,(75584938217/100000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(47039125221/62500000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(147030451/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(15460874779/62500000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (47039125221/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (147030451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15460874779/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .affine (0,4,5,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (1,4,5,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (3,4,5,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def terms8 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms9 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation12 : Relation := .fan (0,4,5) 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (1,2,8) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (1,8,9) 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .fan (3,4,5) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 9 0 2 5 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 3 1 4 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 8 2 3 4 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (4,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (4,5,9) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (0,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 7 2 4 5 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 7 1 4 5 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   clause8_holds S hs,
   clause9_holds S hs,
   clause10_holds S hs,
   clause11_holds S hs,
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 27, 12],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 19, 13],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[33, 14, 29, 18, 4],⟨areaIndex (3,4,8),true,(1622/15625)⟩⟩, .regular ⟨.polynomial 3,[37, 15, 32, 21, 4],⟨areaIndex (1,5,8),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 16, 41, 22, 2],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 5,[42, 0, 17],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 2, 18],⟨areaIndex (1,4,8),false,(559131/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 21, 19],⟨areaIndex (3,4,5),true,(18113/62500)⟩⟩,
   .support 8 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [41, 1] ⟨areaIndex (1,2,4),true,(126509/1000000)⟩, .regular ⟨.polynomial 9,[3],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2],⟨areaIndex (2,3,5),false,(44387/62500)⟩⟩, .regular ⟨.polynomial 11,[32],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(44387/62500)⟩, ⟨areaIndex (0,2,5),true,(287837/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(126509/1000000)⟩, ⟨areaIndex (3,4,5),true,(18113/62500)⟩, ⟨areaIndex (1,4,8),false,(559131/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(287837/1000000)⟩, ⟨areaIndex (0,5,8),true,(101837/1000000)⟩, ⟨areaIndex (1,5,8),true,(114723/500000)⟩,
   ⟨areaIndex (3,4,8),true,(1622/15625)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (1,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[16, 25, 48, 51, 57, 47, 45],⟨areaIndex (1,2,7),true,(23177/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[17, 26, 49, 52, 56, 43, 38],⟨areaIndex (1,7,9),true,(23177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[16, 26, 10, 41, 59, 22, 21],⟨areaIndex (0,2,8),false,(29813/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[17, 27, 11, 42, 6, 36],⟨areaIndex (2,4,8),true,(232981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[18, 28, 12, 43, 47, 8],⟨areaIndex (3,4,8),true,(26807/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[18, 29, 35, 1, 7, 11],⟨areaIndex (0,5,8),true,(60729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[19, 30, 36, 2, 9, 20],⟨areaIndex (1,4,8),false,(62029/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,3, true⟩,[19, 31, 33, 2, 25, 24],⟨areaIndex (0,3,8),false,(719683/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[57, 2, 32],⟨areaIndex (0,4,5),true,(153729/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 47, 38],⟨areaIndex (1,2,8),true,(60377/200000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 8, 31],⟨areaIndex (1,8,9),true,(60377/200000)⟩⟩, .regular ⟨.polynomial 15,[6, 37, 35],⟨areaIndex (3,4,5),true,(73307/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(73307/250000)⟩, ⟨areaIndex (1,8,9),true,(60377/200000)⟩, ⟨areaIndex (1,2,8),true,(60377/200000)⟩,
   ⟨areaIndex (0,4,5),true,(153729/500000)⟩, ⟨areaIndex (0,3,8),false,(719683/1000000)⟩, ⟨areaIndex (1,4,8),false,(62029/125000)⟩,
   ⟨areaIndex (0,5,8),true,(60729/500000)⟩, ⟨areaIndex (3,4,8),true,(26807/250000)⟩, ⟨areaIndex (2,4,8),true,(232981/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(29813/40000)⟩, ⟨areaIndex (1,7,9),true,(23177/200000)⟩, ⟨areaIndex (1,2,7),true,(23177/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 16,[69, 42, 14, 2, 9],⟨areaIndex (1,2,5),true,(151397/1000000)⟩⟩, .regular ⟨.polynomial 17,[15, 45, 65, 46, 33],⟨areaIndex (2,5,9),true,(12947/125000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 0, 48, 47, 15],⟨areaIndex (2,4,9),true,(2163/20000)⟩⟩, .regular ⟨.polynomial 2,[58, 39, 54, 3, 29],⟨areaIndex (3,4,8),true,(10831/100000)⟩⟩,
   .regular ⟨.polynomial 19,[49, 43, 1, 4, 16],⟨areaIndex (4,5,9),true,(314557/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 44, 2, 1, 17],⟨areaIndex (4,8,9),true,(3409/31250)⟩⟩,
   .regular ⟨.polynomial 21,[20, 42, 9, 48, 31],⟨areaIndex (0,5,8),true,(31917/250000)⟩⟩, .regular ⟨.polynomial 3,[6, 43, 60, 49, 32],⟨areaIndex (1,5,8),true,(235607/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[22, 9, 50, 75, 1, 64, 17],⟨areaIndex (1,5,9),true,(5229/31250)⟩⟩, .regular ⟨.polynomial 23,[62, 55, 4, 68, 0, 57, 22],⟨areaIndex (1,4,9),true,(39993/250000)⟩⟩,
   .regular ⟨.polynomial 24,[49, 52, 7, 48, 56, 46, 22],⟨areaIndex (5,8,9),true,(145927/1000000)⟩⟩, .regular ⟨.polynomial 5,[72, 4, 47],⟨areaIndex (0,4,5),true,(78417/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(78417/250000)⟩, ⟨areaIndex (5,8,9),true,(145927/1000000)⟩, ⟨areaIndex (1,4,9),true,(39993/250000)⟩,
   ⟨areaIndex (1,5,9),true,(5229/31250)⟩, ⟨areaIndex (1,5,8),true,(235607/1000000)⟩, ⟨areaIndex (0,5,8),true,(31917/250000)⟩,
   ⟨areaIndex (4,8,9),true,(3409/31250)⟩, ⟨areaIndex (4,5,9),true,(314557/1000000)⟩, ⟨areaIndex (3,4,8),true,(10831/100000)⟩,
   ⟨areaIndex (2,4,9),true,(2163/20000)⟩, ⟨areaIndex (2,5,9),true,(12947/125000)⟩, ⟨areaIndex (1,2,5),true,(151397/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 7,[8, 50, 48],⟨areaIndex (3,4,5),true,(29431/100000)⟩⟩, .regular ⟨.polynomial 25,[49, 7, 2],⟨areaIndex (4,5,9),true,(69603/200000)⟩⟩,
   .support 8 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [16, 19] ⟨areaIndex (1,2,4),true,(19431/125000)⟩, .regular ⟨.polynomial 9,[3],⟨areaIndex (0,2,5),true,(78417/250000)⟩⟩,
   .regular ⟨.polynomial 10,[3],⟨areaIndex (2,3,5),false,(70569/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[21, 54, 77, 80, 86, 76, 19],⟨areaIndex (1,2,7),true,(14999/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[22, 55, 78, 81, 85, 72, 19],⟨areaIndex (1,7,9),true,(14999/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[45, 55, 11, 70, 4, 64],⟨areaIndex (2,4,8),true,(118017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[46, 56, 12, 71, 75, 7],⟨areaIndex (3,4,8),true,(108653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[47, 57, 13, 72, 11, 7],⟨areaIndex (4,8,9),true,(25403/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[47, 58, 64, 2, 6, 10],⟨areaIndex (0,5,8),true,(66179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[48, 59, 65, 3, 8, 49],⟨areaIndex (1,4,8),false,(493179/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(493179/1000000)⟩, ⟨areaIndex (0,5,8),true,(66179/500000)⟩, ⟨areaIndex (4,8,9),true,(25403/200000)⟩,
   ⟨areaIndex (3,4,8),true,(108653/1000000)⟩, ⟨areaIndex (2,4,8),true,(118017/500000)⟩, ⟨areaIndex (1,7,9),true,(14999/125000)⟩,
   ⟨areaIndex (1,2,7),true,(14999/125000)⟩, ⟨areaIndex (2,3,5),false,(70569/100000)⟩, ⟨areaIndex (0,2,5),true,(78417/250000)⟩,
   ⟨areaIndex (1,2,4),true,(19431/125000)⟩, ⟨areaIndex (4,5,9),true,(69603/200000)⟩, ⟨areaIndex (3,4,5),true,(29431/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 12,[85, 1, 60],⟨areaIndex (0,4,5),true,(159179/500000)⟩⟩, .regular ⟨.polynomial 13,[7, 75, 66],⟨areaIndex (1,2,8),true,(38249/125000)⟩⟩,
   .regular ⟨.polynomial 14,[76, 7, 59],⟨areaIndex (1,8,9),true,(38249/125000)⟩⟩, .regular ⟨.polynomial 15,[6, 65, 63],⟨areaIndex (3,4,5),true,(294653/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[64, 6, 17],⟨areaIndex (4,5,9),true,(182971/500000)⟩⟩, .regular ⟨.polynomial 16,[98, 71, 13, 3, 38],⟨areaIndex (1,2,5),true,(40897/250000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 27, 94, 75, 62],⟨areaIndex (2,5,9),true,(27923/250000)⟩⟩, .regular ⟨.polynomial 18,[79, 0, 77, 76, 14],⟨areaIndex (2,4,9),true,(55101/500000)⟩⟩,
   .regular ⟨.polynomial 2,[87, 68, 83, 4, 58],⟨areaIndex (3,4,8),true,(108761/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 69, 8, 75, 58],⟨areaIndex (0,5,8),true,(133843/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 70, 87, 76, 59],⟨areaIndex (1,5,8),true,(236893/1000000)⟩⟩, .regular ⟨.polynomial 27,[86, 24, 8, 71, 58],⟨areaIndex (4,8,9),true,(135741/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(135741/1000000)⟩, ⟨areaIndex (1,5,8),true,(236893/1000000)⟩, ⟨areaIndex (0,5,8),true,(133843/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(108761/1000000)⟩, ⟨areaIndex (2,4,9),true,(55101/500000)⟩, ⟨areaIndex (2,5,9),true,(27923/250000)⟩,
   ⟨areaIndex (1,2,5),true,(40897/250000)⟩, ⟨areaIndex (4,5,9),true,(182971/500000)⟩, ⟨areaIndex (3,4,5),true,(294653/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(38249/125000)⟩, ⟨areaIndex (1,2,8),true,(38249/125000)⟩, ⟨areaIndex (0,4,5),true,(159179/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[20, 9, 78, 103, 2, 92, 45],⟨areaIndex (1,5,9),true,(180289/1000000)⟩⟩, .regular ⟨.polynomial 23,[90, 83, 8, 96, 0, 85, 20],⟨areaIndex (1,4,9),true,(8497/50000)⟩⟩,
   .regular ⟨.polynomial 24,[77, 80, 6, 76, 84, 74, 50],⟨areaIndex (5,8,9),true,(146551/1000000)⟩⟩, .regular ⟨.polynomial 5,[100, 5, 75],⟨areaIndex (0,4,5),true,(319843/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 78, 76],⟨areaIndex (3,4,5),true,(294761/1000000)⟩⟩, .regular ⟨.polynomial 25,[77, 5, 2],⟨areaIndex (4,5,9),true,(93823/250000)⟩⟩,
   .support 8 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [16, 18] ⟨areaIndex (1,2,4),true,(39619/250000)⟩, .regular ⟨.polynomial 9,[3],⟨areaIndex (0,2,5),true,(319843/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3],⟨areaIndex (2,3,5),false,(705239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[49, 82, 105, 108, 114, 104, 19],⟨areaIndex (1,2,7),true,(120523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[50, 83, 106, 109, 113, 100, 19],⟨areaIndex (1,7,9),true,(120523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[73, 83, 12, 98, 4, 92],⟨areaIndex (2,4,8),true,(118177/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(118177/500000)⟩, ⟨areaIndex (1,7,9),true,(120523/1000000)⟩, ⟨areaIndex (1,2,7),true,(120523/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(705239/1000000)⟩, ⟨areaIndex (0,2,5),true,(319843/1000000)⟩, ⟨areaIndex (1,2,4),true,(39619/250000)⟩,
   ⟨areaIndex (4,5,9),true,(93823/250000)⟩, ⟨areaIndex (3,4,5),true,(294761/1000000)⟩, ⟨areaIndex (0,4,5),true,(319843/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(146551/1000000)⟩, ⟨areaIndex (1,4,9),true,(8497/50000)⟩, ⟨areaIndex (1,5,9),true,(180289/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[74, 84, 13, 99, 103, 7],⟨areaIndex (3,4,8),true,(27199/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[75, 85, 14, 100, 11, 7],⟨areaIndex (4,8,9),true,(136699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[75, 86, 92, 2, 6, 10],⟨areaIndex (0,5,8),true,(33741/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[76, 87, 93, 3, 8, 77],⟨areaIndex (1,4,8),false,(492859/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[113, 1, 88],⟨areaIndex (0,4,5),true,(80241/250000)⟩⟩, .regular ⟨.polynomial 13,[7, 103, 94],⟨areaIndex (1,2,8),true,(306523/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[104, 7, 87],⟨areaIndex (1,8,9),true,(306523/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 93, 91],⟨areaIndex (3,4,5),true,(73699/250000)⟩⟩,
   .regular ⟨.polynomial 26,[92, 6, 17],⟨areaIndex (4,5,9),true,(301/800)⟩⟩, .regular ⟨.polynomial 16,[126, 99, 13, 3, 66],⟨areaIndex (1,2,5),true,(166351/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 26, 122, 103, 90],⟨areaIndex (2,5,9),true,(56597/500000)⟩⟩, .regular ⟨.polynomial 18,[107, 0, 105, 104, 14],⟨areaIndex (2,4,9),true,(4421/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(4421/40000)⟩, ⟨areaIndex (2,5,9),true,(56597/500000)⟩, ⟨areaIndex (1,2,5),true,(166351/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(301/800)⟩, ⟨areaIndex (3,4,5),true,(73699/250000)⟩, ⟨areaIndex (1,8,9),true,(306523/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(306523/1000000)⟩, ⟨areaIndex (0,4,5),true,(80241/250000)⟩, ⟨areaIndex (1,4,8),false,(492859/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(33741/250000)⟩, ⟨areaIndex (4,8,9),true,(136699/1000000)⟩, ⟨areaIndex (3,4,8),true,(27199/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 2,[115, 96, 111, 4, 86],⟨areaIndex (3,4,8),true,(108807/1000000)⟩⟩, .regular ⟨.polynomial 28,[112, 4, 23, 97, 87],⟨areaIndex (4,8,9),true,(68501/500000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 98, 9, 104, 87],⟨areaIndex (0,5,8),true,(135319/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 99, 116, 105, 88],⟨areaIndex (1,5,8),true,(3706/15625)⟩⟩,
   .regular ⟨.polynomial 22,[20, 9, 106, 131, 1, 120, 73],⟨areaIndex (1,5,9),true,(45809/250000)⟩⟩, .regular ⟨.polynomial 23,[118, 111, 8, 124, 0, 113, 20],⟨areaIndex (1,4,9),true,(85951/500000)⟩⟩,
   .regular ⟨.polynomial 24,[105, 108, 6, 104, 112, 102, 78],⟨areaIndex (5,8,9),true,(146649/1000000)⟩⟩, .regular ⟨.polynomial 5,[128, 4, 103],⟨areaIndex (0,4,5),true,(321319/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 106, 104],⟨areaIndex (3,4,5),true,(294807/1000000)⟩⟩, .regular ⟨.polynomial 25,[105, 7, 2],⟨areaIndex (4,5,9),true,(376651/1000000)⟩⟩,
   .support 8 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [16, 18] ⟨areaIndex (1,2,4),true,(79423/500000)⟩, .regular ⟨.polynomial 9,[3],⟨areaIndex (0,2,5),true,(321319/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(321319/1000000)⟩, ⟨areaIndex (1,2,4),true,(79423/500000)⟩, ⟨areaIndex (4,5,9),true,(376651/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(294807/1000000)⟩, ⟨areaIndex (0,4,5),true,(321319/1000000)⟩, ⟨areaIndex (5,8,9),true,(146649/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(85951/500000)⟩, ⟨areaIndex (1,5,9),true,(45809/250000)⟩, ⟨areaIndex (1,5,8),true,(3706/15625)⟩,
   ⟨areaIndex (0,5,8),true,(135319/1000000)⟩, ⟨areaIndex (4,8,9),true,(68501/500000)⟩, ⟨areaIndex (3,4,8),true,(108807/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[3],⟨areaIndex (2,3,5),false,(705193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[77, 110, 133, 136, 142, 132, 19],⟨areaIndex (1,2,7),true,(7537/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[78, 111, 134, 137, 141, 128, 19],⟨areaIndex (1,7,9),true,(7537/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[101, 111, 11, 126, 4, 120],⟨areaIndex (2,4,8),true,(236393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[102, 112, 12, 127, 131, 7],⟨areaIndex (3,4,8),true,(10881/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[103, 113, 13, 128, 11, 7],⟨areaIndex (4,8,9),true,(17167/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[103, 114, 120, 2, 6, 10],⟨areaIndex (0,5,8),true,(135587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[104, 115, 121, 3, 8, 105],⟨areaIndex (1,4,8),false,(24641/50000)⟩⟩,
   .regular ⟨.polynomial 12,[141, 1, 116],⟨areaIndex (0,4,5),true,(321587/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 131, 122],⟨areaIndex (1,2,8),true,(9581/31250)⟩⟩,
   .regular ⟨.polynomial 14,[132, 7, 115],⟨areaIndex (1,8,9),true,(9581/31250)⟩⟩, .regular ⟨.polynomial 15,[6, 121, 119],⟨areaIndex (3,4,5),true,(29481/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(29481/100000)⟩, ⟨areaIndex (1,8,9),true,(9581/31250)⟩, ⟨areaIndex (1,2,8),true,(9581/31250)⟩,
   ⟨areaIndex (0,4,5),true,(321587/1000000)⟩, ⟨areaIndex (1,4,8),false,(24641/50000)⟩, ⟨areaIndex (0,5,8),true,(135587/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(17167/125000)⟩, ⟨areaIndex (3,4,8),true,(10881/100000)⟩, ⟨areaIndex (2,4,8),true,(236393/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(7537/62500)⟩, ⟨areaIndex (1,2,7),true,(7537/62500)⟩, ⟨areaIndex (2,3,5),false,(705193/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 26,[120, 6, 17],⟨areaIndex (4,5,9),true,(75397/200000)⟩⟩, .regular ⟨.polynomial 16,[154, 127, 13, 3, 94],⟨areaIndex (1,2,5),true,(41747/250000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 26, 150, 131, 118],⟨areaIndex (2,5,9),true,(14187/125000)⟩⟩, .regular ⟨.polynomial 18,[135, 0, 133, 132, 14],⟨areaIndex (2,4,9),true,(110583/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[143, 124, 139, 4, 114],⟨areaIndex (3,4,8),true,(108811/1000000)⟩⟩, .regular ⟨.polynomial 28,[140, 4, 23, 125, 115],⟨areaIndex (4,8,9),true,(137441/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 126, 9, 132, 115],⟨areaIndex (0,5,8),true,(16959/125000)⟩⟩, .regular ⟨.polynomial 3,[5, 127, 144, 133, 116],⟨areaIndex (1,5,8),true,(237251/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[20, 9, 134, 159, 1, 148, 101],⟨areaIndex (1,5,9),true,(183917/1000000)⟩⟩, .regular ⟨.polynomial 23,[146, 139, 8, 152, 0, 141, 20],⟨areaIndex (1,4,9),true,(1377/8000)⟩⟩,
   .regular ⟨.polynomial 24,[133, 136, 6, 132, 140, 130, 106],⟨areaIndex (5,8,9),true,(146667/1000000)⟩⟩, .regular ⟨.polynomial 5,[156, 4, 131],⟨areaIndex (0,4,5),true,(40209/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(40209/125000)⟩, ⟨areaIndex (5,8,9),true,(146667/1000000)⟩, ⟨areaIndex (1,4,9),true,(1377/8000)⟩,
   ⟨areaIndex (1,5,9),true,(183917/1000000)⟩, ⟨areaIndex (1,5,8),true,(237251/1000000)⟩, ⟨areaIndex (0,5,8),true,(16959/125000)⟩,
   ⟨areaIndex (4,8,9),true,(137441/1000000)⟩, ⟨areaIndex (3,4,8),true,(108811/1000000)⟩, ⟨areaIndex (2,4,9),true,(110583/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(14187/125000)⟩, ⟨areaIndex (1,2,5),true,(41747/250000)⟩, ⟨areaIndex (4,5,9),true,(75397/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 7,[7, 134, 132],⟨areaIndex (3,4,5),true,(294811/1000000)⟩⟩, .regular ⟨.polynomial 25,[133, 7, 2],⟨areaIndex (4,5,9),true,(94277/250000)⟩⟩,
   .support 8 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [16, 18] ⟨areaIndex (1,2,4),true,(79447/500000)⟩, .regular ⟨.polynomial 9,[3],⟨areaIndex (0,2,5),true,(40209/125000)⟩⟩,
   .regular ⟨.polynomial 10,[3],⟨areaIndex (2,3,5),false,(705189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[105, 138, 161, 164, 170, 160, 19],⟨areaIndex (1,2,7),true,(120601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[106, 139, 162, 165, 169, 156, 19],⟨areaIndex (1,7,9),true,(120601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[129, 139, 11, 154, 4, 148],⟨areaIndex (2,4,8),true,(118199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[130, 140, 12, 155, 18, 129],⟨areaIndex (2,5,8),false,(491961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[131, 141, 13, 156, 11, 7],⟨areaIndex (4,8,9),true,(4297/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[131, 142, 148, 2, 6, 10],⟨areaIndex (0,5,8),true,(16967/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[132, 143, 149, 3, 8, 133],⟨areaIndex (1,4,8),false,(98563/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(98563/200000)⟩, ⟨areaIndex (0,5,8),true,(16967/125000)⟩, ⟨areaIndex (4,8,9),true,(4297/31250)⟩,
   ⟨areaIndex (2,5,8),false,(491961/1000000)⟩, ⟨areaIndex (2,4,8),true,(118199/500000)⟩, ⟨areaIndex (1,7,9),true,(120601/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(120601/1000000)⟩, ⟨areaIndex (2,3,5),false,(705189/1000000)⟩, ⟨areaIndex (0,2,5),true,(40209/125000)⟩,
   ⟨areaIndex (1,2,4),true,(79447/500000)⟩, ⟨areaIndex (4,5,9),true,(94277/250000)⟩, ⟨areaIndex (3,4,5),true,(294811/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 142, 149, 151, 156, 11, 19],⟨areaIndex (3,4,7),true,(145789/1000000)⟩⟩, .regular ⟨.polynomial 29,[172, 171, 0],⟨areaIndex (0,3,4),true,(331789/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[171, 3, 146],⟨areaIndex (0,4,5),true,(40217/125000)⟩⟩, .regular ⟨.polynomial 13,[9, 161, 152],⟨areaIndex (1,2,8),true,(306601/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[162, 9, 145],⟨areaIndex (1,8,9),true,(306601/1000000)⟩⟩, .regular ⟨.polynomial 26,[149, 7, 18],⟨areaIndex (4,5,9),true,(377171/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[183, 156, 14, 2, 123],⟨areaIndex (1,2,5),true,(167137/1000000)⟩⟩, .regular ⟨.polynomial 17,[15, 27, 179, 160, 147],⟨areaIndex (2,5,9),true,(113561/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[164, 0, 162, 161, 15],⟨areaIndex (2,4,9),true,(55297/500000)⟩⟩, .regular ⟨.polynomial 30,[183, 156, 7, 163, 129],⟨areaIndex (0,3,9),true,(8801/50000)⟩⟩,
   .regular ⟨.polynomial 31,[165, 157, 164, 21, 130],⟨areaIndex (3,5,9),true,(10801/50000)⟩⟩, .regular ⟨.polynomial 28,[170, 5, 25, 155, 145],⟨areaIndex (4,8,9),true,(34381/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(34381/250000)⟩, ⟨areaIndex (3,5,9),true,(10801/50000)⟩, ⟨areaIndex (0,3,9),true,(8801/50000)⟩,
   ⟨areaIndex (2,4,9),true,(55297/500000)⟩, ⟨areaIndex (2,5,9),true,(113561/1000000)⟩, ⟨areaIndex (1,2,5),true,(167137/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(377171/1000000)⟩, ⟨areaIndex (1,8,9),true,(306601/1000000)⟩, ⟨areaIndex (1,2,8),true,(306601/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(40217/125000)⟩, ⟨areaIndex (0,3,4),true,(331789/1000000)⟩, ⟨areaIndex (3,4,7),true,(145789/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[20, 156, 9, 162, 145],⟨areaIndex (0,5,8),true,(33939/250000)⟩⟩, .regular ⟨.polynomial 3,[6, 157, 174, 163, 146],⟨areaIndex (1,5,8),true,(237267/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[22, 9, 164, 189, 1, 178, 131],⟨areaIndex (1,5,9),true,(184077/1000000)⟩⟩, .regular ⟨.polynomial 23,[176, 169, 9, 182, 0, 171, 22],⟨areaIndex (1,4,9),true,(172177/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[163, 166, 7, 162, 170, 160, 136],⟨areaIndex (5,8,9),true,(14667/100000)⟩⟩, .regular ⟨.polynomial 5,[186, 4, 161],⟨areaIndex (0,4,5),true,(80439/250000)⟩⟩,
   .regular ⟨.polynomial 25,[162, 6, 1],⟨areaIndex (4,5,9),true,(188597/500000)⟩⟩, .regular ⟨.polynomial 9,[1],⟨areaIndex (0,2,5),true,(80439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[132, 165, 188, 191, 197, 187, 16],⟨areaIndex (1,2,7),true,(60301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[133, 166, 189, 192, 196, 183, 16],⟨areaIndex (1,7,9),true,(60301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[156, 166, 8, 181, 15, 155],⟨areaIndex (2,5,8),false,(245973/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[157, 167, 9, 182, 185, 170, 12],⟨areaIndex (3,8,9),true,(131933/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(131933/1000000)⟩, ⟨areaIndex (2,5,8),false,(245973/500000)⟩, ⟨areaIndex (1,7,9),true,(60301/500000)⟩,
   ⟨areaIndex (1,2,7),true,(60301/500000)⟩, ⟨areaIndex (0,2,5),true,(80439/250000)⟩, ⟨areaIndex (4,5,9),true,(188597/500000)⟩,
   ⟨areaIndex (0,4,5),true,(80439/250000)⟩, ⟨areaIndex (5,8,9),true,(14667/100000)⟩, ⟨areaIndex (1,4,9),true,(172177/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(184077/1000000)⟩, ⟨areaIndex (1,5,8),true,(237267/1000000)⟩, ⟨areaIndex (0,5,8),true,(33939/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[158, 168, 10, 183, 8, 5],⟨areaIndex (4,8,9),true,(137537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[158, 169, 175, 29, 5, 7],⟨areaIndex (0,5,8),true,(135771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[3, 168, 175, 177, 180, 15, 2],⟨areaIndex (3,7,9),true,(3863/31250)⟩⟩, .regular ⟨.polynomial 12,[196, 1, 171],⟨areaIndex (0,4,5),true,(321771/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 186, 177],⟨areaIndex (1,2,8),true,(153301/500000)⟩⟩, .regular ⟨.polynomial 14,[187, 7, 170],⟨areaIndex (1,8,9),true,(153301/500000)⟩⟩,
   .regular ⟨.polynomial 26,[174, 5, 13],⟨areaIndex (4,5,9),true,(377207/1000000)⟩⟩, .regular ⟨.polynomial 16,[208, 181, 11, 2, 148],⟨areaIndex (1,2,5),true,(41793/250000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 23, 204, 185, 172],⟨areaIndex (2,5,9),true,(14197/125000)⟩⟩, .regular ⟨.polynomial 18,[189, 0, 187, 186, 40],⟨areaIndex (2,4,9),true,(110597/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[193, 3, 18, 178, 168],⟨areaIndex (4,8,9),true,(137541/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 179, 7, 185, 168],⟨areaIndex (0,5,8),true,(4243/31250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(4243/31250)⟩, ⟨areaIndex (4,8,9),true,(137541/1000000)⟩, ⟨areaIndex (2,4,9),true,(110597/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(14197/125000)⟩, ⟨areaIndex (1,2,5),true,(41793/250000)⟩, ⟨areaIndex (4,5,9),true,(377207/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(153301/500000)⟩, ⟨areaIndex (1,2,8),true,(153301/500000)⟩, ⟨areaIndex (0,4,5),true,(321771/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(3863/31250)⟩, ⟨areaIndex (0,5,8),true,(135771/1000000)⟩, ⟨areaIndex (4,8,9),true,(137537/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 3,[4, 180, 197, 186, 169],⟨areaIndex (1,5,8),true,(237271/1000000)⟩⟩, .regular ⟨.polynomial 32,[190, 195, 181, 16, 187, 197, 167],⟨areaIndex (1,5,7),true,(199587/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 8, 188, 213, 2, 202, 155],⟨areaIndex (1,5,9),true,(92057/500000)⟩⟩, .regular ⟨.polynomial 23,[200, 193, 8, 206, 0, 195, 46],⟨areaIndex (1,4,9),true,(43047/250000)⟩⟩,
   .regular ⟨.polynomial 33,[201, 189, 184, 19, 199, 191, 171],⟨areaIndex (2,4,7),true,(199587/1000000)⟩⟩, .regular ⟨.polynomial 24,[188, 191, 7, 187, 195, 185, 161],⟨areaIndex (5,8,9),true,(146671/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[211, 6, 186],⟨areaIndex (0,4,5),true,(20111/62500)⟩⟩, .regular ⟨.polynomial 25,[187, 8, 1],⟨areaIndex (4,5,9),true,(94303/250000)⟩⟩,
   .regular ⟨.polynomial 9,[1],⟨areaIndex (0,2,5),true,(20111/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[179, 189, 8, 204, 5, 1],⟨areaIndex (4,8,9),true,(17193/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[179, 190, 196, 50, 1, 3],⟨areaIndex (0,5,8),true,(6789/50000)⟩⟩, .regular ⟨.polynomial 12,[216, 0, 191],⟨areaIndex (0,4,5),true,(16089/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(16089/50000)⟩, ⟨areaIndex (0,5,8),true,(6789/50000)⟩, ⟨areaIndex (4,8,9),true,(17193/125000)⟩,
   ⟨areaIndex (0,2,5),true,(20111/62500)⟩, ⟨areaIndex (4,5,9),true,(94303/250000)⟩, ⟨areaIndex (0,4,5),true,(20111/62500)⟩,
   ⟨areaIndex (5,8,9),true,(146671/1000000)⟩, ⟨areaIndex (2,4,7),true,(199587/1000000)⟩, ⟨areaIndex (1,4,9),true,(43047/250000)⟩,
   ⟨areaIndex (1,5,9),true,(92057/500000)⟩, ⟨areaIndex (1,5,7),true,(199587/1000000)⟩, ⟨areaIndex (1,5,8),true,(237271/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[192, 2, 6],⟨areaIndex (4,5,9),true,(75443/200000)⟩⟩, .regular ⟨.polynomial 16,[226, 199, 4, 20, 166],⟨areaIndex (1,2,5),true,(8359/50000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 194, 2, 200, 183],⟨areaIndex (0,5,8),true,(135781/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 195, 212, 201, 184],⟨areaIndex (1,5,8),true,(29659/125000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 22, 202, 227, 1, 216, 169],⟨areaIndex (1,5,9),true,(184123/1000000)⟩⟩, .regular ⟨.polynomial 23,[214, 207, 4, 220, 0, 209, 60],⟨areaIndex (1,4,9),true,(172191/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[223, 3, 198],⟨areaIndex (0,4,5),true,(321781/1000000)⟩⟩, .regular ⟨.polynomial 9,[0],⟨areaIndex (0,2,5),true,(321781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[190, 200, 4, 215, 2, 7],⟨areaIndex (4,8,9),true,(27509/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[190, 201, 207, 61, 1, 2],⟨areaIndex (0,5,8),true,(67891/500000)⟩⟩,
   .regular ⟨.polynomial 12,[227, 0, 202],⟨areaIndex (0,4,5),true,(160891/500000)⟩⟩, .regular ⟨.polynomial 26,[203, 2, 17],⟨areaIndex (4,5,9),true,(5894/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(5894/15625)⟩, ⟨areaIndex (0,4,5),true,(160891/500000)⟩, ⟨areaIndex (0,5,8),true,(67891/500000)⟩,
   ⟨areaIndex (4,8,9),true,(27509/200000)⟩, ⟨areaIndex (0,2,5),true,(321781/1000000)⟩, ⟨areaIndex (0,4,5),true,(321781/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(172191/1000000)⟩, ⟨areaIndex (1,5,9),true,(184123/1000000)⟩, ⟨areaIndex (1,5,8),true,(29659/125000)⟩,
   ⟨areaIndex (0,5,8),true,(135781/1000000)⟩, ⟨areaIndex (1,2,5),true,(8359/50000)⟩, ⟨areaIndex (4,5,9),true,(75443/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 9,[1],⟨areaIndex (0,2,5),true,(160891/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,5, true⟩,[61, 204, 219, 221, 237, 2, 3],⟨areaIndex (0,5,7),true,(144247/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(144247/1000000)⟩, ⟨areaIndex (0,2,5),true,(160891/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(160891/500000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(8801/50000)⟩, ⟨areaIndex (0,5,7),true,(144247/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(67891/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(60301/500000)⟩,
   ⟨areaIndex (1,2,8),true,(153301/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(199587/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(705189/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(199587/1000000)⟩, ⟨areaIndex (2,4,8),true,(118199/500000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(294811/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(10801/50000)⟩, ⟨areaIndex (3,7,9),true,(3863/31250)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(5894/15625)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmpStage0
