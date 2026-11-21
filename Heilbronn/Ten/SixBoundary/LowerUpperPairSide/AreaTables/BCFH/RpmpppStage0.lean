module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpppStage0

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
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,4,7) true, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(119993903/125000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(786373165853/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(147030451/1000000000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(15460874779/62500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15460874779/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 7 0 1 3 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 7 0 3 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 1 4 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,2,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (4,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 0 3 1 2 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 1 8 0 2 3 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 8 0 3 5 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,2,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,3,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,2,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,2,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 7 1 3 5 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 3 5 1 2 4 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,2,3,5)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 5 1 3 4 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,3,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 38, 14],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 38, 14],⟨areaIndex (0,5,8),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 28, 13],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[43, 17, 41, 26, 8],⟨areaIndex (2,3,7),true,(37937/250000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 27, 43, 37, 7],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 5,[0, 18, 44, 24, 6],⟨areaIndex (0,5,8),true,(214333/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 17, 34, 25, 6],⟨areaIndex (1,5,8),true,(114723/500000)⟩⟩, .regular ⟨.polynomial 7,[28, 20, 26, 24, 8],⟨areaIndex (4,5,8),true,(11783/125000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 20, 44, 22, 7],⟨areaIndex (3,4,7),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 9,[52, 29, 48, 41, 50, 5, 12],⟨areaIndex (0,2,7),true,(1463/15625)⟩⟩,
   .regular ⟨.polynomial 10,[49, 28, 23, 0, 47, 30, 8],⟨areaIndex (2,3,7),true,(12201/62500)⟩⟩, .regular ⟨.polynomial 11,[39, 29, 3, 43, 37, 31, 8],⟨areaIndex (2,4,7),true,(9739/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(9739/50000)⟩, ⟨areaIndex (2,3,7),true,(12201/62500)⟩, ⟨areaIndex (0,2,7),true,(1463/15625)⟩,
   ⟨areaIndex (3,4,7),true,(51063/500000)⟩, ⟨areaIndex (4,5,8),true,(11783/125000)⟩, ⟨areaIndex (1,5,8),true,(114723/500000)⟩,
   ⟨areaIndex (0,5,8),true,(214333/1000000)⟩, ⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (2,3,7),true,(37937/250000)⟩,
   ⟨areaIndex (1,5,8),false,(509577/1000000)⟩, ⟨areaIndex (0,5,8),false,(508137/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[36, 21, 29, 30, 35, 22, 12],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 13,[51, 49, 4],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 8, 27],⟨areaIndex (0,3,8),false,(143201/250000)⟩⟩, .regular ⟨.polynomial 15,[50, 9, 7],⟨areaIndex (0,4,5),true,(401597/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 9, 29],⟨areaIndex (1,3,8),false,(26709/40000)⟩⟩, .regular ⟨.polynomial 17,[19, 10, 9],⟨areaIndex (1,4,8),false,(557867/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[31, 5, 27],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 19,[11, 29, 28],⟨areaIndex (4,5,7),true,(35033/125000)⟩⟩,
   .support 20 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [51, 2] ⟨areaIndex (1,2,4),true,(63427/500000)⟩, .support 21 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [52, 4] ⟨areaIndex (1,2,3),true,(96893/1000000)⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (0,2,5),true,(401597/1000000)⟩⟩, .regular ⟨.polynomial 23,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(401597/1000000)⟩, ⟨areaIndex (1,2,3),true,(96893/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(63427/500000)⟩, ⟨areaIndex (4,5,7),true,(35033/125000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩,
   ⟨areaIndex (1,4,8),false,(557867/1000000)⟩, ⟨areaIndex (1,3,8),false,(26709/40000)⟩, ⟨areaIndex (0,4,5),true,(401597/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(143201/250000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[45],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[31, 43, 59, 15, 11, 49, 41],⟨areaIndex (3,4,7),true,(119083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[11, 13, 60, 64, 70, 4, 57],⟨areaIndex (1,2,7),true,(12383/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[29, 19, 20, 53, 71, 35, 34],⟨areaIndex (0,2,8),false,(92991/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[30, 20, 21, 54, 6, 52, 51],⟨areaIndex (2,3,8),true,(291467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[31, 21, 22, 55, 8, 50],⟨areaIndex (2,4,8),true,(583/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[6, 43, 49, 1, 70, 35],⟨areaIndex (0,3,8),false,(49379/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[7, 44, 50, 2, 8, 70],⟨areaIndex (0,5,8),true,(254657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[8, 45, 51, 3, 10, 35],⟨areaIndex (1,3,8),false,(143531/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[9, 46, 52, 4, 12, 63, 35],⟨areaIndex (1,4,8),false,(46177/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[10, 47, 53, 5, 55, 51],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[35, 15, 55, 23, 79, 77, 76],⟨areaIndex (0,1,7),true,(112621/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(112621/1000000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (1,4,8),false,(46177/100000)⟩,
   ⟨areaIndex (1,3,8),false,(143531/250000)⟩, ⟨areaIndex (0,5,8),true,(254657/1000000)⟩, ⟨areaIndex (0,3,8),false,(49379/100000)⟩,
   ⟨areaIndex (2,4,8),true,(583/2500)⟩, ⟨areaIndex (2,3,8),true,(291467/1000000)⟩, ⟨areaIndex (0,2,8),false,(92991/125000)⟩,
   ⟨areaIndex (1,2,7),true,(12383/100000)⟩, ⟨areaIndex (3,4,7),true,(119083/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[36, 1, 55, 6, 80, 78, 77],⟨areaIndex (0,1,8),true,(18983/125000)⟩⟩, .regular ⟨.polynomial 25,[55, 24],⟨areaIndex (2,3,5),true,(139073/200000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 74, 65],⟨areaIndex (0,1,4),true,(298621/1000000)⟩⟩, .regular ⟨.polynomial 27,[77, 75, 13],⟨areaIndex (0,3,4),true,(305083/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[75, 8, 5],⟨areaIndex (0,4,5),true,(6991/15625)⟩⟩, .regular ⟨.polynomial 29,[14, 66, 59],⟨areaIndex (1,2,8),true,(30983/100000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 68, 7],⟨areaIndex (1,5,8),false,(50281/100000)⟩⟩, .regular ⟨.polynomial 30,[8, 53, 52],⟨areaIndex (4,5,7),true,(285767/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[88, 63, 21, 2, 16],⟨areaIndex (1,2,5),true,(101067/500000)⟩⟩, .regular ⟨.polynomial 6,[0, 10, 73, 64, 45],⟨areaIndex (1,5,8),true,(242511/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[64, 89, 71, 86, 4, 84, 15],⟨areaIndex (1,2,7),true,(33353/250000)⟩⟩, .regular ⟨.polynomial 33,[87, 72, 36, 10, 85, 5, 14],⟨areaIndex (0,2,7),true,(17737/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(17737/125000)⟩, ⟨areaIndex (1,2,7),true,(33353/250000)⟩, ⟨areaIndex (1,5,8),true,(242511/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(101067/500000)⟩, ⟨areaIndex (4,5,7),true,(285767/1000000)⟩, ⟨areaIndex (1,5,8),false,(50281/100000)⟩,
   ⟨areaIndex (1,2,8),true,(30983/100000)⟩, ⟨areaIndex (0,4,5),true,(6991/15625)⟩, ⟨areaIndex (0,3,4),true,(305083/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(298621/1000000)⟩, ⟨areaIndex (2,3,5),true,(139073/200000)⟩, ⟨areaIndex (0,1,8),true,(18983/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[87, 73, 29, 11, 86, 2, 15],⟨areaIndex (0,5,7),true,(113083/500000)⟩⟩, .regular ⟨.polynomial 11,[77, 67, 14, 2, 75, 69, 6],⟨areaIndex (2,4,7),true,(103219/500000)⟩⟩,
   .regular ⟨.polynomial 12,[74, 59, 67, 68, 12, 60, 50],⟨areaIndex (3,7,8),true,(95659/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 85, 69],⟨areaIndex (0,2,8),true,(40987/125000)⟩⟩,
   .regular ⟨.polynomial 36,[90, 86, 1],⟨areaIndex (0,3,8),true,(281659/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 78, 71],⟨areaIndex (1,2,8),true,(79853/250000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 3, 63],⟨areaIndex (3,5,7),true,(281659/1000000)⟩⟩, .support 20 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [1, 21] ⟨areaIndex (1,2,4),true,(175233/1000000)⟩,
   .support 21 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 23] ⟨areaIndex (1,2,3),true,(17519/125000)⟩, .regular ⟨.polynomial 22,[16],⟨areaIndex (0,2,5),true,(6991/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[30, 76, 92, 10, 18, 82, 74],⟨areaIndex (3,4,7),true,(122691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[64, 4, 10, 97, 102, 88],⟨areaIndex (1,3,7),true,(24341/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(24341/200000)⟩, ⟨areaIndex (3,4,7),true,(122691/1000000)⟩, ⟨areaIndex (0,2,5),true,(6991/15625)⟩,
   ⟨areaIndex (1,2,3),true,(17519/125000)⟩, ⟨areaIndex (1,2,4),true,(175233/1000000)⟩, ⟨areaIndex (3,5,7),true,(281659/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(79853/250000)⟩, ⟨areaIndex (0,3,8),true,(281659/1000000)⟩, ⟨areaIndex (0,2,8),true,(40987/125000)⟩,
   ⟨areaIndex (3,7,8),true,(95659/1000000)⟩, ⟨areaIndex (2,4,7),true,(103219/500000)⟩, ⟨areaIndex (0,5,7),true,(113083/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[65, 73, 28, 7, 2, 36],⟨areaIndex (2,5,8),false,(473629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[30, 10, 95, 99, 105, 4, 7],⟨areaIndex (1,2,7),true,(72261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[64, 27, 16, 88, 106, 70, 69],⟨areaIndex (0,2,8),false,(184461/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[65, 28, 17, 89, 6, 87, 25],⟨areaIndex (2,3,8),true,(303471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[66, 29, 18, 90, 8, 85],⟨areaIndex (2,4,8),true,(119733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[41, 78, 84, 1, 7, 104],⟨areaIndex (0,5,8),true,(64839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[42, 79, 85, 2, 9, 69],⟨areaIndex (1,3,8),false,(71211/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[43, 80, 86, 3, 11, 97, 69],⟨areaIndex (1,4,8),false,(456809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[68, 24, 88, 18, 112, 29, 109],⟨areaIndex (0,1,7),true,(114691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[69, 34, 88, 4, 113, 30, 110],⟨areaIndex (0,1,8),true,(79037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[9, 79, 88, 90, 12, 18],⟨areaIndex (0,2,7),true,(76119/500000)⟩⟩, .regular ⟨.polynomial 25,[89, 20],⟨areaIndex (2,3,5),true,(695509/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(695509/1000000)⟩, ⟨areaIndex (0,2,7),true,(76119/500000)⟩, ⟨areaIndex (0,1,8),true,(79037/500000)⟩,
   ⟨areaIndex (0,1,7),true,(114691/1000000)⟩, ⟨areaIndex (1,4,8),false,(456809/1000000)⟩, ⟨areaIndex (1,3,8),false,(71211/125000)⟩,
   ⟨areaIndex (0,5,8),true,(64839/250000)⟩, ⟨areaIndex (2,4,8),true,(119733/500000)⟩, ⟨areaIndex (2,3,8),true,(303471/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(184461/250000)⟩, ⟨areaIndex (1,2,7),true,(72261/500000)⟩, ⟨areaIndex (2,5,8),false,(473629/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[3, 108, 99],⟨areaIndex (0,1,4),true,(300691/1000000)⟩⟩, .regular ⟨.polynomial 38,[2, 107, 91],⟨areaIndex (0,2,8),true,(169119/500000)⟩⟩,
   .regular ⟨.polynomial 27,[112, 110, 15],⟨areaIndex (0,3,4),true,(308691/1000000)⟩⟩, .regular ⟨.polynomial 28,[110, 9, 40],⟨areaIndex (0,4,5),true,(452123/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 101, 94],⟨areaIndex (1,2,8),true,(165261/500000)⟩⟩, .regular ⟨.polynomial 39,[17, 102, 26],⟨areaIndex (1,3,8),true,(77591/250000)⟩⟩,
   .regular ⟨.polynomial 31,[122, 97, 20, 1, 15],⟨areaIndex (1,2,5),true,(29449/125000)⟩⟩, .regular ⟨.polynomial 40,[21, 97, 5, 99, 18],⟨areaIndex (0,2,7),true,(154269/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 45, 108, 99, 80],⟨areaIndex (1,5,8),true,(246297/1000000)⟩⟩, .regular ⟨.polynomial 34,[120, 106, 26, 11, 119, 0, 14],⟨areaIndex (0,5,7),true,(115827/500000)⟩⟩,
   .regular ⟨.polynomial 41,[111, 100, 95, 20, 4, 102, 39],⟨areaIndex (2,3,7),true,(106249/500000)⟩⟩, .regular ⟨.polynomial 11,[111, 101, 48, 21, 109, 103, 40],⟨areaIndex (2,4,7),true,(104321/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(104321/500000)⟩, ⟨areaIndex (2,3,7),true,(106249/500000)⟩, ⟨areaIndex (0,5,7),true,(115827/500000)⟩,
   ⟨areaIndex (1,5,8),true,(246297/1000000)⟩, ⟨areaIndex (0,2,7),true,(154269/1000000)⟩, ⟨areaIndex (1,2,5),true,(29449/125000)⟩,
   ⟨areaIndex (1,3,8),true,(77591/250000)⟩, ⟨areaIndex (1,2,8),true,(165261/500000)⟩, ⟨areaIndex (0,4,5),true,(452123/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(308691/1000000)⟩, ⟨areaIndex (0,2,8),true,(169119/500000)⟩, ⟨areaIndex (0,1,4),true,(300691/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 42,[28, 97, 110, 12, 7, 101, 87],⟨areaIndex (2,4,8),true,(9739/40000)⟩⟩, .regular ⟨.polynomial 12,[109, 94, 102, 103, 13, 95, 85],⟨areaIndex (3,7,8),true,(47837/500000)⟩⟩,
   .regular ⟨.polynomial 43,[28, 91, 14],⟨areaIndex (0,2,3),true,(65699/250000)⟩⟩, .regular ⟨.polynomial 18,[100, 1, 96],⟨areaIndex (3,5,7),true,(140837/500000)⟩⟩,
   .support 20 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [11, 20] ⟨areaIndex (1,2,4),true,(182931/1000000)⟩, .support 21 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [12, 22] ⟨areaIndex (1,2,3),true,(7323/50000)⟩,
   .regular ⟨.polynomial 22,[14],⟨areaIndex (0,2,5),true,(452123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[28, 109, 125, 11, 16, 115, 107],⟨areaIndex (3,4,7),true,(12339/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[97, 4, 10, 130, 135, 121],⟨areaIndex (1,3,7),true,(121707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[62, 7, 127, 131, 137, 3, 16],⟨areaIndex (1,2,7),true,(147803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[96, 59, 13, 120, 4, 118, 22],⟨areaIndex (2,3,8),true,(304231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[71, 108, 114, 0, 8, 100],⟨areaIndex (0,3,8),false,(492209/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(492209/1000000)⟩, ⟨areaIndex (2,3,8),true,(304231/1000000)⟩, ⟨areaIndex (1,2,7),true,(147803/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(121707/1000000)⟩, ⟨areaIndex (3,4,7),true,(12339/100000)⟩, ⟨areaIndex (0,2,5),true,(452123/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(7323/50000)⟩, ⟨areaIndex (1,2,4),true,(182931/1000000)⟩, ⟨areaIndex (3,5,7),true,(140837/500000)⟩,
   ⟨areaIndex (0,2,3),true,(65699/250000)⟩, ⟨areaIndex (3,7,8),true,(47837/500000)⟩, ⟨areaIndex (2,4,8),true,(9739/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[72, 109, 115, 1, 5, 135],⟨areaIndex (0,5,8),true,(129919/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[73, 110, 116, 2, 7, 100],⟨areaIndex (1,3,8),false,(284521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[74, 111, 117, 3, 9, 128, 100],⟨areaIndex (1,4,8),false,(22801/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[99, 55, 119, 15, 143, 26, 140],⟨areaIndex (0,1,7),true,(114909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[100, 65, 119, 15, 144, 27, 141],⟨areaIndex (0,1,8),true,(158729/1000000)⟩⟩, .regular ⟨.polynomial 25,[119, 15],⟨areaIndex (2,3,5),true,(173881/250000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 138, 129],⟨areaIndex (0,1,4),true,(300909/1000000)⟩⟩, .regular ⟨.polynomial 27,[141, 139, 11],⟨areaIndex (0,3,4),true,(30939/100000)⟩⟩,
   .regular ⟨.polynomial 28,[139, 7, 69],⟨areaIndex (0,4,5),true,(90521/200000)⟩⟩, .regular ⟨.polynomial 29,[11, 130, 123],⟨areaIndex (1,2,8),true,(333803/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 131, 20],⟨areaIndex (1,3,8),true,(310381/1000000)⟩⟩, .regular ⟨.polynomial 31,[151, 126, 16, 1, 44],⟨areaIndex (1,2,5),true,(239707/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(239707/1000000)⟩, ⟨areaIndex (1,3,8),true,(310381/1000000)⟩, ⟨areaIndex (1,2,8),true,(333803/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(90521/200000)⟩, ⟨areaIndex (0,3,4),true,(30939/100000)⟩, ⟨areaIndex (0,1,4),true,(300909/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(173881/250000)⟩, ⟨areaIndex (0,1,8),true,(158729/1000000)⟩, ⟨areaIndex (0,1,7),true,(114909/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(22801/50000)⟩, ⟨areaIndex (1,3,8),false,(284521/500000)⟩, ⟨areaIndex (0,5,8),true,(129919/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 6,[0, 73, 136, 127, 108],⟨areaIndex (1,5,8),true,(246763/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 134, 26, 8, 147, 3, 11],⟨areaIndex (0,2,7),true,(78389/500000)⟩⟩,
   .regular ⟨.polynomial 44,[140, 130, 18, 2, 137, 8, 110],⟨areaIndex (1,3,7),true,(61217/500000)⟩⟩, .regular ⟨.polynomial 41,[140, 129, 124, 17, 4, 131, 68],⟨areaIndex (2,3,7),true,(53277/250000)⟩⟩,
   .regular ⟨.polynomial 11,[140, 130, 77, 18, 138, 132, 69],⟨areaIndex (2,4,7),true,(209293/1000000)⟩⟩, .regular ⟨.polynomial 42,[24, 126, 139, 11, 7, 130, 116],⟨areaIndex (2,4,8),true,(24451/100000)⟩⟩,
   .regular ⟨.polynomial 12,[138, 123, 131, 132, 12, 124, 114],⟨areaIndex (3,7,8),true,(23919/250000)⟩⟩, .regular ⟨.polynomial 43,[24, 120, 13],⟨areaIndex (0,2,3),true,(26751/100000)⟩⟩,
   .regular ⟨.polynomial 36,[154, 150, 1],⟨areaIndex (0,3,8),true,(70419/250000)⟩⟩, .regular ⟨.polynomial 45,[6, 142, 2],⟨areaIndex (1,3,8),true,(31111/100000)⟩⟩,
   .regular ⟨.polynomial 18,[131, 3, 127],⟨areaIndex (3,5,7),true,(70419/250000)⟩⟩, .support 20 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [13, 20] ⟨areaIndex (1,2,4),true,(46251/250000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(46251/250000)⟩, ⟨areaIndex (3,5,7),true,(70419/250000)⟩, ⟨areaIndex (1,3,8),true,(31111/100000)⟩,
   ⟨areaIndex (0,3,8),true,(70419/250000)⟩, ⟨areaIndex (0,2,3),true,(26751/100000)⟩, ⟨areaIndex (3,7,8),true,(23919/250000)⟩,
   ⟨areaIndex (2,4,8),true,(24451/100000)⟩, ⟨areaIndex (2,4,7),true,(209293/1000000)⟩, ⟨areaIndex (2,3,7),true,(53277/250000)⟩,
   ⟨areaIndex (1,3,7),true,(61217/500000)⟩, ⟨areaIndex (0,2,7),true,(78389/500000)⟩, ⟨areaIndex (1,5,8),true,(246763/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.support 21 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [14, 22] ⟨areaIndex (1,2,3),true,(237/1600)⟩, .regular ⟨.polynomial 22,[16],⟨areaIndex (0,2,5),true,(90521/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[59, 140, 156, 12, 18, 146, 138],⟨areaIndex (3,4,7),true,(61739/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[27, 8, 157, 161, 167, 2, 17],⟨areaIndex (1,2,7),true,(148913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[126, 89, 15, 150, 3, 148, 22],⟨areaIndex (2,3,8),true,(38053/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[101, 138, 144, 0, 9, 130],⟨areaIndex (0,3,8),false,(245863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[102, 139, 145, 1, 4, 165],⟨areaIndex (0,5,8),true,(259887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[103, 140, 146, 2, 6, 130],⟨areaIndex (1,3,8),false,(568871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[104, 141, 147, 3, 8, 158, 130],⟨areaIndex (1,4,8),false,(455807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[129, 85, 149, 16, 173, 26, 170],⟨areaIndex (0,1,7),true,(28733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[130, 95, 149, 16, 174, 27, 171],⟨areaIndex (0,1,8),true,(79399/500000)⟩⟩, .regular ⟨.polynomial 25,[149, 16],⟨areaIndex (2,3,5),true,(347763/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(347763/500000)⟩, ⟨areaIndex (0,1,8),true,(79399/500000)⟩, ⟨areaIndex (0,1,7),true,(28733/250000)⟩,
   ⟨areaIndex (1,4,8),false,(455807/1000000)⟩, ⟨areaIndex (1,3,8),false,(568871/1000000)⟩, ⟨areaIndex (0,5,8),true,(259887/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(245863/500000)⟩, ⟨areaIndex (2,3,8),true,(38053/125000)⟩, ⟨areaIndex (1,2,7),true,(148913/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(61739/500000)⟩, ⟨areaIndex (0,2,5),true,(90521/200000)⟩, ⟨areaIndex (1,2,3),true,(237/1600)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 26,[2, 168, 159],⟨areaIndex (0,1,4),true,(75233/250000)⟩⟩, .regular ⟨.polynomial 27,[171, 169, 10],⟨areaIndex (0,3,4),true,(154739/500000)⟩⟩,
   .regular ⟨.polynomial 28,[169, 7, 99],⟨areaIndex (0,4,5),true,(226327/500000)⟩⟩, .regular ⟨.polynomial 29,[11, 160, 153],⟨areaIndex (1,2,8),true,(334913/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[180, 155, 14, 0, 73],⟨areaIndex (1,2,5),true,(120303/500000)⟩⟩, .regular ⟨.polynomial 46,[5, 152, 159, 154, 112],⟨areaIndex (3,5,9),true,(4793/20000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 103, 166, 157, 138],⟨areaIndex (1,5,8),true,(49373/200000)⟩⟩, .regular ⟨.polynomial 33,[23, 164, 27, 8, 177, 3, 11],⟨areaIndex (0,2,7),true,(157973/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[169, 158, 153, 16, 22, 160, 97],⟨areaIndex (2,3,7),true,(26681/125000)⟩⟩, .regular ⟨.polynomial 11,[169, 159, 106, 17, 167, 161, 98],⟨areaIndex (2,4,7),true,(209513/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[22, 155, 168, 10, 6, 159, 145],⟨areaIndex (2,4,8),true,(24481/100000)⟩⟩, .regular ⟨.polynomial 43,[21, 148, 11],⟨areaIndex (0,2,3),true,(133997/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(133997/500000)⟩, ⟨areaIndex (2,4,8),true,(24481/100000)⟩, ⟨areaIndex (2,4,7),true,(209513/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(26681/125000)⟩, ⟨areaIndex (0,2,7),true,(157973/1000000)⟩, ⟨areaIndex (1,5,8),true,(49373/200000)⟩,
   ⟨areaIndex (3,5,9),true,(4793/20000)⟩, ⟨areaIndex (1,2,5),true,(120303/500000)⟩, ⟨areaIndex (1,2,8),true,(334913/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(226327/500000)⟩, ⟨areaIndex (0,3,4),true,(154739/500000)⟩, ⟨areaIndex (0,1,4),true,(75233/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 20 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [8, 15] ⟨areaIndex (1,2,4),true,(185689/1000000)⟩, .support 21 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [9, 17] ⟨areaIndex (1,2,3),true,(74337/500000)⟩,
   .regular ⟨.polynomial 22,[11],⟨areaIndex (0,2,5),true,(226327/500000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (3,4,5),false,(152237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[85, 166, 182, 8, 14, 172, 164],⟨areaIndex (3,4,7),true,(123489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[23, 34, 183, 187, 193, 3, 13],⟨areaIndex (1,2,7),true,(74641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[152, 115, 11, 176, 4, 174, 18],⟨areaIndex (2,3,8),true,(304487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[127, 164, 170, 0, 7, 156],⟨areaIndex (0,3,8),false,(122919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[128, 165, 171, 1, 5, 191],⟨areaIndex (0,5,8),true,(64973/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[129, 166, 172, 2, 7, 156],⟨areaIndex (1,3,8),false,(113763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[130, 167, 173, 3, 9, 184, 156],⟨areaIndex (1,4,8),false,(455737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[155, 111, 175, 13, 199, 22, 196],⟨areaIndex (0,1,7),true,(22987/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(22987/200000)⟩, ⟨areaIndex (1,4,8),false,(455737/1000000)⟩, ⟨areaIndex (1,3,8),false,(113763/200000)⟩,
   ⟨areaIndex (0,5,8),true,(64973/250000)⟩, ⟨areaIndex (0,3,8),false,(122919/250000)⟩, ⟨areaIndex (2,3,8),true,(304487/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(74641/500000)⟩, ⟨areaIndex (3,4,7),true,(123489/1000000)⟩, ⟨areaIndex (3,4,5),false,(152237/500000)⟩,
   ⟨areaIndex (0,2,5),true,(226327/500000)⟩, ⟨areaIndex (1,2,3),true,(74337/500000)⟩, ⟨areaIndex (1,2,4),true,(185689/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[156, 121, 175, 13, 200, 23, 197],⟨areaIndex (0,1,8),true,(31761/200000)⟩⟩, .regular ⟨.polynomial 26,[1, 193, 184],⟨areaIndex (0,1,4),true,(60187/200000)⟩⟩,
   .regular ⟨.polynomial 27,[196, 194, 9],⟨areaIndex (0,3,4),true,(309489/1000000)⟩⟩, .regular ⟨.polynomial 28,[194, 6, 124],⟨areaIndex (0,4,5),true,(452659/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 185, 178],⟨areaIndex (1,2,8),true,(167641/500000)⟩⟩, .regular ⟨.polynomial 31,[205, 180, 14, 0, 98],⟨areaIndex (1,2,5),true,(48171/200000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 127, 190, 181, 162],⟨areaIndex (1,5,8),true,(246893/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 188, 22, 6, 201, 2, 9],⟨areaIndex (0,2,7),true,(6329/40000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 177, 190, 32, 3, 181, 167],⟨areaIndex (2,4,8),true,(244909/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 170, 33],⟨areaIndex (0,2,3),true,(268043/1000000)⟩⟩,
   .support 20 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [5, 11] ⟨areaIndex (1,2,4),true,(46479/250000)⟩, .support 21 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 13] ⟨areaIndex (1,2,3),true,(18607/125000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(18607/125000)⟩, ⟨areaIndex (1,2,4),true,(46479/250000)⟩, ⟨areaIndex (0,2,3),true,(268043/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(244909/1000000)⟩, ⟨areaIndex (0,2,7),true,(6329/40000)⟩, ⟨areaIndex (1,5,8),true,(246893/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(48171/200000)⟩, ⟨areaIndex (1,2,8),true,(167641/500000)⟩, ⟨areaIndex (0,4,5),true,(452659/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(309489/1000000)⟩, ⟨areaIndex (0,1,4),true,(60187/200000)⟩, ⟨areaIndex (0,1,8),true,(31761/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 22,[8],⟨areaIndex (0,2,5),true,(452659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[106, 187, 203, 5, 10, 193, 185],⟨areaIndex (3,4,7),true,(123491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[18, 55, 204, 208, 214, 2, 9],⟨areaIndex (1,2,7),true,(9337/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[173, 136, 8, 197, 3, 195, 39],⟨areaIndex (2,3,8),true,(304507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[148, 185, 191, 0, 6, 177],⟨areaIndex (0,3,8),false,(491671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[149, 186, 192, 1, 4, 212],⟨areaIndex (0,5,8),true,(259893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[150, 187, 193, 2, 6, 177],⟨areaIndex (1,3,8),false,(142199/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[151, 188, 194, 3, 8, 205, 177],⟨areaIndex (1,4,8),false,(227857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[176, 141, 195, 11, 220, 18, 217],⟨areaIndex (0,1,8),true,(79403/500000)⟩⟩, .regular ⟨.polynomial 27,[215, 213, 7],⟨areaIndex (0,3,4),true,(309491/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[213, 4, 143],⟨areaIndex (0,4,5),true,(22633/50000)⟩⟩, .regular ⟨.polynomial 29,[8, 204, 197],⟨areaIndex (1,2,8),true,(10481/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(10481/31250)⟩, ⟨areaIndex (0,4,5),true,(22633/50000)⟩, ⟨areaIndex (0,3,4),true,(309491/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(79403/500000)⟩, ⟨areaIndex (1,4,8),false,(227857/500000)⟩, ⟨areaIndex (1,3,8),false,(142199/250000)⟩,
   ⟨areaIndex (0,5,8),true,(259893/1000000)⟩, ⟨areaIndex (0,3,8),false,(491671/1000000)⟩, ⟨areaIndex (2,3,8),true,(304507/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(9337/62500)⟩, ⟨areaIndex (3,4,7),true,(123491/1000000)⟩, ⟨areaIndex (0,2,5),true,(452659/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[224, 199, 11, 0, 117],⟨areaIndex (1,2,5),true,(9637/40000)⟩⟩, .regular ⟨.polynomial 6,[0, 146, 209, 200, 181],⟨areaIndex (1,5,8),true,(246901/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 187, 50],⟨areaIndex (0,2,3),true,(16753/62500)⟩⟩, .support 20 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [3, 7] ⟨areaIndex (1,2,4),true,(37197/200000)⟩,
   .support 21 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 9] ⟨areaIndex (1,2,3),true,(148911/1000000)⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (0,2,5),true,(22633/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[13, 71, 220, 224, 230, 1, 6],⟨areaIndex (1,2,7),true,(9339/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[189, 152, 5, 213, 2, 211, 55],⟨areaIndex (2,3,8),true,(304513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[164, 201, 207, 0, 3, 191],⟨areaIndex (1,3,8),false,(56879/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[165, 202, 208, 1, 5, 219, 191],⟨areaIndex (1,4,8),false,(455707/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 215, 208],⟨areaIndex (1,2,8),true,(5241/15625)⟩⟩, .regular ⟨.polynomial 31,[235, 210, 5, 0, 128],⟨areaIndex (1,2,5),true,(48189/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(48189/200000)⟩, ⟨areaIndex (1,2,8),true,(5241/15625)⟩, ⟨areaIndex (1,4,8),false,(455707/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(56879/100000)⟩, ⟨areaIndex (2,3,8),true,(304513/1000000)⟩, ⟨areaIndex (1,2,7),true,(9339/62500)⟩,
   ⟨areaIndex (0,2,5),true,(22633/50000)⟩, ⟨areaIndex (1,2,3),true,(148911/1000000)⟩, ⟨areaIndex (1,2,4),true,(37197/200000)⟩,
   ⟨areaIndex (0,2,3),true,(16753/62500)⟩, ⟨areaIndex (1,5,8),true,(246901/1000000)⟩, ⟨areaIndex (1,2,5),true,(9637/40000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 47,[9, 207, 14, 214, 167],⟨areaIndex (0,3,9),true,(87763/500000)⟩⟩, .regular ⟨.polynomial 6,[1, 158, 221, 212, 193],⟨areaIndex (1,5,8),true,(246903/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[224, 214, 24, 2, 221, 62, 194],⟨areaIndex (1,3,7),true,(24527/200000)⟩⟩, .regular ⟨.polynomial 43,[9, 200, 63],⟨areaIndex (0,2,3),true,(268049/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 221, 81],⟨areaIndex (1,3,8),true,(311311/1000000)⟩⟩, .support 20 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [6, 7] ⟨areaIndex (1,2,4),true,(37201/200000)⟩,
   .support 21 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 9] ⟨areaIndex (1,2,3),true,(148927/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[26, 84, 233, 237, 243, 0, 8],⟨areaIndex (1,2,7),true,(149433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[202, 165, 6, 226, 1, 224, 68],⟨areaIndex (2,3,8),true,(60903/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[177, 214, 220, 0, 2, 204],⟨areaIndex (1,3,8),false,(568789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[178, 215, 221, 1, 4, 232, 204],⟨areaIndex (1,4,8),false,(91141/200000)⟩⟩, .regular ⟨.polynomial 29,[3, 228, 221],⟨areaIndex (1,2,8),true,(335433/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(335433/1000000)⟩, ⟨areaIndex (1,4,8),false,(91141/200000)⟩, ⟨areaIndex (1,3,8),false,(568789/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(60903/200000)⟩, ⟨areaIndex (1,2,7),true,(149433/1000000)⟩, ⟨areaIndex (1,2,3),true,(148927/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(37201/200000)⟩, ⟨areaIndex (1,3,8),true,(311311/1000000)⟩, ⟨areaIndex (0,2,3),true,(268049/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(24527/200000)⟩, ⟨areaIndex (1,5,8),true,(246903/1000000)⟩, ⟨areaIndex (0,3,9),true,(87763/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 41,[233, 222, 217, 4, 7, 224, 161],⟨areaIndex (2,3,7),true,(106791/500000)⟩⟩, .support 20 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [1, 2] ⟨areaIndex (1,2,4),true,(186011/1000000)⟩,
   .support 21 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 4] ⟨areaIndex (1,2,3),true,(148931/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[34, 92, 241, 245, 251, 0, 3],⟨areaIndex (1,2,7),true,(29887/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[210, 173, 14, 234, 1, 232, 76],⟨areaIndex (2,3,8),true,(76129/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[185, 222, 228, 0, 2, 212],⟨areaIndex (1,3,8),false,(142197/250000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 235, 228],⟨areaIndex (1,2,8),true,(67087/200000)⟩⟩, .regular ⟨.polynomial 31,[255, 230, 25, 0, 148],⟨areaIndex (1,2,5),true,(30119/125000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 177, 240, 231, 212],⟨areaIndex (1,5,8),true,(30863/125000)⟩⟩, .regular ⟨.polynomial 33,[17, 238, 8, 36, 251, 2, 3],⟨areaIndex (0,2,7),true,(31661/200000)⟩⟩,
   .regular ⟨.polynomial 34,[253, 239, 95, 37, 252, 1, 4],⟨areaIndex (0,5,7),true,(232487/1000000)⟩⟩, .regular ⟨.polynomial 11,[243, 233, 180, 7, 241, 235, 172],⟨areaIndex (2,4,7),true,(209617/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(209617/1000000)⟩, ⟨areaIndex (0,5,7),true,(232487/1000000)⟩, ⟨areaIndex (0,2,7),true,(31661/200000)⟩,
   ⟨areaIndex (1,5,8),true,(30863/125000)⟩, ⟨areaIndex (1,2,5),true,(30119/125000)⟩, ⟨areaIndex (1,2,8),true,(67087/200000)⟩,
   ⟨areaIndex (1,3,8),false,(142197/250000)⟩, ⟨areaIndex (2,3,8),true,(76129/250000)⟩, ⟨areaIndex (1,2,7),true,(29887/200000)⟩,
   ⟨areaIndex (1,2,3),true,(148931/1000000)⟩, ⟨areaIndex (1,2,4),true,(186011/1000000)⟩, ⟨areaIndex (2,3,7),true,(106791/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[10, 229, 242, 84, 5, 233, 219],⟨areaIndex (2,4,8),true,(122477/500000)⟩⟩, .support 21 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 7] ⟨areaIndex (1,2,3),true,(148933/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[45, 103, 252, 256, 262, 0, 7],⟨areaIndex (1,2,7),true,(37359/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(37359/250000)⟩, ⟨areaIndex (1,2,3),true,(148933/1000000)⟩, ⟨areaIndex (2,4,8),true,(122477/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(22633/50000)⟩, ⟨areaIndex (0,2,7),true,(31661/200000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(70419/250000)⟩, ⟨areaIndex (0,3,9),true,(87763/500000)⟩,
   ⟨areaIndex (0,4,5),true,(22633/50000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(232487/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(259893/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(37359/250000)⟩,
   ⟨areaIndex (1,2,8),true,(67087/200000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(106791/500000)⟩,
   ⟨areaIndex (2,3,8),true,(76129/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(209617/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(122477/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(152237/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(4793/20000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpppStage0
