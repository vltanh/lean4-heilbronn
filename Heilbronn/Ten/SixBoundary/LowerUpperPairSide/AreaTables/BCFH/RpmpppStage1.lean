module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(250101/500000)), ((347/500),(881577/1000000)), ((140319/250000),(907/1000)), ((347/500),(881577/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((284191/1000000),(651139/1000000)), ((84577/250000),(159953/250000)), ((147643/500000),(556637/1000000)), ((115607/200000),(879539/1000000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))]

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
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,3,8),false,(314666460441/500000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(286898189/500000000)⟩, ⟨areaIndex (0,2,8),false,(736433069783/1000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(835827777/1000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(1231127/8000000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(96899/500000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,5),true,(176228461/500000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(213101811/500000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(33303629407/200000000000)⟩,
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (314666460441/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (286898189/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (736433069783/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (835827777/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (1231127/8000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (96899/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (176228461/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (213101811/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (33303629407/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 1 2 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 7 2 3 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 7 1 4 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (4,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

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

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,3,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (4,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 8 0 3 5 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 7 1 3 5 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 3 5 1 2 4 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .six 1 8 0 2 3 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 37, 17],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 28, 15],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 23, 18],⟨areaIndex (2,3,8),false,(281729/500000)⟩⟩, .regular ⟨.polynomial 3,[44, 39, 43, 40, 10],⟨areaIndex (0,2,7),true,(4539/25000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 25, 43, 36, 12],⟨areaIndex (1,2,5),true,(84381/500000)⟩⟩, .regular ⟨.polynomial 5,[44, 21, 43, 26, 6],⟨areaIndex (0,5,8),true,(9681/40000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 20, 35, 27, 6],⟨areaIndex (1,5,8),true,(237439/1000000)⟩⟩, .regular ⟨.polynomial 7,[30, 23, 28, 26, 8],⟨areaIndex (4,5,8),true,(24183/250000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 23, 44, 25, 7],⟨areaIndex (3,4,7),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 9,[29, 53, 35, 50, 41, 46, 14],⟨areaIndex (1,2,7),true,(128819/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[34, 44, 26, 6, 31, 47, 7],⟨areaIndex (0,5,7),true,(95281/500000)⟩⟩, .regular ⟨.polynomial 11,[40, 31, 3, 1, 38, 33, 9],⟨areaIndex (2,4,7),true,(20203/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(20203/100000)⟩, ⟨areaIndex (0,5,7),true,(95281/500000)⟩, ⟨areaIndex (1,2,7),true,(128819/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(51063/500000)⟩, ⟨areaIndex (4,5,8),true,(24183/250000)⟩, ⟨areaIndex (1,5,8),true,(237439/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(9681/40000)⟩, ⟨areaIndex (1,2,5),true,(84381/500000)⟩, ⟨areaIndex (0,2,7),true,(4539/25000)⟩,
   ⟨areaIndex (2,3,8),false,(281729/500000)⟩, ⟨areaIndex (1,5,8),false,(509577/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[37, 24, 31, 32, 36, 25, 12],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 13,[50, 49, 4],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 8, 30],⟨areaIndex (0,3,8),false,(68139/125000)⟩⟩, .regular ⟨.polynomial 15,[52, 49, 2],⟨areaIndex (0,3,8),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 16,[51, 10, 8],⟨areaIndex (0,4,5),true,(431757/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 43, 37],⟨areaIndex (1,2,8),true,(314819/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[21, 11, 34],⟨areaIndex (1,3,8),false,(164933/250000)⟩⟩, .regular ⟨.polynomial 19,[35, 6, 31],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 33, 32],⟨areaIndex (4,5,7),true,(70683/250000)⟩⟩, .support 21 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 2] ⟨areaIndex (1,2,3),true,(6987/62500)⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (0,2,5),true,(431757/1000000)⟩⟩, .regular ⟨.polynomial 23,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(431757/1000000)⟩, ⟨areaIndex (1,2,3),true,(6987/62500)⟩,
   ⟨areaIndex (4,5,7),true,(70683/250000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩, ⟨areaIndex (1,3,8),false,(164933/250000)⟩,
   ⟨areaIndex (1,2,8),true,(314819/1000000)⟩, ⟨areaIndex (0,4,5),true,(431757/1000000)⟩, ⟨areaIndex (0,3,8),true,(56303/200000)⟩,
   ⟨areaIndex (0,3,8),false,(68139/125000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[32, 44, 58, 20, 10, 49, 42],⟨areaIndex (3,4,7),true,(120851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[31, 5, 14, 62, 69, 55],⟨areaIndex (1,3,7),true,(126593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[32, 42, 20, 10, 37, 35],⟨areaIndex (0,2,8),false,(145669/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[12, 14, 61, 64, 72, 5, 9],⟨areaIndex (1,2,7),true,(134049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[30, 20, 21, 55, 6, 53, 52],⟨areaIndex (2,3,8),true,(148917/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[31, 21, 22, 56, 62, 52],⟨areaIndex (2,4,8),true,(2409/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[6, 46, 51, 1, 71, 36],⟨areaIndex (0,3,8),false,(237727/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[7, 47, 52, 2, 8, 69],⟨areaIndex (0,5,8),true,(1031/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[8, 48, 53, 3, 10, 35],⟨areaIndex (1,3,8),false,(143149/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[9, 49, 54, 4, 66, 64, 35],⟨areaIndex (1,4,8),false,(90559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[10, 50, 55, 5, 57, 53],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[35, 14, 57, 23, 80, 78, 77],⟨areaIndex (0,1,7),true,(112621/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(112621/1000000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (1,4,8),false,(90559/200000)⟩,
   ⟨areaIndex (1,3,8),false,(143149/250000)⟩, ⟨areaIndex (0,5,8),true,(1031/4000)⟩, ⟨areaIndex (0,3,8),false,(237727/500000)⟩,
   ⟨areaIndex (2,4,8),true,(2409/10000)⟩, ⟨areaIndex (2,3,8),true,(148917/500000)⟩, ⟨areaIndex (1,2,7),true,(134049/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(145669/200000)⟩, ⟨areaIndex (1,3,7),true,(126593/1000000)⟩, ⟨areaIndex (3,4,7),true,(120851/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[36, 1, 57, 6, 81, 79, 78],⟨areaIndex (0,1,8),true,(18983/125000)⟩⟩, .regular ⟨.polynomial 24,[57, 24],⟨areaIndex (2,3,5),true,(139073/200000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 74, 66],⟨areaIndex (0,1,4),true,(298621/1000000)⟩⟩, .regular ⟨.polynomial 26,[76, 75, 14],⟨areaIndex (0,3,4),true,(306851/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[75, 8, 5],⟨areaIndex (0,4,5),true,(450517/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 67, 61],⟨areaIndex (1,2,8),true,(320049/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 68, 29],⟨areaIndex (1,3,8),true,(78777/250000)⟩⟩, .regular ⟨.polynomial 1,[45, 70, 8],⟨areaIndex (1,5,8),false,(50281/100000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 57, 56],⟨areaIndex (4,5,7),true,(285767/1000000)⟩⟩, .regular ⟨.polynomial 31,[90, 5, 6, 86, 55],⟨areaIndex (0,1,3),true,(8837/50000)⟩⟩,
   .regular ⟨.polynomial 4,[91, 67, 23, 4, 19],⟨areaIndex (1,2,5),true,(225347/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 12, 76, 68, 47],⟨areaIndex (1,5,8),true,(122569/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(122569/500000)⟩, ⟨areaIndex (1,2,5),true,(225347/1000000)⟩, ⟨areaIndex (0,1,3),true,(8837/50000)⟩,
   ⟨areaIndex (4,5,7),true,(285767/1000000)⟩, ⟨areaIndex (1,5,8),false,(50281/100000)⟩, ⟨areaIndex (1,3,8),true,(78777/250000)⟩,
   ⟨areaIndex (1,2,8),true,(320049/1000000)⟩, ⟨areaIndex (0,4,5),true,(450517/1000000)⟩, ⟨areaIndex (0,3,4),true,(306851/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(298621/1000000)⟩, ⟨areaIndex (2,3,5),true,(139073/200000)⟩, ⟨areaIndex (0,1,8),true,(18983/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 9,[68, 2, 74, 89, 6, 85, 17],⟨areaIndex (1,2,7),true,(180539/1000000)⟩⟩, .regular ⟨.polynomial 32,[87, 75, 29, 12, 86, 1, 16],⟨areaIndex (0,5,7),true,(56799/250000)⟩⟩,
   .regular ⟨.polynomial 33,[80, 70, 66, 1, 7, 72, 6],⟨areaIndex (2,3,7),true,(220037/1000000)⟩⟩, .regular ⟨.polynomial 11,[80, 71, 16, 2, 78, 73, 7],⟨areaIndex (2,4,7),true,(53947/250000)⟩⟩,
   .regular ⟨.polynomial 34,[85, 68, 79, 14, 10, 71, 55],⟨areaIndex (2,4,8),true,(122097/500000)⟩⟩, .regular ⟨.polynomial 12,[78, 65, 72, 73, 15, 66, 53],⟨areaIndex (3,7,8),true,(95659/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[91, 88, 0],⟨areaIndex (0,3,8),true,(281659/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 81, 75],⟨areaIndex (1,2,8),true,(366539/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[72, 2, 68],⟨areaIndex (3,5,7),true,(281659/1000000)⟩⟩, .support 35 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [1, 23] ⟨areaIndex (1,2,4),true,(204303/1000000)⟩,
   .support 21 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 25] ⟨areaIndex (1,2,3),true,(80689/500000)⟩, .regular ⟨.polynomial 22,[18],⟨areaIndex (0,2,5),true,(450517/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(450517/1000000)⟩, ⟨areaIndex (1,2,3),true,(80689/500000)⟩, ⟨areaIndex (1,2,4),true,(204303/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(281659/1000000)⟩, ⟨areaIndex (1,2,8),true,(366539/1000000)⟩, ⟨areaIndex (0,3,8),true,(281659/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(95659/1000000)⟩, ⟨areaIndex (2,4,8),true,(122097/500000)⟩, ⟨areaIndex (2,4,7),true,(53947/250000)⟩,
   ⟨areaIndex (2,3,7),true,(220037/1000000)⟩, ⟨areaIndex (0,5,7),true,(56799/250000)⟩, ⟨areaIndex (1,2,7),true,(180539/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[33, 80, 94, 56, 20, 85, 78],⟨areaIndex (3,4,7),true,(3861/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[67, 4, 11, 98, 15, 91],⟨areaIndex (1,3,7),true,(129891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[68, 78, 30, 7, 73, 71],⟨areaIndex (0,2,8),false,(145667/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[65, 28, 15, 90, 4, 88, 25],⟨areaIndex (2,3,8),true,(305873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[40, 80, 85, 0, 4, 102],⟨areaIndex (0,5,8),true,(259673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[41, 81, 86, 1, 6, 68],⟨areaIndex (1,3,8),false,(70939/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[42, 82, 87, 2, 8, 97, 68],⟨areaIndex (1,4,8),false,(225859/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[67, 22, 89, 15, 112, 28, 109],⟨areaIndex (0,1,7),true,(114691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[68, 33, 89, 15, 113, 29, 110],⟨areaIndex (0,1,8),true,(79037/500000)⟩⟩, .regular ⟨.polynomial 24,[89, 15],⟨areaIndex (2,3,5),true,(695509/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 106, 98],⟨areaIndex (0,1,4),true,(300691/1000000)⟩⟩, .regular ⟨.polynomial 26,[108, 107, 10],⟨areaIndex (0,3,4),true,(19347/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(19347/62500)⟩, ⟨areaIndex (0,1,4),true,(300691/1000000)⟩, ⟨areaIndex (2,3,5),true,(695509/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(79037/500000)⟩, ⟨areaIndex (0,1,7),true,(114691/1000000)⟩, ⟨areaIndex (1,4,8),false,(225859/500000)⟩,
   ⟨areaIndex (1,3,8),false,(70939/125000)⟩, ⟨areaIndex (0,5,8),true,(259673/1000000)⟩, ⟨areaIndex (2,3,8),true,(305873/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(145667/200000)⟩, ⟨areaIndex (1,3,7),true,(129891/1000000)⟩, ⟨areaIndex (3,4,7),true,(3861/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 27,[107, 7, 37],⟨areaIndex (0,4,5),true,(11311/25000)⟩⟩, .regular ⟨.polynomial 29,[11, 99, 19],⟨areaIndex (1,3,8),true,(6371/20000)⟩⟩,
   .regular ⟨.polynomial 31,[119, 2, 3, 115, 84],⟨areaIndex (0,1,3),true,(89013/500000)⟩⟩, .regular ⟨.polynomial 4,[120, 96, 15, 19, 12],⟨areaIndex (1,2,5),true,(5247/20000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 41, 105, 97, 76],⟨areaIndex (1,5,8),true,(9973/40000)⟩⟩, .regular ⟨.polynomial 9,[97, 2, 103, 118, 21, 114, 46],⟨areaIndex (1,2,7),true,(47471/250000)⟩⟩,
   .regular ⟨.polynomial 36,[119, 104, 27, 9, 115, 22, 12],⟨areaIndex (0,2,7),true,(95599/500000)⟩⟩, .regular ⟨.polynomial 32,[117, 105, 22, 10, 116, 2, 13],⟨areaIndex (0,5,7),true,(116519/500000)⟩⟩,
   .regular ⟨.polynomial 33,[110, 100, 96, 2, 6, 102, 36],⟨areaIndex (2,3,7),true,(111201/500000)⟩⟩, .regular ⟨.polynomial 11,[110, 101, 46, 3, 108, 103, 37],⟨areaIndex (2,4,7),true,(217643/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 98, 109, 12, 26, 101, 85],⟨areaIndex (2,4,8),true,(62397/250000)⟩⟩, .regular ⟨.polynomial 12,[108, 95, 102, 103, 13, 96, 83],⟨areaIndex (3,7,8),true,(47837/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(47837/500000)⟩, ⟨areaIndex (2,4,8),true,(62397/250000)⟩, ⟨areaIndex (2,4,7),true,(217643/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(111201/500000)⟩, ⟨areaIndex (0,5,7),true,(116519/500000)⟩, ⟨areaIndex (0,2,7),true,(95599/500000)⟩,
   ⟨areaIndex (1,2,7),true,(47471/250000)⟩, ⟨areaIndex (1,5,8),true,(9973/40000)⟩, ⟨areaIndex (1,2,5),true,(5247/20000)⟩,
   ⟨areaIndex (0,1,3),true,(89013/500000)⟩, ⟨areaIndex (1,3,8),true,(6371/20000)⟩, ⟨areaIndex (0,4,5),true,(11311/25000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 15,[121, 118, 0],⟨areaIndex (0,3,8),true,(140837/500000)⟩⟩, .regular ⟨.polynomial 17,[7, 111, 105],⟨areaIndex (1,2,8),true,(93971/250000)⟩⟩,
   .regular ⟨.polynomial 19,[102, 2, 98],⟨areaIndex (3,5,7),true,(140837/500000)⟩⟩, .support 35 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [1, 20] ⟨areaIndex (1,2,4),true,(209907/1000000)⟩,
   .support 21 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 22] ⟨areaIndex (1,2,3),true,(167361/1000000)⟩, .regular ⟨.polynomial 22,[16],⟨areaIndex (0,2,5),true,(11311/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[27, 110, 124, 11, 18, 115, 108],⟨areaIndex (3,4,7),true,(123897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[97, 4, 11, 128, 16, 121],⟨areaIndex (1,3,7),true,(65153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[98, 108, 27, 7, 103, 101],⟨areaIndex (0,2,8),false,(364167/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[95, 58, 16, 120, 4, 118, 23],⟨areaIndex (2,3,8),true,(76649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[70, 110, 115, 0, 5, 97],⟨areaIndex (1,3,8),false,(566899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[95, 50, 117, 13, 140, 24, 137],⟨areaIndex (0,1,7),true,(114909/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(114909/1000000)⟩, ⟨areaIndex (1,3,8),false,(566899/1000000)⟩, ⟨areaIndex (2,3,8),true,(76649/250000)⟩,
   ⟨areaIndex (0,2,8),false,(364167/500000)⟩, ⟨areaIndex (1,3,7),true,(65153/500000)⟩, ⟨areaIndex (3,4,7),true,(123897/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(11311/25000)⟩, ⟨areaIndex (1,2,3),true,(167361/1000000)⟩, ⟨areaIndex (1,2,4),true,(209907/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(140837/500000)⟩, ⟨areaIndex (1,2,8),true,(93971/250000)⟩, ⟨areaIndex (0,3,8),true,(140837/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[96, 61, 117, 13, 141, 25, 138],⟨areaIndex (0,1,8),true,(158729/1000000)⟩⟩, .regular ⟨.polynomial 24,[117, 13],⟨areaIndex (2,3,5),true,(173881/250000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 134, 126],⟨areaIndex (0,1,4),true,(300909/1000000)⟩⟩, .regular ⟨.polynomial 26,[136, 135, 8],⟨areaIndex (0,3,4),true,(309897/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 126, 16],⟨areaIndex (1,3,8),true,(15949/50000)⟩⟩, .regular ⟨.polynomial 31,[146, 1, 2, 142, 111],⟨areaIndex (0,1,3),true,(22271/125000)⟩⟩,
   .regular ⟨.polynomial 4,[147, 123, 12, 16, 9],⟨areaIndex (1,2,5),true,(269123/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 68, 132, 124, 103],⟨areaIndex (1,5,8),true,(62523/250000)⟩⟩,
   .regular ⟨.polynomial 9,[124, 2, 130, 145, 18, 141, 73],⟨areaIndex (1,2,7),true,(9587/50000)⟩⟩, .regular ⟨.polynomial 36,[146, 131, 24, 8, 142, 19, 10],⟨areaIndex (0,2,7),true,(96927/500000)⟩⟩,
   .regular ⟨.polynomial 33,[136, 126, 122, 1, 5, 128, 62],⟨areaIndex (2,3,7),true,(8913/40000)⟩⟩, .regular ⟨.polynomial 11,[136, 127, 72, 2, 134, 129, 63],⟨areaIndex (2,4,7),true,(218011/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(218011/1000000)⟩, ⟨areaIndex (2,3,7),true,(8913/40000)⟩, ⟨areaIndex (0,2,7),true,(96927/500000)⟩,
   ⟨areaIndex (1,2,7),true,(9587/50000)⟩, ⟨areaIndex (1,5,8),true,(62523/250000)⟩, ⟨areaIndex (1,2,5),true,(269123/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(22271/125000)⟩, ⟨areaIndex (1,3,8),true,(15949/50000)⟩, ⟨areaIndex (0,3,4),true,(309897/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(300909/1000000)⟩, ⟨areaIndex (2,3,5),true,(173881/250000)⟩, ⟨areaIndex (0,1,8),true,(158729/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[20, 124, 135, 10, 22, 127, 111],⟨areaIndex (2,4,8),true,(62749/250000)⟩⟩, .regular ⟨.polynomial 17,[4, 135, 129],⟨areaIndex (1,2,8),true,(18887/50000)⟩⟩,
   .support 21 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [0, 15] ⟨areaIndex (1,2,3),true,(84207/500000)⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[18, 131, 145, 5, 11, 136, 129],⟨areaIndex (3,4,7),true,(123941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[114, 77, 8, 139, 1, 137, 14],⟨areaIndex (2,3,8),true,(1917/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[89, 129, 134, 0, 2, 116],⟨areaIndex (1,3,8),false,(566791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[114, 69, 136, 6, 159, 15, 156],⟨areaIndex (0,1,7),true,(28733/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[115, 80, 136, 6, 160, 16, 157],⟨areaIndex (0,1,8),true,(79399/500000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 152, 144],⟨areaIndex (0,1,4),true,(75233/250000)⟩⟩, .regular ⟨.polynomial 26,[154, 153, 5],⟨areaIndex (0,3,4),true,(309941/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[163, 0, 1, 159, 128],⟨areaIndex (0,1,3),true,(178183/1000000)⟩⟩, .regular ⟨.polynomial 9,[139, 0, 145, 160, 9, 156, 88],⟨areaIndex (1,2,7),true,(96053/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(96053/500000)⟩, ⟨areaIndex (0,1,3),true,(178183/1000000)⟩, ⟨areaIndex (0,3,4),true,(309941/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(75233/250000)⟩, ⟨areaIndex (0,1,8),true,(79399/500000)⟩, ⟨areaIndex (0,1,7),true,(28733/250000)⟩,
   ⟨areaIndex (1,3,8),false,(566791/1000000)⟩, ⟨areaIndex (2,3,8),true,(1917/6250)⟩, ⟨areaIndex (3,4,7),true,(123941/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(84207/500000)⟩, ⟨areaIndex (1,2,8),true,(18887/50000)⟩, ⟨areaIndex (2,4,8),true,(62749/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[161, 146, 13, 4, 157, 10, 6],⟨areaIndex (0,2,7),true,(194341/1000000)⟩⟩, .regular ⟨.polynomial 11,[150, 141, 86, 1, 148, 143, 77],⟨areaIndex (2,4,7),true,(54521/250000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 148, 142],⟨areaIndex (1,2,8),true,(189053/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[30, 143, 157, 2, 5, 148, 141],⟨areaIndex (3,4,7),true,(123947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[124, 79, 146, 2, 169, 7, 166],⟨areaIndex (0,1,7),true,(22987/200000)⟩⟩, .regular ⟨.polynomial 25,[0, 161, 153],⟨areaIndex (0,1,4),true,(60187/200000)⟩⟩,
   .regular ⟨.polynomial 26,[163, 162, 2],⟨areaIndex (0,3,4),true,(309947/1000000)⟩⟩, .regular ⟨.polynomial 31,[172, 0, 1, 168, 137],⟨areaIndex (0,1,3),true,(35637/200000)⟩⟩,
   .regular ⟨.polynomial 9,[148, 0, 154, 169, 5, 165, 97],⟨areaIndex (1,2,7),true,(96089/500000)⟩⟩, .regular ⟨.polynomial 17,[0, 155, 149],⟨areaIndex (1,2,8),true,(189089/500000)⟩⟩,
   .regular ⟨.polynomial 9,[150, 2, 156, 171, 0, 167, 99],⟨areaIndex (1,2,7),true,(3003/15625)⟩⟩, .regular ⟨.polynomial 17,[0, 157, 151],⟨areaIndex (1,2,8),true,(23637/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(23637/62500)⟩, ⟨areaIndex (1,2,7),true,(3003/15625)⟩, ⟨areaIndex (1,2,8),true,(189089/500000)⟩,
   ⟨areaIndex (1,2,7),true,(96089/500000)⟩, ⟨areaIndex (0,1,3),true,(35637/200000)⟩, ⟨areaIndex (0,3,4),true,(309947/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(60187/200000)⟩, ⟨areaIndex (0,1,7),true,(22987/200000)⟩, ⟨areaIndex (3,4,7),true,(123947/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(189053/500000)⟩, ⟨areaIndex (2,4,7),true,(54521/250000)⟩, ⟨areaIndex (0,2,7),true,(194341/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 9,[152, 4, 158, 173, 0, 169, 101],⟨areaIndex (1,2,7),true,(38439/200000)⟩⟩, .regular ⟨.polynomial 17,[0, 159, 153],⟨areaIndex (1,2,8),true,(75639/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(75639/200000)⟩, ⟨areaIndex (1,2,7),true,(38439/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,8),true,(75639/200000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state11.contains) = true := by decide +kernel
  intro e he
  exact hb12 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpppStage1
