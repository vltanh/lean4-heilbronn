module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120359/1000000),(247841/1000000)), ((26431/250000),(373419/1000000)), ((66709/100000),(878177/1000000)), ((582537/1000000),(220941/250000)), ((66709/100000),(878177/1000000)), ((436259/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((428127/1000000),(636877/1000000)), ((408653/1000000),(74909/125000)), ((83999/250000),(616433/1000000)), ((677327/1000000),(433973/500000)), ((204383/250000),(1)), ((120363/1000000),(75567/125000))]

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
   Bracket.fact (1,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(267399476407/500000000000)⟩, ⟨areaIndex (2,4,5),false,(878177/1000000)⟩, ⟨areaIndex (2,3,5),false,(23061503169/25000000000)⟩,
   ⟨areaIndex (2,3,4),false,(33291/100000)⟩, ⟨areaIndex (1,3,5),false,(61731941571/62500000000)⟩, ⟨areaIndex (1,3,4),false,(283629767229/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(772453/1000000)⟩, ⟨areaIndex (1,2,4),false,(772453/1000000)⟩, ⟨areaIndex (0,4,5),false,(772480494457/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(879641/1000000)⟩, ⟨areaIndex (0,3,4),false,(28566333899/50000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(121823/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(148881484897/250000000000)⟩,
   ⟨areaIndex (1,3,5),true,(764233584961/1000000000000)⟩, ⟨areaIndex (1,2,7),true,(120009535163/1000000000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(213383500887/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(41671577993/100000000000)⟩,
   ⟨areaIndex (0,2,4),true,(66709/100000)⟩, ⟨areaIndex (0,2,3),true,(21433666101/50000000000)⟩, ⟨areaIndex (0,1,8),true,(24831256849/250000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(86644725197/500000000000)⟩,
   ⟨areaIndex (0,1,3),true,(21152788359/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (267399476407/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (878177/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (23061503169/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (33291/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (61731941571/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (283629767229/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (772453/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (772453/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (772480494457/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (879641/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (28566333899/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (121823/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (148881484897/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (764233584961/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (120009535163/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (213383500887/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (41671577993/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (66709/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (21433666101/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (24831256849/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (86644725197/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (21152788359/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,8) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 3 1 2 4 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 3 1 4 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 4 0 2 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 0 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 0 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 0 1 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 5 0 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (4,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[(2,3,7),(2,3,4)]), ((-1023/1000),[(2,3,7)]), ((1023/1000),[(2,4,7)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 7) (c := 8) (d := 4) (e := 3) (sg := false) (by decide) (by decide +kernel)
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

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (1,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (4,5,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 0 3 1 2 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 0 3 2 4 7 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 0 4 2 3 5 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 4 2 3 7 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 7 0 1 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,4,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,5) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,2,3,4)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,3,5,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,3,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (1,3,4) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,3,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,3,4,5)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (1,3,8) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 7 2 3 5 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 1 7 2 3 4 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,2,3,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,3,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,2,3,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,3,5,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨7,0,1,4,5⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 0 8 1 2 4 7

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 0 8 1 4 5 7

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 1 4 2 3 5 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 2 8 0 3 4 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 3 5 0 1 4 7

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 5 8 0 1 3 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 5 8 1 2 3 4

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 5 8 1 3 4 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,3,4,8)

def clause81 : Clause := [(relation81.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[34, 29, 16],⟨areaIndex (0,2,8),true,(399383/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 32, 14],⟨areaIndex (0,5,8),false,(507641/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[30, 27, 22],⟨areaIndex (1,2,4),true,(306009/1000000)⟩⟩, .regular ⟨.polynomial 3,[24, 19, 22, 21, 3],⟨areaIndex (2,4,7),true,(136857/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 17, 37, 21, 6],⟨areaIndex (0,5,8),true,(251913/1000000)⟩⟩, .regular ⟨.polynomial 5,[26, 18, 22, 20, 7],⟨areaIndex (4,5,8),true,(19619/200000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 38, 2, 48, 31, 43, 16],⟨areaIndex (1,2,7),true,(80063/500000)⟩⟩, .regular ⟨.polynomial 7,[33, 39, 19, 49, 32, 40, 17],⟨areaIndex (1,5,7),true,(58509/200000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 32, 24, 49, 7, 33, 15],⟨areaIndex (0,7,8),true,(94637/1000000)⟩⟩, .regular ⟨.polynomial 9,[42, 34, 23, 50, 41, 35, 14],⟨areaIndex (0,5,7),true,(296643/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[28, 34, 26, 36, 27, 35, 17],⟨areaIndex (5,7,8),true,(23297/200000)⟩⟩, .regular ⟨.polynomial 11,[44, 27, 24, 45, 42, 29, 9],⟨areaIndex (2,3,7),true,(43469/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(43469/200000)⟩, ⟨areaIndex (5,7,8),true,(23297/200000)⟩, ⟨areaIndex (0,5,7),true,(296643/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(94637/1000000)⟩, ⟨areaIndex (1,5,7),true,(58509/200000)⟩, ⟨areaIndex (1,2,7),true,(80063/500000)⟩,
   ⟨areaIndex (4,5,8),true,(19619/200000)⟩, ⟨areaIndex (0,5,8),true,(251913/1000000)⟩, ⟨areaIndex (2,4,7),true,(136857/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(306009/1000000)⟩, ⟨areaIndex (0,5,8),false,(507641/1000000)⟩, ⟨areaIndex (0,2,8),true,(399383/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 25, 42, 39, 50, 27, 21],⟨areaIndex (1,4,8),true,(5481/50000)⟩⟩, .regular ⟨.polynomial 13,[49, 26, 43, 35, 12, 28, 22],⟨areaIndex (2,4,8),true,(1489/8000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 3, 29, 30, 36, 25, 15],⟨areaIndex (3,7,8),true,(99503/1000000)⟩⟩, .regular ⟨.polynomial 15,[49, 6, 31],⟨areaIndex (0,2,8),true,(20051/50000)⟩⟩,
   .regular ⟨.polynomial 16,[48, 7, 1],⟨areaIndex (0,3,8),true,(14357/50000)⟩⟩, .regular ⟨.polynomial 17,[47, 12, 11],⟨areaIndex (0,4,5),true,(6922/15625)⟩⟩,
   .regular ⟨.polynomial 18,[36, 34, 7],⟨areaIndex (2,5,8),true,(60497/200000)⟩⟩, .regular ⟨.polynomial 19,[32, 4, 8],⟨areaIndex (3,5,7),true,(77247/250000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 31, 9],⟨areaIndex (4,5,7),true,(15379/50000)⟩⟩, .support 21 ⟨areaIndex (2,3,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [9, 24] ⟨areaIndex (2,4,7),true,(29323/200000)⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (0,2,5),true,(6922/15625)⟩⟩, .regular ⟨.polynomial 23,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(6922/15625)⟩, ⟨areaIndex (2,4,7),true,(29323/200000)⟩,
   ⟨areaIndex (4,5,7),true,(15379/50000)⟩, ⟨areaIndex (3,5,7),true,(77247/250000)⟩, ⟨areaIndex (2,5,8),true,(60497/200000)⟩,
   ⟨areaIndex (0,4,5),true,(6922/15625)⟩, ⟨areaIndex (0,3,8),true,(14357/50000)⟩, ⟨areaIndex (0,2,8),true,(20051/50000)⟩,
   ⟨areaIndex (3,7,8),true,(99503/1000000)⟩, ⟨areaIndex (2,4,8),true,(1489/8000)⟩, ⟨areaIndex (1,4,8),true,(5481/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[46],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[46],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[35, 6, 16, 58, 35],⟨areaIndex (0,5,7),false,(477653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[36, 7, 17, 59, 69, 54],⟨areaIndex (1,3,7),true,(1753/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[37, 8, 18, 60, 68, 32],⟨areaIndex (1,5,7),false,(503669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[38, 42, 24, 12, 66, 51],⟨areaIndex (2,3,8),true,(135931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[38, 24, 25, 60, 69, 55, 22],⟨areaIndex (1,7,8),true,(117023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[38, 9, 56, 24, 69, 15, 61],⟨areaIndex (0,7,8),true,(32821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[8, 45, 13, 2, 69, 41],⟨areaIndex (0,3,8),false,(113033/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[9, 46, 14, 3, 54, 48],⟨areaIndex (4,5,8),true,(4087/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[35, 13, 52, 12, 77, 75, 74],⟨areaIndex (0,1,7),true,(50751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[36, 1, 16, 21, 78, 76, 75],⟨areaIndex (0,1,8),true,(24131/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(24131/200000)⟩, ⟨areaIndex (0,1,7),true,(50751/500000)⟩, ⟨areaIndex (4,5,8),true,(4087/40000)⟩,
   ⟨areaIndex (0,3,8),false,(113033/250000)⟩, ⟨areaIndex (0,7,8),true,(32821/250000)⟩, ⟨areaIndex (1,7,8),true,(117023/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(135931/500000)⟩, ⟨areaIndex (1,5,7),false,(503669/1000000)⟩, ⟨areaIndex (1,3,7),true,(1753/12500)⟩,
   ⟨areaIndex (0,5,7),false,(477653/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[37, 2, 17, 22, 10, 11],⟨areaIndex (3,4,8),false,(1003/5000)⟩⟩, .regular ⟨.polynomial 25,[5, 26],⟨areaIndex (0,3,5),true,(754619/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[54, 23],⟨areaIndex (2,3,5),true,(699353/1000000)⟩⟩, .regular ⟨.polynomial 0,[73, 7, 55],⟨areaIndex (0,2,8),true,(437667/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[33, 9, 56],⟨areaIndex (1,2,8),true,(370149/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 52, 30],⟨areaIndex (4,5,7),true,(15583/50000)⟩⟩,
   .regular ⟨.polynomial 29,[79, 10, 2, 74, 9],⟨areaIndex (0,2,7),true,(214497/1000000)⟩⟩, .regular ⟨.polynomial 30,[80, 23, 75, 4, 52],⟨areaIndex (2,3,7),true,(224517/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[21, 57, 6, 25, 20],⟨areaIndex (0,5,8),true,(29709/100000)⟩⟩, .regular ⟨.polynomial 31,[17, 3, 70, 25, 16],⟨areaIndex (3,4,7),true,(14383/100000)⟩⟩,
   .regular ⟨.polynomial 32,[62, 88, 15, 83, 5, 78, 13],⟨areaIndex (1,2,7),true,(44379/200000)⟩⟩, .regular ⟨.polynomial 7,[73, 79, 5, 89, 72, 9, 57],⟨areaIndex (1,5,7),true,(156043/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(156043/500000)⟩, ⟨areaIndex (1,2,7),true,(44379/200000)⟩, ⟨areaIndex (3,4,7),true,(14383/100000)⟩,
   ⟨areaIndex (0,5,8),true,(29709/100000)⟩, ⟨areaIndex (2,3,7),true,(224517/1000000)⟩, ⟨areaIndex (0,2,7),true,(214497/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(15583/50000)⟩, ⟨areaIndex (1,2,8),true,(370149/1000000)⟩, ⟨areaIndex (0,2,8),true,(437667/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(699353/1000000)⟩, ⟨areaIndex (0,3,5),true,(754619/1000000)⟩, ⟨areaIndex (3,4,8),false,(1003/5000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 7,[74, 80, 6, 90, 73, 10, 19],⟨areaIndex (0,3,4),true,(44251/125000)⟩⟩, .regular ⟨.polynomial 33,[60, 86, 65, 0, 35, 81, 16],⟨areaIndex (2,4,7),true,(7971/40000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 80, 63, 86, 31, 1, 58],⟨areaIndex (2,3,8),true,(303129/1000000)⟩⟩, .regular ⟨.polynomial 9,[13, 76, 31, 92, 83, 77, 56],⟨areaIndex (0,5,7),true,(157871/500000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 77, 32, 93, 84, 78, 25],⟨areaIndex (1,3,4),true,(187487/500000)⟩⟩, .regular ⟨.polynomial 35,[9, 40, 69, 0, 2, 78, 60],⟨areaIndex (3,7,8),true,(56751/500000)⟩⟩,
   .regular ⟨.polynomial 10,[72, 41, 70, 80, 35, 79, 61],⟨areaIndex (5,7,8),true,(60657/500000)⟩⟩, .regular ⟨.polynomial 12,[96, 68, 85, 82, 19, 70, 64],⟨areaIndex (1,4,8),true,(179/1600)⟩⟩,
   .regular ⟨.polynomial 13,[92, 69, 86, 17, 16, 71, 65],⟨areaIndex (2,4,8),true,(190739/1000000)⟩⟩, .regular ⟨.polynomial 36,[99, 15, 19, 82, 97, 11, 61],⟨areaIndex (0,4,7),true,(137991/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 26, 74],⟨areaIndex (0,2,8),true,(438781/1000000)⟩⟩, .regular ⟨.polynomial 37,[91, 1, 13],⟨areaIndex (0,3,4),true,(374821/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(374821/1000000)⟩, ⟨areaIndex (0,2,8),true,(438781/1000000)⟩, ⟨areaIndex (0,4,7),true,(137991/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(190739/1000000)⟩, ⟨areaIndex (1,4,8),true,(179/1600)⟩, ⟨areaIndex (5,7,8),true,(60657/500000)⟩,
   ⟨areaIndex (3,7,8),true,(56751/500000)⟩, ⟨areaIndex (1,3,4),true,(187487/500000)⟩, ⟨areaIndex (0,5,7),true,(157871/500000)⟩,
   ⟨areaIndex (2,3,8),true,(303129/1000000)⟩, ⟨areaIndex (2,4,7),true,(7971/40000)⟩, ⟨areaIndex (0,3,4),true,(44251/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[27, 90, 23],⟨areaIndex (0,3,4),false,(139933/250000)⟩⟩, .regular ⟨.polynomial 16,[93, 29, 7],⟨areaIndex (0,3,8),true,(168893/500000)⟩⟩,
   .regular ⟨.polynomial 17,[92, 17, 28],⟨areaIndex (0,4,5),true,(98453/200000)⟩⟩, .regular ⟨.polynomial 18,[81, 79, 8],⟨areaIndex (2,5,8),true,(153657/500000)⟩⟩,
   .regular ⟨.polynomial 19,[77, 10, 9],⟨areaIndex (3,5,7),true,(40977/125000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (0,2,5),true,(98453/200000)⟩⟩,
   .regular ⟨.polynomial 23,[27],⟨areaIndex (3,4,5),false,(300647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[6, 21, 9, 99, 104, 103],⟨areaIndex (0,2,7),true,(108259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[77, 3, 16, 100, 77],⟨areaIndex (0,5,7),false,(18353/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[78, 4, 17, 101, 111, 96],⟨areaIndex (1,3,7),true,(71931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,4, false⟩,[79, 5, 18, 102, 10, 85],⟨areaIndex (3,4,7),true,(149517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[80, 84, 26, 9, 80],⟨areaIndex (0,5,8),false,(89771/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(89771/200000)⟩, ⟨areaIndex (3,4,7),true,(149517/1000000)⟩, ⟨areaIndex (1,3,7),true,(71931/500000)⟩,
   ⟨areaIndex (0,5,7),false,(18353/40000)⟩, ⟨areaIndex (0,2,7),true,(108259/500000)⟩, ⟨areaIndex (3,4,5),false,(300647/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(98453/200000)⟩, ⟨areaIndex (3,5,7),true,(40977/125000)⟩, ⟨areaIndex (2,5,8),true,(153657/500000)⟩,
   ⟨areaIndex (0,4,5),true,(98453/200000)⟩, ⟨areaIndex (0,3,8),true,(168893/500000)⟩, ⟨areaIndex (0,3,4),false,(139933/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[81, 85, 27, 10, 109, 33],⟨areaIndex (2,3,8),true,(78469/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,5,8, false⟩,[40, 19, 41, 105, 1, 86],⟨areaIndex (5,7,8),false,(199193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[82, 40, 29, 104, 39, 99, 26],⟨areaIndex (1,7,8),true,(241/2000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[82, 25, 100, 28, 39, 16, 105],⟨areaIndex (0,7,8),true,(35441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[52, 89, 12, 3, 113, 85],⟨areaIndex (0,3,8),false,(55931/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[53, 90, 13, 4, 98, 92],⟨areaIndex (4,5,8),true,(10267/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[79, 0, 14, 21, 121, 119, 118],⟨areaIndex (0,1,8),true,(15137/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[80, 1, 15, 22, 53, 12],⟨areaIndex (3,4,8),false,(39551/200000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 25],⟨areaIndex (0,3,5),true,(96241/125000)⟩⟩, .regular ⟨.polynomial 0,[13, 5, 97],⟨areaIndex (0,2,8),true,(225641/500000)⟩⟩,
   .regular ⟨.polynomial 39,[114, 24, 11],⟨areaIndex (0,3,4),true,(95127/250000)⟩⟩, .regular ⟨.polynomial 40,[115, 7, 29],⟨areaIndex (0,3,8),true,(174133/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(174133/500000)⟩, ⟨areaIndex (0,3,4),true,(95127/250000)⟩, ⟨areaIndex (0,2,8),true,(225641/500000)⟩,
   ⟨areaIndex (0,3,5),true,(96241/125000)⟩, ⟨areaIndex (3,4,8),false,(39551/200000)⟩, ⟨areaIndex (0,1,8),true,(15137/125000)⟩,
   ⟨areaIndex (4,5,8),true,(10267/100000)⟩, ⟨areaIndex (0,3,8),false,(55931/125000)⟩, ⟨areaIndex (0,7,8),true,(35441/250000)⟩,
   ⟨areaIndex (1,7,8),true,(241/2000)⟩, ⟨areaIndex (5,7,8),false,(199193/1000000)⟩, ⟨areaIndex (2,3,8),true,(78469/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[37, 9, 100],⟨areaIndex (1,2,8),true,(87079/200000)⟩⟩, .regular ⟨.polynomial 41,[15, 37, 20],⟨areaIndex (1,3,5),true,(195941/250000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 97, 31],⟨areaIndex (4,5,7),true,(39623/125000)⟩⟩, .regular ⟨.polynomial 29,[124, 11, 5, 119, 10],⟨areaIndex (0,2,7),true,(57403/250000)⟩⟩,
   .regular ⟨.polynomial 42,[130, 23, 120, 2, 97],⟨areaIndex (1,3,7),true,(145927/1000000)⟩⟩, .regular ⟨.polynomial 4,[23, 102, 8, 25, 65],⟨areaIndex (0,5,8),true,(62269/200000)⟩⟩,
   .regular ⟨.polynomial 43,[122, 3, 32, 25, 21],⟨areaIndex (3,4,7),true,(4071/25000)⟩⟩, .regular ⟨.polynomial 44,[123, 36, 15, 26, 22],⟨areaIndex (3,7,8),true,(1007/8000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 105, 8, 28, 20],⟨areaIndex (2,3,8),true,(331947/1000000)⟩⟩, .regular ⟨.polynomial 46,[29, 104, 109, 15, 19],⟨areaIndex (2,4,8),true,(95707/500000)⟩⟩,
   .regular ⟨.polynomial 32,[110, 136, 19, 131, 9, 126, 17],⟨areaIndex (1,2,7),true,(24111/100000)⟩⟩, .regular ⟨.polynomial 7,[121, 127, 8, 137, 120, 14, 34],⟨areaIndex (1,5,7),true,(20169/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(20169/62500)⟩, ⟨areaIndex (1,2,7),true,(24111/100000)⟩, ⟨areaIndex (2,4,8),true,(95707/500000)⟩,
   ⟨areaIndex (2,3,8),true,(331947/1000000)⟩, ⟨areaIndex (3,7,8),true,(1007/8000)⟩, ⟨areaIndex (3,4,7),true,(4071/25000)⟩,
   ⟨areaIndex (0,5,8),true,(62269/200000)⟩, ⟨areaIndex (1,3,7),true,(145927/1000000)⟩, ⟨areaIndex (0,2,7),true,(57403/250000)⟩,
   ⟨areaIndex (4,5,7),true,(39623/125000)⟩, ⟨areaIndex (1,3,5),true,(195941/250000)⟩, ⟨areaIndex (1,2,8),true,(87079/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[107, 133, 112, 13, 2, 128, 19],⟨areaIndex (2,4,7),true,(207969/1000000)⟩⟩, .regular ⟨.polynomial 9,[16, 122, 32, 138, 129, 123, 102],⟨areaIndex (0,5,7),true,(324003/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[17, 123, 33, 139, 130, 124, 29],⟨areaIndex (1,3,4),true,(16023/40000)⟩⟩, .regular ⟨.polynomial 10,[117, 43, 115, 125, 35, 124, 106],⟨areaIndex (5,7,8),true,(122167/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[19, 116, 113, 12, 16, 118, 28],⟨areaIndex (2,3,7),true,(279257/1000000)⟩⟩, .regular ⟨.polynomial 36,[143, 14, 20, 126, 141, 10, 105],⟨areaIndex (0,4,7),true,(71067/500000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 26, 118],⟨areaIndex (0,2,8),true,(58047/125000)⟩⟩, .regular ⟨.polynomial 37,[135, 1, 12],⟨areaIndex (0,3,4),true,(198987/500000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 134, 24],⟨areaIndex (0,3,4),false,(552203/1000000)⟩⟩, .regular ⟨.polynomial 16,[137, 29, 13],⟨areaIndex (0,3,8),true,(360639/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[136, 16, 28],⟨areaIndex (0,4,5),true,(101403/200000)⟩⟩, .regular ⟨.polynomial 47,[114, 8, 81],⟨areaIndex (1,2,3),false,(338939/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(338939/500000)⟩, ⟨areaIndex (0,4,5),true,(101403/200000)⟩, ⟨areaIndex (0,3,8),true,(360639/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(552203/1000000)⟩, ⟨areaIndex (0,3,4),true,(198987/500000)⟩, ⟨areaIndex (0,2,8),true,(58047/125000)⟩,
   ⟨areaIndex (0,4,7),true,(71067/500000)⟩, ⟨areaIndex (2,3,7),true,(279257/1000000)⟩, ⟨areaIndex (5,7,8),true,(122167/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(16023/40000)⟩, ⟨areaIndex (0,5,7),true,(324003/1000000)⟩, ⟨areaIndex (2,4,7),true,(207969/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 48,[19, 12, 43],⟨areaIndex (1,3,5),true,(796447/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 45, 122],⟨areaIndex (2,3,5),true,(732261/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[128, 126, 10],⟨areaIndex (2,5,8),true,(308167/1000000)⟩⟩, .regular ⟨.polynomial 19,[124, 19, 11],⟨areaIndex (3,5,7),true,(170521/500000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (0,2,5),true,(101403/200000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (3,4,5),false,(267739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[123, 2, 16, 146, 123],⟨areaIndex (0,5,7),false,(445599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[124, 3, 17, 147, 157, 6],⟨areaIndex (1,3,7),true,(37453/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,4, false⟩,[125, 4, 18, 148, 12, 131],⟨areaIndex (3,4,7),true,(164129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[126, 130, 27, 11, 126],⟨areaIndex (0,5,8),false,(213001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[127, 131, 28, 12, 155, 8],⟨areaIndex (2,3,8),true,(5399/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[128, 132, 29, 13, 155, 93, 140],⟨areaIndex (2,4,8),true,(12929/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(12929/62500)⟩, ⟨areaIndex (2,3,8),true,(5399/15625)⟩, ⟨areaIndex (0,5,8),false,(213001/500000)⟩,
   ⟨areaIndex (3,4,7),true,(164129/1000000)⟩, ⟨areaIndex (1,3,7),true,(37453/250000)⟩, ⟨areaIndex (0,5,7),false,(445599/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(267739/1000000)⟩, ⟨areaIndex (0,2,5),true,(101403/200000)⟩, ⟨areaIndex (3,5,7),true,(170521/500000)⟩,
   ⟨areaIndex (2,5,8),true,(308167/1000000)⟩, ⟨areaIndex (2,3,5),true,(732261/1000000)⟩, ⟨areaIndex (1,3,5),true,(796447/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[129, 133, 30, 14, 7, 96],⟨areaIndex (2,5,8),false,(24103/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[44, 29, 45, 153, 158, 18],⟨areaIndex (0,2,7),true,(116167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,5,8, false⟩,[45, 30, 46, 154, 4, 135],⟨areaIndex (5,7,8),false,(86513/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[131, 45, 33, 153, 88, 148, 27],⟨areaIndex (1,7,8),true,(15223/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[131, 27, 149, 29, 45, 21, 154],⟨areaIndex (0,7,8),true,(36319/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[101, 138, 14, 6, 162, 134],⟨areaIndex (0,3,8),false,(446621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,7, true⟩,[102, 139, 15, 7, 4, 158, 11],⟨areaIndex (0,7,8),false,(19309/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[103, 140, 16, 8, 101, 13],⟨areaIndex (3,4,8),false,(2929/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[104, 141, 17, 9, 149, 143],⟨areaIndex (4,5,8),true,(51379/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[130, 0, 18, 9, 172, 170, 169],⟨areaIndex (0,1,8),true,(60587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[9, 30, 146, 148, 17, 27],⟨areaIndex (0,2,7),true,(234253/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 31],⟨areaIndex (0,3,5),true,(774293/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(774293/1000000)⟩, ⟨areaIndex (0,2,7),true,(234253/1000000)⟩, ⟨areaIndex (0,1,8),true,(60587/500000)⟩,
   ⟨areaIndex (4,5,8),true,(51379/500000)⟩, ⟨areaIndex (3,4,8),false,(2929/15625)⟩, ⟨areaIndex (0,7,8),false,(19309/100000)⟩,
   ⟨areaIndex (0,3,8),false,(446621/1000000)⟩, ⟨areaIndex (0,7,8),true,(36319/250000)⟩, ⟨areaIndex (1,7,8),true,(15223/125000)⟩,
   ⟨areaIndex (5,7,8),false,(86513/500000)⟩, ⟨areaIndex (0,2,7),true,(116167/500000)⟩, ⟨areaIndex (2,5,8),false,(24103/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 0,[1, 7, 148],⟨areaIndex (0,2,8),true,(472529/1000000)⟩⟩, .regular ⟨.polynomial 39,[165, 31, 16],⟨areaIndex (0,3,4),true,(399263/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[166, 9, 42],⟨areaIndex (0,3,8),true,(364151/1000000)⟩⟩, .regular ⟨.polynomial 27,[40, 11, 151],⟨areaIndex (1,2,8),true,(227947/500000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 161, 19],⟨areaIndex (1,3,4),true,(406941/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 41, 25],⟨areaIndex (1,3,5),true,(406779/500000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 27, 151],⟨areaIndex (2,3,5),true,(746703/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 150, 39],⟨areaIndex (4,5,7),true,(12717/40000)⟩⟩,
   .regular ⟨.polynomial 42,[182, 28, 172, 2, 149],⟨areaIndex (1,3,7),true,(151621/1000000)⟩⟩, .regular ⟨.polynomial 52,[4, 2, 33, 27, 145],⟨areaIndex (2,3,4),true,(30973/250000)⟩⟩,
   .regular ⟨.polynomial 4,[29, 155, 10, 31, 118],⟨areaIndex (0,5,8),true,(39383/125000)⟩⟩, .regular ⟨.polynomial 53,[45, 159, 18, 161, 20],⟨areaIndex (0,2,7),true,(252233/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(252233/1000000)⟩, ⟨areaIndex (0,5,8),true,(39383/125000)⟩, ⟨areaIndex (2,3,4),true,(30973/250000)⟩,
   ⟨areaIndex (1,3,7),true,(151621/1000000)⟩, ⟨areaIndex (4,5,7),true,(12717/40000)⟩, ⟨areaIndex (2,3,5),true,(746703/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(406779/500000)⟩, ⟨areaIndex (1,3,4),true,(406941/1000000)⟩, ⟨areaIndex (1,2,8),true,(227947/500000)⟩,
   ⟨areaIndex (0,3,8),true,(364151/1000000)⟩, ⟨areaIndex (0,3,4),true,(399263/1000000)⟩, ⟨areaIndex (0,2,8),true,(472529/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 43,[176, 4, 42, 32, 29],⟨areaIndex (3,4,7),true,(5473/31250)⟩⟩, .regular ⟨.polynomial 54,[163, 156, 161, 5, 22],⟨areaIndex (2,4,7),true,(55217/250000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 157, 176, 22, 19],⟨areaIndex (1,4,8),true,(58509/500000)⟩⟩, .regular ⟨.polynomial 45,[14, 160, 12, 36, 29],⟨areaIndex (2,3,8),true,(366581/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[164, 190, 24, 185, 12, 180, 22],⟨areaIndex (1,2,7),true,(123529/500000)⟩⟩, .regular ⟨.polynomial 7,[175, 181, 9, 191, 174, 17, 44],⟨areaIndex (1,5,7),true,(328127/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 175, 38, 191, 182, 176, 155],⟨areaIndex (0,5,7),true,(328759/1000000)⟩⟩, .regular ⟨.polynomial 9,[19, 176, 39, 192, 183, 177, 36],⟨areaIndex (1,3,4),true,(10463/25000)⟩⟩,
   .regular ⟨.polynomial 35,[51, 5, 168, 0, 4, 177, 159],⟨areaIndex (3,7,8),true,(136827/1000000)⟩⟩, .regular ⟨.polynomial 10,[171, 6, 169, 179, 42, 178, 160],⟨areaIndex (5,7,8),true,(122889/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[22, 170, 167, 10, 19, 172, 36],⟨areaIndex (2,3,7),true,(303597/1000000)⟩⟩, .regular ⟨.polynomial 36,[197, 15, 23, 180, 195, 10, 159],⟨areaIndex (0,4,7),true,(17983/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(17983/125000)⟩, ⟨areaIndex (2,3,7),true,(303597/1000000)⟩, ⟨areaIndex (5,7,8),true,(122889/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(136827/1000000)⟩, ⟨areaIndex (1,3,4),true,(10463/25000)⟩, ⟨areaIndex (0,5,7),true,(328759/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(328127/1000000)⟩, ⟨areaIndex (1,2,7),true,(123529/500000)⟩, ⟨areaIndex (2,3,8),true,(366581/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(58509/500000)⟩, ⟨areaIndex (2,4,7),true,(55217/250000)⟩, ⟨areaIndex (3,4,7),true,(5473/31250)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 15,[12, 31, 172],⟨areaIndex (0,2,8),true,(490509/1000000)⟩⟩, .regular ⟨.polynomial 56,[23, 166, 43],⟨areaIndex (0,4,5),false,(748117/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[190, 2, 13],⟨areaIndex (0,3,4),true,(103/250)⟩⟩, .regular ⟨.polynomial 38,[33, 189, 31],⟨areaIndex (0,3,4),false,(541077/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[192, 35, 7],⟨areaIndex (0,3,8),true,(375103/1000000)⟩⟩, .regular ⟨.polynomial 17,[191, 18, 32],⟨areaIndex (0,4,5),true,(255411/500000)⟩⟩,
   .regular ⟨.polynomial 47,[169, 10, 136],⟨areaIndex (1,2,3),false,(659933/1000000)⟩⟩, .regular ⟨.polynomial 48,[22, 13, 51],⟨areaIndex (1,3,5),true,(82079/100000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 53, 177],⟨areaIndex (2,3,5),true,(191937/250000)⟩⟩, .regular ⟨.polynomial 18,[183, 181, 11],⟨areaIndex (2,5,8),true,(308889/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[179, 13, 12],⟨areaIndex (3,5,7),true,(88179/250000)⟩⟩, .regular ⟨.polynomial 20,[38, 178, 13],⟨areaIndex (4,5,7),true,(318647/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(318647/1000000)⟩, ⟨areaIndex (3,5,7),true,(88179/250000)⟩, ⟨areaIndex (2,5,8),true,(308889/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(191937/250000)⟩, ⟨areaIndex (1,3,5),true,(82079/100000)⟩, ⟨areaIndex (1,2,3),false,(659933/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(255411/500000)⟩, ⟨areaIndex (0,3,8),true,(375103/1000000)⟩, ⟨areaIndex (0,3,4),false,(541077/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(103/250)⟩, ⟨areaIndex (0,4,5),false,(748117/1000000)⟩, ⟨areaIndex (0,2,8),true,(490509/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 22,[6],⟨areaIndex (0,2,5),true,(255411/500000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (3,4,5),false,(58063/250000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (2,4,5),false,(219027/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[180, 4, 20, 203, 180],⟨areaIndex (0,5,7),false,(17357/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[181, 5, 21, 204, 214, 8],⟨areaIndex (1,3,7),true,(19329/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[182, 6, 22, 205, 213, 177],⟨areaIndex (1,5,7),false,(89989/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[183, 187, 31, 13, 183],⟨areaIndex (0,5,8),false,(205769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[184, 188, 32, 14, 212, 10],⟨areaIndex (2,3,8),true,(37271/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[185, 189, 33, 15, 212, 150, 197],⟨areaIndex (2,4,8),true,(223307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,5,8, false⟩,[51, 24, 52, 209, 2, 190],⟨areaIndex (5,7,8),false,(161729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[20, 49, 35, 208, 143, 203, 28],⟨areaIndex (1,7,8),true,(30849/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[186, 33, 204, 30, 49, 22, 209],⟨areaIndex (0,7,8),true,(74457/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(74457/500000)⟩, ⟨areaIndex (1,7,8),true,(30849/250000)⟩, ⟨areaIndex (5,7,8),false,(161729/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(223307/1000000)⟩, ⟨areaIndex (2,3,8),true,(37271/100000)⟩, ⟨areaIndex (0,5,8),false,(205769/500000)⟩,
   ⟨areaIndex (1,5,7),false,(89989/200000)⟩, ⟨areaIndex (1,3,7),true,(19329/125000)⟩, ⟨areaIndex (0,5,7),false,(17357/40000)⟩,
   ⟨areaIndex (2,4,5),false,(219027/250000)⟩, ⟨areaIndex (3,4,5),false,(58063/250000)⟩, ⟨areaIndex (0,2,5),true,(255411/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[156, 193, 14, 4, 217, 189],⟨areaIndex (0,3,8),false,(445921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[157, 194, 15, 5, 12, 49],⟨areaIndex (0,5,8),true,(316071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,7, true⟩,[158, 195, 16, 6, 38, 214, 10],⟨areaIndex (0,7,8),false,(4603/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[159, 196, 17, 7, 20, 189],⟨areaIndex (1,2,8),false,(654929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[160, 197, 18, 8, 160],⟨areaIndex (2,3,8),false,(505111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[161, 198, 19, 9, 206, 200],⟨areaIndex (4,5,8),true,(6427/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[15, 18, 204, 40, 229, 227, 226],⟨areaIndex (0,1,7),true,(50761/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 1, 21, 10, 230, 228, 227],⟨areaIndex (0,1,8),true,(121307/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[44, 8, 204],⟨areaIndex (0,2,8),true,(494147/1000000)⟩⟩, .regular ⟨.polynomial 1,[28, 7, 202],⟨areaIndex (0,3,5),true,(392087/500000)⟩⟩,
   .regular ⟨.polynomial 40,[222, 10, 37],⟨areaIndex (0,3,8),true,(378741/1000000)⟩⟩, .regular ⟨.polynomial 27,[42, 12, 207],⟨areaIndex (1,2,8),true,(231727/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(231727/500000)⟩, ⟨areaIndex (0,3,8),true,(378741/1000000)⟩, ⟨areaIndex (0,3,5),true,(392087/500000)⟩,
   ⟨areaIndex (0,2,8),true,(494147/1000000)⟩, ⟨areaIndex (0,1,8),true,(121307/1000000)⟩, ⟨areaIndex (0,1,7),true,(50761/500000)⟩,
   ⟨areaIndex (4,5,8),true,(6427/62500)⟩, ⟨areaIndex (2,3,8),false,(505111/1000000)⟩, ⟨areaIndex (1,2,8),false,(654929/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(4603/25000)⟩, ⟨areaIndex (0,5,8),true,(316071/1000000)⟩, ⟨areaIndex (0,3,8),false,(445921/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 27,[8, 13, 208],⟨areaIndex (1,2,7),false,(438533/1000000)⟩⟩, .regular ⟨.polynomial 50,[20, 218, 48],⟨areaIndex (1,3,4),true,(26423/62500)⟩⟩,
   .regular ⟨.polynomial 41,[21, 44, 27],⟨areaIndex (1,3,5),true,(33419/40000)⟩⟩, .regular ⟨.polynomial 57,[22, 16, 42],⟨areaIndex (1,3,8),true,(82971/200000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 30, 209],⟨areaIndex (2,3,5),true,(774599/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 208, 43],⟨areaIndex (4,5,7),true,(318721/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[240, 31, 230, 3, 207],⟨areaIndex (1,3,7),true,(19523/125000)⟩⟩, .regular ⟨.polynomial 52,[5, 2, 36, 29, 203],⟨areaIndex (2,3,4),true,(44093/250000)⟩⟩,
   .regular ⟨.polynomial 53,[49, 216, 20, 218, 22],⟨areaIndex (0,2,7),true,(274679/1000000)⟩⟩, .regular ⟨.polynomial 58,[51, 217, 22, 219, 23],⟨areaIndex (1,2,7),true,(259641/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[220, 213, 218, 4, 24],⟨areaIndex (2,4,7),true,(118377/500000)⟩⟩, .regular ⟨.polynomial 55,[15, 214, 233, 24, 20],⟨areaIndex (1,4,8),true,(309/2500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(309/2500)⟩, ⟨areaIndex (2,4,7),true,(118377/500000)⟩, ⟨areaIndex (1,2,7),true,(259641/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(274679/1000000)⟩, ⟨areaIndex (2,3,4),true,(44093/250000)⟩, ⟨areaIndex (1,3,7),true,(19523/125000)⟩,
   ⟨areaIndex (4,5,7),true,(318721/1000000)⟩, ⟨areaIndex (2,3,5),true,(774599/1000000)⟩, ⟨areaIndex (1,3,8),true,(82971/200000)⟩,
   ⟨areaIndex (1,3,5),true,(33419/40000)⟩, ⟨areaIndex (1,3,4),true,(26423/62500)⟩, ⟨areaIndex (1,2,7),false,(438533/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 45,[15, 217, 13, 38, 19],⟨areaIndex (0,5,8),true,(322591/1000000)⟩⟩, .regular ⟨.polynomial 45,[16, 218, 14, 39, 30],⟨areaIndex (2,3,8),true,(19797/50000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 219, 10, 40, 21],⟨areaIndex (1,5,8),true,(13561/40000)⟩⟩, .regular ⟨.polynomial 7,[233, 239, 9, 249, 232, 17, 47],⟨areaIndex (1,5,7),true,(168411/500000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 28, 221, 7, 42, 240, 23],⟨areaIndex (0,5,7),true,(5247/15625)⟩⟩, .regular ⟨.polynomial 9,[19, 234, 42, 250, 241, 235, 37],⟨areaIndex (1,3,4),true,(436559/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[55, 6, 226, 0, 4, 235, 217],⟨areaIndex (3,7,8),true,(148807/1000000)⟩⟩, .regular ⟨.polynomial 10,[229, 7, 227, 237, 45, 236, 218],⟨areaIndex (5,7,8),true,(15471/125000)⟩⟩,
   .regular ⟨.polynomial 61,[233, 13, 15, 237, 186, 38, 19],⟨areaIndex (3,4,5),true,(3899/40000)⟩⟩, .regular ⟨.polynomial 61,[187, 39, 43, 20, 16, 238, 234],⟨areaIndex (1,3,7),false,(241349/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[24, 230, 227, 13, 23, 232, 39],⟨areaIndex (2,3,7),true,(324869/1000000)⟩⟩, .regular ⟨.polynomial 62,[26, 34, 9],⟨areaIndex (0,2,3),true,(222083/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(222083/500000)⟩, ⟨areaIndex (2,3,7),true,(324869/1000000)⟩, ⟨areaIndex (1,3,7),false,(241349/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(3899/40000)⟩, ⟨areaIndex (5,7,8),true,(15471/125000)⟩, ⟨areaIndex (3,7,8),true,(148807/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(436559/1000000)⟩, ⟨areaIndex (0,5,7),true,(5247/15625)⟩, ⟨areaIndex (1,5,7),true,(168411/500000)⟩,
   ⟨areaIndex (1,5,8),true,(13561/40000)⟩, ⟨areaIndex (2,3,8),true,(19797/50000)⟩, ⟨areaIndex (0,5,8),true,(322591/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[15, 36, 232],⟨areaIndex (0,2,8),true,(516593/1000000)⟩⟩, .regular ⟨.polynomial 56,[58, 226, 47],⟨areaIndex (0,4,5),false,(699893/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[27, 13, 231],⟨areaIndex (0,3,5),true,(198583/250000)⟩⟩, .regular ⟨.polynomial 16,[251, 39, 8],⟨areaIndex (0,3,8),true,(390721/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[250, 15, 34],⟨areaIndex (0,4,5),true,(518423/1000000)⟩⟩, .regular ⟨.polynomial 47,[228, 11, 195],⟨areaIndex (1,2,3),false,(320947/500000)⟩⟩,
   .regular ⟨.polynomial 64,[20, 8, 7],⟨areaIndex (1,2,3),true,(343161/1000000)⟩⟩, .regular ⟨.polynomial 65,[27, 16, 236],⟨areaIndex (1,3,5),true,(5293/6250)⟩⟩,
   .regular ⟨.polynomial 49,[18, 58, 237],⟨areaIndex (2,3,5),true,(797829/1000000)⟩⟩, .regular ⟨.polynomial 18,[243, 241, 13],⟨areaIndex (2,5,8),true,(38721/125000)⟩⟩,
   .regular ⟨.polynomial 19,[239, 15, 14],⟨areaIndex (3,5,7),true,(14623/40000)⟩⟩, .regular ⟨.polynomial 20,[41, 238, 15],⟨areaIndex (4,5,7),true,(799/2500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(799/2500)⟩, ⟨areaIndex (3,5,7),true,(14623/40000)⟩, ⟨areaIndex (2,5,8),true,(38721/125000)⟩,
   ⟨areaIndex (2,3,5),true,(797829/1000000)⟩, ⟨areaIndex (1,3,5),true,(5293/6250)⟩, ⟨areaIndex (1,2,3),true,(343161/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(320947/500000)⟩, ⟨areaIndex (0,4,5),true,(518423/1000000)⟩, ⟨areaIndex (0,3,8),true,(390721/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(198583/250000)⟩, ⟨areaIndex (0,4,5),false,(699893/1000000)⟩, ⟨areaIndex (0,2,8),true,(516593/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(518423/1000000)⟩⟩, .regular ⟨.polynomial 23,[16],⟨areaIndex (2,3,5),false,(36101/40000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (3,4,5),false,(202171/1000000)⟩⟩, .regular ⟨.polynomial 24,[31],⟨areaIndex (2,4,5),false,(205907/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[241, 5, 23, 264, 241],⟨areaIndex (0,5,7),false,(210533/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[242, 6, 24, 265, 275, 9],⟨areaIndex (1,3,7),true,(19983/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[243, 7, 25, 266, 274, 238],⟨areaIndex (1,5,7),false,(434147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[244, 248, 30, 15, 244],⟨areaIndex (0,5,8),false,(4949/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[245, 249, 31, 16, 276, 240],⟨areaIndex (1,5,8),false,(43473/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[246, 250, 32, 17, 21, 12],⟨areaIndex (2,3,8),true,(20067/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[247, 251, 33, 18, 274, 212, 259],⟨areaIndex (2,4,8),true,(120531/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[248, 252, 34, 19, 10, 9],⟨areaIndex (2,5,8),false,(35141/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(35141/100000)⟩, ⟨areaIndex (2,4,8),true,(120531/500000)⟩, ⟨areaIndex (2,3,8),true,(20067/50000)⟩,
   ⟨areaIndex (1,5,8),false,(43473/100000)⟩, ⟨areaIndex (0,5,8),false,(4949/12500)⟩, ⟨areaIndex (1,5,7),false,(434147/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(19983/125000)⟩, ⟨areaIndex (0,5,7),false,(210533/500000)⟩, ⟨areaIndex (2,4,5),false,(205907/250000)⟩,
   ⟨areaIndex (3,4,5),false,(202171/1000000)⟩, ⟨areaIndex (2,3,5),false,(36101/40000)⟩, ⟨areaIndex (0,2,5),true,(518423/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,5,8, false⟩,[59, 29, 60, 272, 4, 253],⟨areaIndex (5,7,8),false,(6003/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[23, 55, 36, 271, 54, 266, 33],⟨areaIndex (1,7,8),true,(2533/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[249, 39, 267, 40, 54, 25, 272],⟨areaIndex (0,7,8),true,(76337/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[13, 16, 261, 28, 217, 12],⟨areaIndex (3,4,7),false,(47419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[14, 257, 18, 6, 28, 253],⟨areaIndex (0,3,8),false,(441317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[15, 258, 19, 7, 16, 26],⟨areaIndex (0,5,8),true,(163027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,7, true⟩,[16, 259, 20, 8, 45, 278, 13],⟨areaIndex (0,7,8),false,(86467/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[17, 260, 21, 9, 25, 253],⟨areaIndex (1,2,8),false,(324023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[18, 261, 22, 10, 25, 252],⟨areaIndex (1,3,8),false,(511567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[19, 262, 23, 11, 19],⟨areaIndex (2,3,8),false,(499757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[20, 263, 24, 12, 224, 19],⟨areaIndex (3,4,8),false,(154803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[21, 264, 25, 13, 272, 38],⟨areaIndex (4,5,8),true,(13121/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(13121/125000)⟩, ⟨areaIndex (3,4,8),false,(154803/1000000)⟩, ⟨areaIndex (2,3,8),false,(499757/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(511567/1000000)⟩, ⟨areaIndex (1,2,8),false,(324023/500000)⟩, ⟨areaIndex (0,7,8),false,(86467/500000)⟩,
   ⟨areaIndex (0,5,8),true,(163027/500000)⟩, ⟨areaIndex (0,3,8),false,(441317/1000000)⟩, ⟨areaIndex (3,4,7),false,(47419/200000)⟩,
   ⟨areaIndex (0,7,8),true,(76337/500000)⟩, ⟨areaIndex (1,7,8),true,(2533/20000)⟩, ⟨areaIndex (5,7,8),false,(6003/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[20, 24, 270, 49, 295, 293, 292],⟨areaIndex (0,1,7),true,(20413/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[21, 1, 27, 14, 296, 294, 293],⟨areaIndex (0,1,8),true,(123197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 42, 270, 272, 275, 15],⟨areaIndex (2,4,7),true,(123731/500000)⟩⟩, .regular ⟨.polynomial 0,[54, 12, 271],⟨areaIndex (0,2,8),true,(520353/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[36, 10, 269],⟨areaIndex (0,3,5),true,(32391/40000)⟩⟩, .regular ⟨.polynomial 40,[289, 14, 46],⟨areaIndex (0,3,8),true,(394481/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[56, 16, 274],⟨areaIndex (1,2,8),true,(479291/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 17, 275],⟨areaIndex (1,2,7),false,(107099/250000)⟩⟩,
   .regular ⟨.polynomial 57,[26, 18, 49],⟨areaIndex (1,3,8),true,(435321/1000000)⟩⟩, .regular ⟨.polynomial 51,[23, 35, 274],⟨areaIndex (2,3,5),true,(201027/250000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 273, 50],⟨areaIndex (4,5,7),true,(40217/125000)⟩⟩, .regular ⟨.polynomial 66,[6, 20, 295, 17, 18],⟨areaIndex (0,5,7),true,(87213/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(87213/250000)⟩, ⟨areaIndex (4,5,7),true,(40217/125000)⟩, ⟨areaIndex (2,3,5),true,(201027/250000)⟩,
   ⟨areaIndex (1,3,8),true,(435321/1000000)⟩, ⟨areaIndex (1,2,7),false,(107099/250000)⟩, ⟨areaIndex (1,2,8),true,(479291/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(394481/1000000)⟩, ⟨areaIndex (0,3,5),true,(32391/40000)⟩, ⟨areaIndex (0,2,8),true,(520353/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(123731/500000)⟩, ⟨areaIndex (0,1,8),true,(123197/1000000)⟩, ⟨areaIndex (0,1,7),true,(20413/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 52,[42, 33, 268, 238, 2],⟨areaIndex (1,3,4),false,(537257/1000000)⟩⟩, .regular ⟨.polynomial 67,[12, 38, 297, 57, 32],⟨areaIndex (1,3,7),true,(163007/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[13, 3, 2, 291, 31],⟨areaIndex (0,4,7),true,(75183/500000)⟩⟩, .regular ⟨.polynomial 53,[3, 283, 24, 285, 26],⟨areaIndex (0,2,7),true,(31079/100000)⟩⟩,
   .regular ⟨.polynomial 43,[300, 5, 1, 41, 35],⟨areaIndex (3,4,7),true,(20161/100000)⟩⟩, .regular ⟨.polynomial 44,[301, 57, 26, 42, 36],⟨areaIndex (3,7,8),true,(159889/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[4, 15, 295, 55, 26],⟨areaIndex (1,2,7),true,(297563/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 8, 296, 44, 27],⟨areaIndex (1,5,7),true,(72919/200000)⟩⟩,
   .regular ⟨.polynomial 70,[6, 283, 297, 2, 28],⟨areaIndex (1,7,8),true,(25331/200000)⟩⟩, .regular ⟨.polynomial 71,[291, 3, 289, 46, 32],⟨areaIndex (2,3,7),true,(40703/125000)⟩⟩,
   .regular ⟨.polynomial 54,[292, 285, 290, 11, 33],⟨areaIndex (2,4,7),true,(257007/1000000)⟩⟩, .regular ⟨.polynomial 55,[21, 286, 305, 2, 28],⟨areaIndex (1,4,8),true,(33591/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(33591/250000)⟩, ⟨areaIndex (2,4,7),true,(257007/1000000)⟩, ⟨areaIndex (2,3,7),true,(40703/125000)⟩,
   ⟨areaIndex (1,7,8),true,(25331/200000)⟩, ⟨areaIndex (1,5,7),true,(72919/200000)⟩, ⟨areaIndex (1,2,7),true,(297563/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(159889/1000000)⟩, ⟨areaIndex (3,4,7),true,(20161/100000)⟩, ⟨areaIndex (0,2,7),true,(31079/100000)⟩,
   ⟨areaIndex (0,4,7),true,(75183/500000)⟩, ⟨areaIndex (1,3,7),true,(163007/1000000)⟩, ⟨areaIndex (1,3,4),false,(537257/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 45,[20, 289, 18, 50, 26],⟨areaIndex (0,5,8),true,(170673/500000)⟩⟩, .regular ⟨.polynomial 45,[21, 290, 19, 51, 41],⟨areaIndex (2,3,8),true,(43087/100000)⟩⟩,
   .regular ⟨.polynomial 72,[1, 294, 35, 52, 37],⟨areaIndex (0,2,8),true,(526661/1000000)⟩⟩, .regular ⟨.polynomial 59,[20, 292, 18, 53, 29],⟨areaIndex (1,5,8),true,(359019/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[54, 291, 296, 28, 39],⟨areaIndex (2,4,8),true,(257007/1000000)⟩⟩, .regular ⟨.polynomial 7,[307, 313, 18, 323, 306, 24, 46],⟨areaIndex (0,3,4),true,(10661/25000)⟩⟩,
   .regular ⟨.polynomial 73,[7, 28, 307, 3, 11, 312, 35],⟨areaIndex (1,2,4),true,(626339/1000000)⟩⟩, .regular ⟨.polynomial 74,[20, 29, 11, 313, 308, 6, 36],⟨areaIndex (1,4,5),true,(608841/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[27, 309, 57, 325, 316, 0, 19],⟨areaIndex (0,5,7),true,(181739/500000)⟩⟩, .regular ⟨.polynomial 9,[28, 310, 58, 326, 317, 1, 52],⟨areaIndex (1,3,4),true,(463779/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[24, 10, 299, 3, 60, 0, 36],⟨areaIndex (1,4,5),true,(310107/500000)⟩⟩, .regular ⟨.polynomial 35,[13, 11, 303, 1, 9, 312, 294],⟨areaIndex (3,7,8),true,(2568/15625)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(2568/15625)⟩, ⟨areaIndex (1,4,5),true,(310107/500000)⟩, ⟨areaIndex (1,3,4),true,(463779/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(181739/500000)⟩, ⟨areaIndex (1,4,5),true,(608841/1000000)⟩, ⟨areaIndex (1,2,4),true,(626339/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(10661/25000)⟩, ⟨areaIndex (2,4,8),true,(257007/1000000)⟩, ⟨areaIndex (1,5,8),true,(359019/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(526661/1000000)⟩, ⟨areaIndex (2,3,8),true,(43087/100000)⟩, ⟨areaIndex (0,5,8),true,(170673/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 10,[306, 12, 304, 1, 62, 313, 295],⟨areaIndex (5,7,8),true,(64071/500000)⟩⟩, .regular ⟨.polynomial 10,[307, 13, 305, 2, 63, 314, 48],⟨areaIndex (1,2,4),true,(164891/250000)⟩⟩,
   .regular ⟨.polynomial 61,[311, 24, 28, 315, 264, 55, 30],⟨areaIndex (3,4,5),true,(5141/40000)⟩⟩, .regular ⟨.polynomial 76,[9, 307, 24, 13, 323, 10, 47],⟨areaIndex (0,2,8),true,(270669/500000)⟩⟩,
   .regular ⟨.polynomial 77,[333, 65, 317, 35, 39, 1, 296],⟨areaIndex (0,4,7),true,(30733/200000)⟩⟩, .regular ⟨.polynomial 78,[335, 4, 325, 13, 40, 306, 57],⟨areaIndex (1,3,7),true,(40769/250000)⟩⟩,
   .regular ⟨.polynomial 79,[8, 68, 4, 307, 268, 57, 72],⟨areaIndex (4,5,8),true,(11213/100000)⟩⟩, .regular ⟨.polynomial 80,[9, 6, 320, 308, 1, 0, 51],⟨areaIndex (1,5,8),true,(18213/50000)⟩⟩,
   .regular ⟨.polynomial 62,[4, 51, 18],⟨areaIndex (0,2,3),true,(530891/1000000)⟩⟩, .regular ⟨.polynomial 37,[329, 4, 28],⟨areaIndex (0,3,4),true,(17931/40000)⟩⟩,
   .regular ⟨.polynomial 16,[330, 55, 10],⟨areaIndex (0,3,8),true,(205013/500000)⟩⟩, .regular ⟨.polynomial 81,[50, 23, 48],⟨areaIndex (1,3,4),false,(266003/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(266003/500000)⟩, ⟨areaIndex (0,3,8),true,(205013/500000)⟩, ⟨areaIndex (0,3,4),true,(17931/40000)⟩,
   ⟨areaIndex (0,2,3),true,(530891/1000000)⟩, ⟨areaIndex (1,5,8),true,(18213/50000)⟩, ⟨areaIndex (4,5,8),true,(11213/100000)⟩,
   ⟨areaIndex (1,3,7),true,(40769/250000)⟩, ⟨areaIndex (0,4,7),true,(30733/200000)⟩, ⟨areaIndex (0,2,8),true,(270669/500000)⟩,
   ⟨areaIndex (3,4,5),true,(5141/40000)⟩, ⟨areaIndex (1,2,4),true,(164891/250000)⟩, ⟨areaIndex (5,7,8),true,(64071/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 81,[14, 24, 49],⟨areaIndex (1,3,8),true,(22167/50000)⟩⟩, .regular ⟨.polynomial 65,[0, 5, 314],⟨areaIndex (1,3,5),true,(4503/5000)⟩⟩,
   .regular ⟨.polynomial 49,[24, 76, 315],⟨areaIndex (2,3,5),true,(416819/500000)⟩⟩, .regular ⟨.polynomial 18,[321, 319, 14],⟨areaIndex (2,5,8),true,(157071/500000)⟩⟩,
   .regular ⟨.polynomial 19,[317, 16, 15],⟨areaIndex (3,5,7),true,(192747/500000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (2,3,5),false,(34859/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[315, 1, 21, 338, 315],⟨areaIndex (0,5,7),false,(401147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[316, 2, 22, 339, 349, 5],⟨areaIndex (1,3,7),true,(271/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,4, false⟩,[317, 3, 23, 340, 10, 17],⟨areaIndex (3,4,7),true,(5251/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[318, 322, 32, 10, 12, 6],⟨areaIndex (2,3,8),true,(444711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[10, 1, 335, 2, 56, 11, 340],⟨areaIndex (0,7,8),true,(160341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,7, true⟩,[5, 324, 7, 1, 43, 343, 4],⟨areaIndex (0,7,8),false,(147047/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(147047/1000000)⟩, ⟨areaIndex (0,7,8),true,(160341/1000000)⟩, ⟨areaIndex (2,3,8),true,(444711/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(5251/25000)⟩, ⟨areaIndex (1,3,7),true,(271/1600)⟩, ⟨areaIndex (0,5,7),false,(401147/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(34859/40000)⟩, ⟨areaIndex (3,5,7),true,(192747/500000)⟩, ⟨areaIndex (2,5,8),true,(157071/500000)⟩,
   ⟨areaIndex (2,3,5),true,(416819/500000)⟩, ⟨areaIndex (1,3,5),true,(4503/5000)⟩, ⟨areaIndex (1,3,8),true,(22167/50000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (0,7,8)) (low := (160341/1000000))
    (high := (147047/1000000)) hb26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmppmStage1
