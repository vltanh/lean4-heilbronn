module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmppmmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((125761/1000000),(130133/250000)), ((130663/1000000),(73299/250000)), ((93/250),(217331/250000)), ((55193/125000),(209231/250000)), ((130663/1000000),(73299/250000)), ((55343/125000),(209231/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((403751/1000000),(791747/1000000)), ((270967/1000000),(39441/62500)), ((41197/125000),(780453/1000000)), ((534807/1000000),(430193/500000)), ((71/100),(1)), ((15729/125000),(485073/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(166367656501/250000000000)⟩, ⟨areaIndex (3,4,5),false,(348504897/625000000)⟩, ⟨areaIndex (2,4,9),false,(745066062601/1000000000000)⟩,
   ⟨areaIndex (2,3,8),false,(17994627243/31250000000)⟩, ⟨areaIndex (2,3,4),false,(207495181847/250000000000)⟩, ⟨areaIndex (1,4,5),false,(73299/250000)⟩,
   ⟨areaIndex (1,3,8),false,(66013654241/100000000000)⟩, ⟨areaIndex (1,3,4),false,(869337/1000000)⟩, ⟨areaIndex (0,1,4),false,(73299/250000)⟩,
   ⟨areaIndex (0,1,3),false,(19165527151/31250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(104201/250000)⟩, ⟨areaIndex (1,4,5),true,(130663/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(176701/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(61594092179/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(130663/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (166367656501/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (348504897/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (745066062601/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (17994627243/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (207495181847/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (73299/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (66013654241/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (869337/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (73299/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (19165527151/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (104201/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (130663/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (176701/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (61594092179/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (130663/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 7 0 1 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 1 2 3 4

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 1 4 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (3,4,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (2,4,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (2,8,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 9 0 2 4 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 9 1 2 4 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,4,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (3,5,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 30, 19],⟨areaIndex (1,4,7),false,(497337/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 26, 19],⟨areaIndex (2,4,8),false,(457981/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 36, 39, 38, 10],⟨areaIndex (0,2,5),true,(1682/15625)⟩⟩, .regular ⟨.polynomial 3,[42, 34, 41, 36, 12],⟨areaIndex (1,2,4),true,(126993/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 28, 36, 30, 6],⟨areaIndex (1,2,3),true,(102477/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 24, 35, 31, 12],⟨areaIndex (2,3,7),true,(107131/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 18, 34, 24, 6],⟨areaIndex (1,4,8),true,(6281/40000)⟩⟩, .regular ⟨.polynomial 7,[33, 19, 30, 25, 7],⟨areaIndex (2,4,8),true,(135977/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 20, 29, 26, 6],⟨areaIndex (3,8,9),true,(11331/100000)⟩⟩, .regular ⟨.polynomial 9,[23, 4, 31, 40, 1, 39, 15],⟨areaIndex (2,4,7),true,(133167/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 45, 44, 40, 47, 29, 18],⟨areaIndex (3,5,7),true,(159441/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 25, 42, 33, 7, 27, 15],⟨areaIndex (1,7,8),true,(10491/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(10491/100000)⟩, ⟨areaIndex (3,5,7),true,(159441/1000000)⟩, ⟨areaIndex (2,4,7),true,(133167/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(11331/100000)⟩, ⟨areaIndex (2,4,8),true,(135977/1000000)⟩, ⟨areaIndex (1,4,8),true,(6281/40000)⟩,
   ⟨areaIndex (2,3,7),true,(107131/1000000)⟩, ⟨areaIndex (1,2,3),true,(102477/1000000)⟩, ⟨areaIndex (1,2,4),true,(126993/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(1682/15625)⟩, ⟨areaIndex (2,4,8),false,(457981/1000000)⟩, ⟨areaIndex (1,4,7),false,(497337/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 23, 46, 39, 49, 25, 17],⟨areaIndex (0,7,9),true,(100443/1000000)⟩⟩, .regular ⟨.polynomial 13,[48, 0, 28],⟨areaIndex (0,3,9),true,(286443/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 7, 32],⟨areaIndex (1,3,8),false,(38707/62500)⟩⟩, .regular ⟨.polynomial 15,[9, 37, 31],⟨areaIndex (2,3,8),true,(293131/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[34, 7, 28],⟨areaIndex (3,4,9),true,(29931/100000)⟩⟩, .support 17 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [3, 26] ⟨areaIndex (1,3,9),true,(57359/500000)⟩,
   .regular ⟨.polynomial 18,[13],⟨areaIndex (1,2,5),true,(102477/1000000)⟩⟩, .regular ⟨.polynomial 19,[45],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 36, 8, 50, 52, 44, 41],⟨areaIndex (2,7,9),true,(12093/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[25, 40, 11, 15, 1, 22],⟨areaIndex (4,5,7),false,(12533/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[26, 40, 14, 6, 26],⟨areaIndex (2,4,8),false,(8877/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[27, 41, 15, 7, 47, 6],⟨areaIndex (3,8,9),true,(11613/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(11613/100000)⟩, ⟨areaIndex (2,4,8),false,(8877/20000)⟩, ⟨areaIndex (4,5,7),false,(12533/31250)⟩,
   ⟨areaIndex (2,7,9),true,(12093/100000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (1,2,5),true,(102477/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(57359/500000)⟩, ⟨areaIndex (3,4,9),true,(29931/100000)⟩, ⟨areaIndex (2,3,8),true,(293131/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(38707/62500)⟩, ⟨areaIndex (0,3,9),true,(286443/1000000)⟩, ⟨areaIndex (0,7,9),true,(100443/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[27, 40, 46, 18, 20, 55, 17],⟨areaIndex (1,4,7),true,(226223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[28, 41, 47, 19, 51, 17],⟨areaIndex (2,4,7),true,(137383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[26, 38, 2, 44, 33, 8],⟨areaIndex (1,3,8),false,(24413/40000)⟩⟩, .regular ⟨.polynomial 0,[34, 57, 2],⟨areaIndex (3,4,7),false,(275057/500000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 7, 41],⟨areaIndex (2,4,9),true,(351313/1000000)⟩⟩, .regular ⟨.polynomial 21,[51, 8, 39],⟨areaIndex (2,8,9),true,(30693/100000)⟩⟩,
   .regular ⟨.polynomial 3,[69, 61, 68, 25, 39],⟨areaIndex (1,2,4),true,(32253/250000)⟩⟩, .regular ⟨.polynomial 4,[0, 55, 63, 57, 33],⟨areaIndex (1,2,3),true,(102729/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 51, 62, 58, 39],⟨areaIndex (2,3,7),true,(26803/250000)⟩⟩, .regular ⟨.polynomial 22,[64, 47, 8, 51, 5],⟨areaIndex (1,4,8),true,(157733/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[60, 46, 5, 52, 34],⟨areaIndex (2,4,8),true,(146083/1000000)⟩⟩, .regular ⟨.polynomial 23,[54, 46, 24, 48, 13],⟨areaIndex (3,7,9),true,(101669/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(101669/1000000)⟩, ⟨areaIndex (2,4,8),true,(146083/1000000)⟩, ⟨areaIndex (1,4,8),true,(157733/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(26803/250000)⟩, ⟨areaIndex (1,2,3),true,(102729/1000000)⟩, ⟨areaIndex (1,2,4),true,(32253/250000)⟩,
   ⟨areaIndex (2,8,9),true,(30693/100000)⟩, ⟨areaIndex (2,4,9),true,(351313/1000000)⟩, ⟨areaIndex (3,4,7),false,(275057/500000)⟩,
   ⟨areaIndex (1,3,8),false,(24413/40000)⟩, ⟨areaIndex (2,4,7),true,(137383/1000000)⟩, ⟨areaIndex (1,4,7),true,(226223/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 8,[20, 48, 6, 54, 13],⟨areaIndex (3,8,9),true,(12573/100000)⟩⟩, .regular ⟨.polynomial 9,[51, 5, 59, 68, 2, 67, 10],⟨areaIndex (2,4,7),true,(72807/500000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 52, 69, 60, 7, 54, 42],⟨areaIndex (1,7,8),true,(26291/250000)⟩⟩, .regular ⟨.polynomial 24,[75, 50, 73, 18, 36, 52, 19],⟨areaIndex (0,7,9),true,(36087/250000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 51, 69, 19, 21, 53, 20],⟨areaIndex (1,7,9),true,(15249/125000)⟩⟩, .regular ⟨.polynomial 13,[76, 1, 5],⟨areaIndex (0,3,9),true,(339017/1000000)⟩⟩,
   .support 17 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [0, 51] ⟨areaIndex (1,3,9),true,(135773/1000000)⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[16, 59, 4, 73, 75, 67, 13],⟨areaIndex (2,7,9),true,(62799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[48, 63, 6, 11, 24, 45],⟨areaIndex (4,5,7),false,(401001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[48, 61, 67, 12, 14, 76, 11],⟨areaIndex (1,4,7),true,(56919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[46, 58, 9, 64, 53, 3],⟨areaIndex (1,3,8),false,(303691/500000)⟩⟩, .regular ⟨.polynomial 26,[1, 6, 60],⟨areaIndex (1,4,9),true,(110667/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(110667/250000)⟩, ⟨areaIndex (1,3,8),false,(303691/500000)⟩, ⟨areaIndex (1,4,7),true,(56919/250000)⟩,
   ⟨areaIndex (4,5,7),false,(401001/1000000)⟩, ⟨areaIndex (2,7,9),true,(62799/500000)⟩, ⟨areaIndex (1,3,9),true,(135773/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(339017/1000000)⟩, ⟨areaIndex (1,7,9),true,(15249/125000)⟩, ⟨areaIndex (0,7,9),true,(36087/250000)⟩,
   ⟨areaIndex (1,7,8),true,(26291/250000)⟩, ⟨areaIndex (2,4,7),true,(72807/500000)⟩, ⟨areaIndex (3,8,9),true,(12573/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 20,[10, 4, 61],⟨areaIndex (2,4,9),true,(91053/250000)⟩⟩, .regular ⟨.polynomial 21,[71, 5, 59],⟨areaIndex (2,8,9),true,(155799/500000)⟩⟩,
   .regular ⟨.polynomial 3,[89, 81, 88, 18, 59],⟨areaIndex (1,2,4),true,(25813/200000)⟩⟩, .regular ⟨.polynomial 4,[0, 75, 83, 77, 53],⟨areaIndex (1,2,3),true,(20547/200000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 71, 82, 78, 59],⟨areaIndex (2,3,7),true,(107213/1000000)⟩⟩, .regular ⟨.polynomial 6,[84, 65, 5, 71, 53],⟨areaIndex (1,4,8),true,(160639/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[80, 66, 5, 72, 54],⟨areaIndex (2,4,8),true,(29577/200000)⟩⟩, .regular ⟨.polynomial 23,[74, 66, 44, 68, 10],⟨areaIndex (3,7,9),true,(101683/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[70, 4, 78, 87, 1, 86, 9],⟨areaIndex (2,4,7),true,(146597/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 71, 88, 79, 6, 73, 61],⟨areaIndex (1,7,8),true,(105171/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[88, 0, 74],⟨areaIndex (1,3,8),true,(291171/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 81, 75],⟨areaIndex (2,3,8),true,(293213/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(293213/1000000)⟩, ⟨areaIndex (1,3,8),true,(291171/1000000)⟩, ⟨areaIndex (1,7,8),true,(105171/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(146597/1000000)⟩, ⟨areaIndex (3,7,9),true,(101683/1000000)⟩, ⟨areaIndex (2,4,8),true,(29577/200000)⟩,
   ⟨areaIndex (1,4,8),true,(160639/1000000)⟩, ⟨areaIndex (2,3,7),true,(107213/1000000)⟩, ⟨areaIndex (1,2,3),true,(20547/200000)⟩,
   ⟨areaIndex (1,2,4),true,(25813/200000)⟩, ⟨areaIndex (2,8,9),true,(155799/500000)⟩, ⟨areaIndex (2,4,9),true,(91053/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 28,[49, 4, 71],⟨areaIndex (3,5,9),true,(88531/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[68, 79, 7, 2, 68],⟨areaIndex (1,4,8),false,(242583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[15, 78, 4, 92, 94, 86, 12],⟨areaIndex (2,7,9),true,(12647/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[67, 81, 8, 3, 11, 70],⟨areaIndex (1,3,8),false,(605519/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 1, 77],⟨areaIndex (2,4,9),true,(366067/1000000)⟩⟩, .regular ⟨.polynomial 21,[87, 2, 75],⟨areaIndex (2,8,9),true,(31247/100000)⟩⟩,
   .regular ⟨.polynomial 3,[105, 97, 104, 14, 75],⟨areaIndex (1,2,4),true,(129067/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 91, 99, 93, 69],⟨areaIndex (1,2,3),true,(6421/62500)⟩⟩,
   .regular ⟨.polynomial 5,[0, 87, 98, 94, 75],⟨areaIndex (2,3,7),true,(53607/500000)⟩⟩, .regular ⟨.polynomial 7,[95, 81, 4, 87, 69],⟨areaIndex (2,4,8),true,(29629/200000)⟩⟩,
   .regular ⟨.polynomial 9,[84, 2, 92, 101, 0, 100, 6],⟨areaIndex (2,4,7),true,(9193/62500)⟩⟩, .regular ⟨.polynomial 15,[2, 93, 87],⟨areaIndex (2,3,8),true,(146607/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(146607/500000)⟩, ⟨areaIndex (2,4,7),true,(9193/62500)⟩, ⟨areaIndex (2,4,8),true,(29629/200000)⟩,
   ⟨areaIndex (2,3,7),true,(53607/500000)⟩, ⟨areaIndex (1,2,3),true,(6421/62500)⟩, ⟨areaIndex (1,2,4),true,(129067/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(31247/100000)⟩, ⟨areaIndex (2,4,9),true,(366067/1000000)⟩, ⟨areaIndex (1,3,8),false,(605519/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(12647/100000)⟩, ⟨areaIndex (1,4,8),false,(242583/500000)⟩, ⟨areaIndex (3,5,9),true,(88531/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 88, 14, 102, 104, 96, 6],⟨areaIndex (2,7,9),true,(126707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[77, 91, 3, 1, 5, 80],⟨areaIndex (1,3,8),false,(302623/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 1, 87],⟨areaIndex (2,4,9),true,(73359/200000)⟩⟩, .regular ⟨.polynomial 21,[97, 2, 85],⟨areaIndex (2,8,9),true,(312707/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[102, 88, 1, 94, 76],⟨areaIndex (2,4,8),true,(74123/500000)⟩⟩, .regular ⟨.polynomial 9,[91, 9, 99, 108, 0, 107, 3],⟨areaIndex (2,4,7),true,(14717/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 94, 20, 108, 110, 102, 2],⟨areaIndex (2,7,9),true,(126759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[83, 97, 2, 7, 11, 86],⟨areaIndex (1,3,8),false,(30257/50000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 1, 93],⟨areaIndex (2,4,9),true,(366929/1000000)⟩⟩, .regular ⟨.polynomial 21,[103, 2, 91],⟨areaIndex (2,8,9),true,(312759/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[108, 94, 1, 100, 82],⟨areaIndex (2,4,8),true,(29653/200000)⟩⟩, .regular ⟨.polynomial 9,[97, 15, 105, 114, 0, 113, 3],⟨areaIndex (2,4,7),true,(73599/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(73599/500000)⟩, ⟨areaIndex (2,4,8),true,(29653/200000)⟩, ⟨areaIndex (2,8,9),true,(312759/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(366929/1000000)⟩, ⟨areaIndex (1,3,8),false,(30257/50000)⟩, ⟨areaIndex (2,7,9),true,(126759/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(14717/100000)⟩, ⟨areaIndex (2,4,8),true,(74123/500000)⟩, ⟨areaIndex (2,8,9),true,(312707/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(73359/200000)⟩, ⟨areaIndex (1,3,8),false,(302623/500000)⟩, ⟨areaIndex (2,7,9),true,(126707/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 100, 26, 114, 116, 108, 2],⟨areaIndex (2,7,9),true,(126773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[89, 103, 2, 13, 17, 92],⟨areaIndex (1,3,8),false,(1891/3125)⟩⟩,
   .regular ⟨.polynomial 20,[2, 1, 99],⟨areaIndex (2,4,9),true,(366971/1000000)⟩⟩, .regular ⟨.polynomial 21,[109, 2, 97],⟨areaIndex (2,8,9),true,(312773/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[114, 100, 1, 106, 88],⟨areaIndex (2,4,8),true,(148271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 105, 31, 119, 121, 113, 1],⟨areaIndex (2,7,9),true,(15847/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[94, 108, 1, 18, 22, 97],⟨areaIndex (1,3,8),false,(302557/500000)⟩⟩, .regular ⟨.polynomial 21,[113, 1, 101],⟨areaIndex (2,8,9),true,(39097/125000)⟩⟩,
   .regular ⟨.polynomial 24,[128, 103, 126, 2, 89, 105, 72],⟨areaIndex (0,7,9),true,(1169/8000)⟩⟩, .regular ⟨.polynomial 13,[128, 0, 37],⟨areaIndex (0,3,9),true,(42601/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 110, 36, 124, 126, 118, 2],⟨areaIndex (2,7,9),true,(126777/1000000)⟩⟩, .regular ⟨.polynomial 21,[117, 0, 105],⟨areaIndex (2,8,9),true,(312777/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(312777/1000000)⟩, ⟨areaIndex (2,7,9),true,(126777/1000000)⟩, ⟨areaIndex (0,3,9),true,(42601/125000)⟩,
   ⟨areaIndex (0,7,9),true,(1169/8000)⟩, ⟨areaIndex (2,8,9),true,(39097/125000)⟩, ⟨areaIndex (1,3,8),false,(302557/500000)⟩,
   ⟨areaIndex (2,7,9),true,(15847/125000)⟩, ⟨areaIndex (2,4,8),true,(148271/1000000)⟩, ⟨areaIndex (2,8,9),true,(312773/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(366971/1000000)⟩, ⟨areaIndex (1,3,8),false,(1891/3125)⟩, ⟨areaIndex (2,7,9),true,(126773/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(42601/125000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(1169/8000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),false,(497337/1000000)⟩, ⟨areaIndex (1,4,8),false,(242583/500000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(312777/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(88531/250000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state7.contains) = true := by decide +kernel
  intro e he
  exact hb8 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmpmmStage1
