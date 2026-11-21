module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmmpmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((96917/250000),(168467/200000)), ((75939/500000),(589857/1000000)), ((93/250),(440339/500000)), ((449719/1000000),(907/1000)), ((75939/500000),(440339/500000)), ((545333/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((160087/1000000),(47847/62500)), ((127601/1000000),(14923/25000)), ((308071/1000000),(907/1000)), ((66717/500000),(807987/1000000)), ((112577/200000),(1)), ((127601/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(440339/500000)⟩, ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩, ⟨areaIndex (0,1,4),false,(166965141407/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(10071595713/100000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (492937673/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440339/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (89928404287/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (166965141407/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (10071595713/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,3,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 2 1 3 4 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 0 5 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 5 0 1 3 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 5 0 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 5 0 1 3 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 7 0 1 2 3

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 0 1 2 3

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (2,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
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

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (1,3,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,4,9) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,4,5) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,9) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,5,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 7 2 3 4 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 3 0 5 7 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 4 0 3 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 4 3 5 7 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 1 3 4 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 5 1 4 7 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 7 0 1 3 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 4 8 1 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,1,3,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,1,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,1,7,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,2,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,3,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (3,5,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,2,4) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 7 9 0 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,1,3,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,2,4,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,4,8,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (3,5,7) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 0 3 1 2 5 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 4 3 7 8 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,4,5,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (4,7,8,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def terms59 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation60 : Relation := .plucker ⟨1,2,3,4,7⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 0 3 1 2 4 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 3 1 2 4 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,1,4,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 51, 30],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[55, 45, 54, 49, 5],⟨areaIndex (0,1,7),true,(100623/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 30, 0, 34, 7],⟨areaIndex (1,3,7),true,(5547/50000)⟩⟩, .regular ⟨.polynomial 3,[57, 25, 53, 36, 5],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 1, 48, 0, 10],⟨areaIndex (2,3,7),true,(120861/1000000)⟩⟩, .regular ⟨.polynomial 5,[58, 27, 47, 1, 9],⟨areaIndex (1,3,9),true,(104489/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 18, 49, 1, 5],⟨areaIndex (2,3,8),true,(341/3125)⟩⟩, .regular ⟨.polynomial 7,[39, 55, 23, 61, 35, 57, 10],⟨areaIndex (1,3,7),true,(132211/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 2, 45, 39, 47, 0, 14],⟨areaIndex (5,7,9),true,(1536/15625)⟩⟩, .regular ⟨.polynomial 9,[62, 27, 1, 58, 53, 45, 9],⟨areaIndex (0,1,7),true,(106467/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[56, 28, 26, 59, 54, 31, 10],⟨areaIndex (0,4,7),true,(117209/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 52, 55, 40, 1, 28, 17],⟨areaIndex (4,5,7),true,(113617/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(113617/1000000)⟩, ⟨areaIndex (0,4,7),true,(117209/1000000)⟩, ⟨areaIndex (0,1,7),true,(106467/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(1536/15625)⟩, ⟨areaIndex (1,3,7),true,(132211/1000000)⟩, ⟨areaIndex (2,3,8),true,(341/3125)⟩,
   ⟨areaIndex (1,3,9),true,(104489/1000000)⟩, ⟨areaIndex (2,3,7),true,(120861/1000000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩,
   ⟨areaIndex (1,3,7),true,(5547/50000)⟩, ⟨areaIndex (0,1,7),true,(100623/1000000)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[66, 28, 8, 1, 62, 40, 18],⟨areaIndex (2,4,7),true,(116811/1000000)⟩⟩, .regular ⟨.polynomial 13,[67, 25, 9, 51, 63, 38, 19],⟨areaIndex (2,7,8),true,(18853/200000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 52, 0],⟨areaIndex (0,2,8),true,(56053/200000)⟩⟩, .regular ⟨.polynomial 15,[8, 35, 30],⟨areaIndex (2,3,4),true,(3689/12500)⟩⟩,
   .regular ⟨.polynomial 16,[3, 34, 4],⟨areaIndex (2,4,5),true,(80857/250000)⟩⟩, .regular ⟨.polynomial 17,[13],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 18,[35],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 18,[42],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (2,4,5),false,(8811/12500)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(169143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[27, 50, 11, 12, 72, 18, 6],⟨areaIndex (2,3,7),true,(48803/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[28, 51, 12, 13, 8, 57, 43],⟨areaIndex (2,7,8),true,(113861/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(113861/1000000)⟩, ⟨areaIndex (2,3,7),true,(48803/250000)⟩, ⟨areaIndex (2,3,4),false,(169143/250000)⟩,
   ⟨areaIndex (2,4,5),false,(8811/12500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (2,4,5),true,(80857/250000)⟩, ⟨areaIndex (2,3,4),true,(3689/12500)⟩,
   ⟨areaIndex (0,2,8),true,(56053/200000)⟩, ⟨areaIndex (2,7,8),true,(18853/200000)⟩, ⟨areaIndex (2,4,7),true,(116811/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[29, 52, 13, 14, 71, 57, 43],⟨areaIndex (2,7,9),true,(137441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,3, false⟩,[29, 2, 69, 73, 29],⟨areaIndex (0,3,7),false,(611073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[30, 3, 70, 74, 67, 9, 43],⟨areaIndex (4,5,7),true,(164489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[31, 20, 70, 12, 68, 10, 44],⟨areaIndex (4,5,8),true,(116829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[2, 40, 66, 71, 81, 20],⟨areaIndex (1,3,8),true,(62871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[3, 41, 67, 72, 79, 6],⟨areaIndex (2,3,8),true,(13533/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 45, 50, 0, 65, 22, 58],⟨areaIndex (1,7,8),true,(98389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 45, 49, 8, 85, 84, 83],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[13, 46, 50, 9, 36, 77],⟨areaIndex (0,3,7),false,(148377/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[14, 47, 51, 10, 14],⟨areaIndex (3,5,7),false,(154697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 7, 52, 21, 12, 14],⟨areaIndex (3,4,7),false,(525897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[0, 45, 47, 50, 29, 61, 59],⟨areaIndex (1,8,9),true,(31981/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(31981/250000)⟩, ⟨areaIndex (3,4,7),false,(525897/1000000)⟩, ⟨areaIndex (3,5,7),false,(154697/250000)⟩,
   ⟨areaIndex (0,3,7),false,(148377/250000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (1,7,8),true,(98389/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(13533/100000)⟩, ⟨areaIndex (1,3,8),true,(62871/500000)⟩, ⟨areaIndex (4,5,8),true,(116829/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(164489/1000000)⟩, ⟨areaIndex (0,3,7),false,(611073/1000000)⟩, ⟨areaIndex (2,7,9),true,(137441/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 46, 48, 51, 58, 55, 11],⟨areaIndex (2,8,9),true,(133751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 44, 49, 50, 33, 19, 72],⟨areaIndex (1,2,8),true,(19349/200000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 50],⟨areaIndex (0,1,3),true,(698239/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 51],⟨areaIndex (0,2,3),true,(713711/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 52],⟨areaIndex (1,3,5),true,(698239/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 53],⟨areaIndex (2,3,5),true,(713711/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 69, 57],⟨areaIndex (1,3,4),true,(155871/500000)⟩⟩, .regular ⟨.polynomial 25,[70, 7, 51],⟨areaIndex (1,4,9),true,(78481/250000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 64, 59],⟨areaIndex (2,3,4),true,(32133/100000)⟩⟩, .regular ⟨.polynomial 27,[32, 63, 18],⟨areaIndex (2,4,5),true,(3743/10000)⟩⟩,
   .regular ⟨.polynomial 28,[66, 9, 54],⟨areaIndex (2,4,9),true,(319751/1000000)⟩⟩, .regular ⟨.polynomial 29,[65, 22, 38],⟨areaIndex (2,5,9),true,(65749/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(65749/200000)⟩, ⟨areaIndex (2,4,9),true,(319751/1000000)⟩, ⟨areaIndex (2,4,5),true,(3743/10000)⟩,
   ⟨areaIndex (2,3,4),true,(32133/100000)⟩, ⟨areaIndex (1,4,9),true,(78481/250000)⟩, ⟨areaIndex (1,3,4),true,(155871/500000)⟩,
   ⟨areaIndex (2,3,5),true,(713711/1000000)⟩, ⟨areaIndex (1,3,5),true,(698239/1000000)⟩, ⟨areaIndex (0,2,3),true,(713711/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(698239/1000000)⟩, ⟨areaIndex (1,2,8),true,(19349/200000)⟩, ⟨areaIndex (2,8,9),true,(133751/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 2,[9, 76, 16, 5, 53],⟨areaIndex (1,3,7),true,(33881/250000)⟩⟩, .regular ⟨.polynomial 3,[103, 71, 9, 82, 51],⟨areaIndex (1,2,3),true,(108103/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 4, 99, 5, 31],⟨areaIndex (0,2,4),true,(327481/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 69, 100, 28, 32],⟨areaIndex (0,2,7),true,(93197/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 74, 94, 2, 56],⟨areaIndex (1,3,9),true,(105747/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 65, 96, 4, 20],⟨areaIndex (1,3,8),true,(65323/500000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 66, 97, 31, 21],⟨areaIndex (2,3,8),true,(17803/125000)⟩⟩, .regular ⟨.polynomial 33,[104, 72, 96, 13, 34],⟨areaIndex (0,3,5),true,(21287/200000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 96, 73, 4, 10, 100, 37],⟨areaIndex (0,4,7),true,(157641/1000000)⟩⟩, .regular ⟨.polynomial 35,[97, 79, 94, 15, 96, 34, 61],⟨areaIndex (5,7,9),true,(51807/500000)⟩⟩,
   .regular ⟨.polynomial 36,[102, 78, 70, 7, 101, 45, 36],⟨areaIndex (0,7,8),true,(49711/500000)⟩⟩, .regular ⟨.polynomial 37,[73, 79, 71, 13, 72, 46, 37],⟨areaIndex (5,7,8),true,(105857/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(105857/1000000)⟩, ⟨areaIndex (0,7,8),true,(49711/500000)⟩, ⟨areaIndex (5,7,9),true,(51807/500000)⟩,
   ⟨areaIndex (0,4,7),true,(157641/1000000)⟩, ⟨areaIndex (0,3,5),true,(21287/200000)⟩, ⟨areaIndex (2,3,8),true,(17803/125000)⟩,
   ⟨areaIndex (1,3,8),true,(65323/500000)⟩, ⟨areaIndex (1,3,9),true,(105747/1000000)⟩, ⟨areaIndex (0,2,7),true,(93197/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(327481/1000000)⟩, ⟨areaIndex (1,2,3),true,(108103/1000000)⟩, ⟨areaIndex (1,3,7),true,(33881/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[17, 78, 76, 42, 88, 18, 39],⟨areaIndex (1,3,7),true,(88519/500000)⟩⟩, .regular ⟨.polynomial 39,[89, 13, 70, 43, 17, 79, 40],⟨areaIndex (1,7,9),true,(25307/200000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 80, 6, 97, 114, 39, 63],⟨areaIndex (0,2,7),true,(94321/1000000)⟩⟩, .regular ⟨.polynomial 12,[117, 79, 13, 6, 23, 91, 69],⟨areaIndex (2,4,7),true,(124209/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 36, 23, 84, 46, 79, 45],⟨areaIndex (1,4,8),true,(24083/250000)⟩⟩, .regular ⟨.polynomial 42,[71, 33, 4],⟨areaIndex (0,3,7),false,(548817/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 7, 35],⟨areaIndex (0,1,8),true,(70487/200000)⟩⟩, .regular ⟨.polynomial 44,[35, 104, 5],⟨areaIndex (0,1,9),true,(374159/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 9, 44],⟨areaIndex (0,2,8),true,(76901/250000)⟩⟩, .regular ⟨.polynomial 45,[6, 106, 44],⟨areaIndex (0,2,9),true,(162381/500000)⟩⟩,
   .regular ⟨.polynomial 46,[113, 11, 82],⟨areaIndex (0,3,7),true,(142711/500000)⟩⟩, .regular ⟨.polynomial 15,[16, 91, 86],⟨areaIndex (2,3,4),true,(41053/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(41053/125000)⟩, ⟨areaIndex (0,3,7),true,(142711/500000)⟩, ⟨areaIndex (0,2,9),true,(162381/500000)⟩,
   ⟨areaIndex (0,2,8),true,(76901/250000)⟩, ⟨areaIndex (0,1,9),true,(374159/1000000)⟩, ⟨areaIndex (0,1,8),true,(70487/200000)⟩,
   ⟨areaIndex (0,3,7),false,(548817/1000000)⟩, ⟨areaIndex (1,4,8),true,(24083/250000)⟩, ⟨areaIndex (2,4,7),true,(124209/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(94321/1000000)⟩, ⟨areaIndex (1,7,9),true,(25307/200000)⟩, ⟨areaIndex (1,3,7),true,(88519/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[8, 90, 45],⟨areaIndex (2,4,5),true,(190849/500000)⟩⟩, .regular ⟨.polynomial 47,[86, 85, 13],⟨areaIndex (3,5,7),true,(291857/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[24],⟨areaIndex (1,2,5),true,(108103/1000000)⟩⟩, .regular ⟨.polynomial 18,[33],⟨areaIndex (3,4,5),false,(286289/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (2,4,5),false,(83947/125000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(309151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[84, 24, 121, 11, 132, 82],⟨areaIndex (0,2,8),false,(661039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[84, 107, 22, 47, 39, 29, 7],⟨areaIndex (2,3,7),true,(1731/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[85, 108, 23, 48, 11, 42, 100],⟨areaIndex (2,7,8),true,(58807/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[86, 109, 24, 49, 11, 114, 34],⟨areaIndex (2,7,9),true,(10051/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[86, 2, 11, 19, 123, 9, 99],⟨areaIndex (4,5,7),true,(184629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[87, 28, 126, 14, 124, 10, 100],⟨areaIndex (4,5,8),true,(24571/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(24571/200000)⟩, ⟨areaIndex (4,5,7),true,(184629/1000000)⟩, ⟨areaIndex (2,7,9),true,(10051/62500)⟩,
   ⟨areaIndex (2,7,8),true,(58807/500000)⟩, ⟨areaIndex (2,3,7),true,(1731/8000)⟩, ⟨areaIndex (0,2,8),false,(661039/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(309151/500000)⟩, ⟨areaIndex (2,4,5),false,(83947/125000)⟩, ⟨areaIndex (3,4,5),false,(286289/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(108103/1000000)⟩, ⟨areaIndex (3,5,7),true,(291857/1000000)⟩, ⟨areaIndex (2,4,5),true,(190849/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 3, 25, 21, 126, 106, 95],⟨areaIndex (3,7,9),true,(126093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[19, 97, 26, 128, 46, 24],⟨areaIndex (1,3,8),true,(927/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,9, false⟩,[20, 98, 27, 129, 18, 33, 24],⟨areaIndex (1,8,9),true,(154753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[21, 99, 28, 130, 47, 7],⟨areaIndex (2,3,8),true,(19701/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 103, 108, 0, 123, 27, 116],⟨areaIndex (1,7,8),true,(2641/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[70, 15, 107, 9, 143, 50, 141],⟨areaIndex (0,1,7),true,(77529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[71, 16, 108, 10, 50, 139],⟨areaIndex (0,2,7),true,(95367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[72, 17, 109, 11, 72],⟨areaIndex (3,5,7),false,(4781/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 9, 110, 28, 14, 16],⟨areaIndex (3,4,7),false,(235637/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 103, 105, 108, 115, 46, 11],⟨areaIndex (2,8,9),true,(151129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 34, 106, 107, 44, 19, 129],⟨areaIndex (1,2,8),true,(3921/40000)⟩⟩, .regular ⟨.polynomial 20,[6, 107],⟨areaIndex (0,1,3),true,(70549/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(70549/100000)⟩, ⟨areaIndex (1,2,8),true,(3921/40000)⟩, ⟨areaIndex (2,8,9),true,(151129/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(235637/500000)⟩, ⟨areaIndex (3,5,7),false,(4781/8000)⟩, ⟨areaIndex (0,2,7),true,(95367/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(77529/500000)⟩, ⟨areaIndex (1,7,8),true,(2641/25000)⟩, ⟨areaIndex (2,3,8),true,(19701/125000)⟩,
   ⟨areaIndex (1,8,9),true,(154753/1000000)⟩, ⟨areaIndex (1,3,8),true,(927/6250)⟩, ⟨areaIndex (3,7,9),true,(126093/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[15, 108],⟨areaIndex (0,2,3),true,(89683/125000)⟩⟩, .regular ⟨.polynomial 22,[8, 109],⟨areaIndex (1,3,5),true,(70549/100000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 110],⟨areaIndex (2,3,5),true,(89683/125000)⟩⟩, .regular ⟨.polynomial 0,[105, 9, 38],⟨areaIndex (0,3,7),false,(548383/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 43, 36],⟨areaIndex (0,2,4),true,(377217/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 36, 116],⟨areaIndex (1,3,4),true,(84413/250000)⟩⟩,
   .regular ⟨.polynomial 25,[37, 15, 110],⟨areaIndex (1,4,9),true,(68817/200000)⟩⟩, .regular ⟨.polynomial 26,[15, 123, 118],⟨areaIndex (2,3,4),true,(42951/125000)⟩⟩,
   .regular ⟨.polynomial 27,[40, 122, 21],⟨areaIndex (2,4,5),true,(200919/500000)⟩⟩, .regular ⟨.polynomial 28,[125, 11, 113],⟨areaIndex (2,4,9),true,(337129/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[124, 24, 48],⟨areaIndex (2,5,9),true,(35743/100000)⟩⟩, .regular ⟨.polynomial 3,[161, 129, 10, 140, 109],⟨areaIndex (1,2,3),true,(54303/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(54303/500000)⟩, ⟨areaIndex (2,5,9),true,(35743/100000)⟩, ⟨areaIndex (2,4,9),true,(337129/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(200919/500000)⟩, ⟨areaIndex (2,3,4),true,(42951/125000)⟩, ⟨areaIndex (1,4,9),true,(68817/200000)⟩,
   ⟨areaIndex (1,3,4),true,(84413/250000)⟩, ⟨areaIndex (0,2,4),true,(377217/1000000)⟩, ⟨areaIndex (0,3,7),false,(548383/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(89683/125000)⟩, ⟨areaIndex (1,3,5),true,(70549/100000)⟩, ⟨areaIndex (0,2,3),true,(89683/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[11, 126, 157, 28, 89],⟨areaIndex (0,2,7),true,(95751/1000000)⟩⟩, .regular ⟨.polynomial 5,[13, 131, 151, 1, 113],⟨areaIndex (1,3,9),true,(106653/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 122, 153, 49, 10],⟨areaIndex (1,3,8),true,(149667/1000000)⟩⟩, .regular ⟨.polynomial 6,[14, 123, 154, 31, 11],⟨areaIndex (2,3,8),true,(158369/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[161, 129, 153, 13, 35],⟨areaIndex (0,3,5),true,(112233/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 153, 130, 4, 8, 42, 94],⟨areaIndex (0,4,7),true,(171503/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[43, 134, 126, 13, 157, 50, 36],⟨areaIndex (0,7,8),true,(118351/1000000)⟩⟩, .regular ⟨.polynomial 37,[41, 135, 127, 10, 128, 51, 37],⟨areaIndex (5,7,8),true,(61511/500000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 134, 132, 41, 144, 17, 39],⟨areaIndex (1,3,7),true,(191023/1000000)⟩⟩, .regular ⟨.polynomial 39,[145, 10, 126, 42, 14, 135, 40],⟨areaIndex (1,7,9),true,(17757/125000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 136, 5, 153, 170, 38, 119],⟨areaIndex (0,2,7),true,(24387/250000)⟩⟩, .regular ⟨.polynomial 12,[173, 135, 11, 5, 22, 147, 125],⟨areaIndex (2,4,7),true,(25281/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(25281/200000)⟩, ⟨areaIndex (0,2,7),true,(24387/250000)⟩, ⟨areaIndex (1,7,9),true,(17757/125000)⟩,
   ⟨areaIndex (1,3,7),true,(191023/1000000)⟩, ⟨areaIndex (5,7,8),true,(61511/500000)⟩, ⟨areaIndex (0,7,8),true,(118351/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(171503/1000000)⟩, ⟨areaIndex (0,3,5),true,(112233/1000000)⟩, ⟨areaIndex (2,3,8),true,(158369/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(149667/1000000)⟩, ⟨areaIndex (1,3,9),true,(106653/1000000)⟩, ⟨areaIndex (0,2,7),true,(95751/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[12, 36, 22, 140, 45, 135, 101],⟨areaIndex (1,4,8),true,(98133/1000000)⟩⟩, .regular ⟨.polynomial 49,[22, 158, 8, 39, 170, 36, 125],⟨areaIndex (5,7,9),true,(107307/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[128, 32, 5],⟨areaIndex (0,3,7),false,(267199/500000)⟩⟩, .regular ⟨.polynomial 50,[129, 166, 12],⟨areaIndex (0,1,8),false,(159453/250000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 9, 35],⟨areaIndex (0,1,8),true,(379049/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 11, 5],⟨areaIndex (0,2,4),true,(6179/15625)⟩⟩,
   .regular ⟨.polynomial 14,[7, 11, 45],⟨areaIndex (0,2,8),true,(333513/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 164, 45],⟨areaIndex (0,2,9),true,(87841/250000)⟩⟩,
   .regular ⟨.polynomial 46,[171, 13, 140],⟨areaIndex (0,3,7),true,(304351/1000000)⟩⟩, .regular ⟨.polynomial 52,[8, 42, 137],⟨areaIndex (1,4,9),true,(172943/500000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 150, 145],⟨areaIndex (2,3,4),true,(344369/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 149, 48],⟨areaIndex (2,4,5),true,(202017/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(202017/500000)⟩, ⟨areaIndex (2,3,4),true,(344369/1000000)⟩, ⟨areaIndex (1,4,9),true,(172943/500000)⟩,
   ⟨areaIndex (0,3,7),true,(304351/1000000)⟩, ⟨areaIndex (0,2,9),true,(87841/250000)⟩, ⟨areaIndex (0,2,8),true,(333513/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(6179/15625)⟩, ⟨areaIndex (0,1,8),true,(379049/1000000)⟩, ⟨areaIndex (0,1,8),false,(159453/250000)⟩,
   ⟨areaIndex (0,3,7),false,(267199/500000)⟩, ⟨areaIndex (5,7,9),true,(107307/1000000)⟩, ⟨areaIndex (1,4,8),true,(98133/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[145, 144, 16],⟨areaIndex (3,5,7),true,(154511/500000)⟩⟩, .regular ⟨.polynomial 17,[25],⟨areaIndex (1,2,5),true,(54303/500000)⟩⟩,
   .regular ⟨.polynomial 18,[35],⟨areaIndex (3,4,5),false,(35317/125000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,4,5),false,(655631/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(297983/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[143, 26, 180, 12, 191, 141],⟨areaIndex (0,2,8),false,(641611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[143, 166, 24, 48, 11, 43, 158],⟨areaIndex (2,7,8),true,(4833/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[144, 167, 25, 49, 11, 172, 33],⟨areaIndex (2,7,9),true,(1337/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[16, 51, 25, 50, 43, 32, 28],⟨areaIndex (2,3,7),true,(55387/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[145, 0, 12, 22, 182, 9, 158],⟨areaIndex (4,5,7),true,(39653/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[146, 30, 185, 15, 29, 43],⟨areaIndex (3,5,8),true,(93961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[147, 31, 186, 16, 184, 11, 160],⟨areaIndex (4,5,8),true,(25033/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(25033/200000)⟩, ⟨areaIndex (3,5,8),true,(93961/1000000)⟩, ⟨areaIndex (4,5,7),true,(39653/200000)⟩,
   ⟨areaIndex (2,3,7),true,(55387/250000)⟩, ⟨areaIndex (2,7,9),true,(1337/8000)⟩, ⟨areaIndex (2,7,8),true,(4833/40000)⟩,
   ⟨areaIndex (0,2,8),false,(641611/1000000)⟩, ⟨areaIndex (2,3,4),false,(297983/500000)⟩, ⟨areaIndex (2,4,5),false,(655631/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(35317/125000)⟩, ⟨areaIndex (1,2,5),true,(54303/500000)⟩, ⟨areaIndex (3,5,7),true,(154511/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 5, 29, 25, 186, 166, 155],⟨areaIndex (3,7,9),true,(64013/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[22, 157, 30, 188, 49, 28],⟨areaIndex (1,3,8),true,(78009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[23, 158, 31, 189, 49, 5],⟨areaIndex (2,3,8),true,(81707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 162, 167, 0, 182, 30, 175],⟨areaIndex (1,7,8),true,(13537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[129, 15, 166, 7, 202, 52, 200],⟨areaIndex (0,1,7),true,(77901/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 7, 167, 29, 12, 14],⟨areaIndex (3,4,7),false,(451001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 8, 168, 30, 131, 167],⟨areaIndex (3,5,7),false,(147571/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 161, 163, 166, 41, 21, 33],⟨areaIndex (1,8,9),true,(32657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 162, 164, 167, 174, 46, 12],⟨areaIndex (2,8,9),true,(79313/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 37, 165, 10, 45, 19, 188],⟨areaIndex (1,2,8),true,(98711/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 166],⟨areaIndex (0,1,3),true,(354073/500000)⟩⟩, .regular ⟨.polynomial 21,[16, 167],⟨areaIndex (0,2,3),true,(28827/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(28827/40000)⟩, ⟨areaIndex (0,1,3),true,(354073/500000)⟩, ⟨areaIndex (1,2,8),true,(98711/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(79313/500000)⟩, ⟨areaIndex (1,8,9),true,(32657/200000)⟩, ⟨areaIndex (3,5,7),false,(147571/250000)⟩,
   ⟨areaIndex (3,4,7),false,(451001/1000000)⟩, ⟨areaIndex (0,1,7),true,(77901/500000)⟩, ⟨areaIndex (1,7,8),true,(13537/125000)⟩,
   ⟨areaIndex (2,3,8),true,(81707/500000)⟩, ⟨areaIndex (1,3,8),true,(78009/500000)⟩, ⟨areaIndex (3,7,9),true,(64013/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[8, 168],⟨areaIndex (1,3,5),true,(354073/500000)⟩⟩, .regular ⟨.polynomial 23,[18, 169],⟨areaIndex (2,3,5),true,(28827/40000)⟩⟩,
   .regular ⟨.polynomial 0,[164, 9, 41],⟨areaIndex (0,3,7),false,(266827/500000)⟩⟩, .regular ⟨.polynomial 24,[13, 38, 174],⟨areaIndex (1,3,4),true,(347151/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[39, 8, 168],⟨areaIndex (1,4,9),true,(177209/500000)⟩⟩, .regular ⟨.polynomial 26,[14, 181, 176],⟨areaIndex (2,3,4),true,(174707/500000)⟩⟩,
   .regular ⟨.polynomial 27,[42, 180, 20],⟨areaIndex (2,4,5),true,(41767/100000)⟩⟩, .regular ⟨.polynomial 28,[183, 10, 171],⟨areaIndex (2,4,9),true,(172313/500000)⟩⟩,
   .regular ⟨.polynomial 29,[182, 24, 42],⟨areaIndex (2,5,9),true,(45929/125000)⟩⟩, .regular ⟨.polynomial 53,[22, 177, 49],⟨areaIndex (3,5,7),true,(309983/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[220, 188, 10, 199, 168],⟨areaIndex (1,2,3),true,(109037/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 189, 209, 0, 171],⟨areaIndex (1,3,9),true,(107061/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(107061/1000000)⟩, ⟨areaIndex (1,2,3),true,(109037/1000000)⟩, ⟨areaIndex (3,5,7),true,(309983/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(45929/125000)⟩, ⟨areaIndex (2,4,9),true,(172313/500000)⟩, ⟨areaIndex (2,4,5),true,(41767/100000)⟩,
   ⟨areaIndex (2,3,4),true,(174707/500000)⟩, ⟨areaIndex (1,4,9),true,(177209/500000)⟩, ⟨areaIndex (1,3,4),true,(347151/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(266827/500000)⟩, ⟨areaIndex (2,3,5),true,(28827/40000)⟩, ⟨areaIndex (1,3,5),true,(354073/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 32,[13, 180, 211, 51, 9],⟨areaIndex (1,3,8),true,(78349/500000)⟩⟩, .regular ⟨.polynomial 54,[56, 22, 212, 11, 173],⟨areaIndex (3,5,8),true,(94923/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 182, 213, 29, 11],⟨areaIndex (2,3,8),true,(164201/1000000)⟩⟩, .regular ⟨.polynomial 33,[220, 188, 212, 13, 35],⟨areaIndex (0,3,5),true,(57709/500000)⟩⟩,
   .regular ⟨.polynomial 55,[38, 43, 190, 17, 207, 0, 176],⟨areaIndex (1,5,7),true,(4877/40000)⟩⟩, .regular ⟨.polynomial 34,[11, 213, 190, 54, 10, 44, 154],⟨areaIndex (0,4,7),true,(92991/500000)⟩⟩,
   .regular ⟨.polynomial 36,[45, 194, 186, 48, 217, 54, 37],⟨areaIndex (0,7,8),true,(128929/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 195, 187, 12, 5, 55, 38],⟨areaIndex (5,7,8),true,(66841/500000)⟩⟩,
   .regular ⟨.polynomial 56,[188, 12, 187, 56, 31, 196, 39],⟨areaIndex (7,8,9),true,(46741/500000)⟩⟩, .regular ⟨.polynomial 38,[17, 195, 193, 43, 205, 19, 41],⟨areaIndex (1,3,7),true,(39537/200000)⟩⟩,
   .regular ⟨.polynomial 39,[206, 13, 187, 44, 17, 196, 42],⟨areaIndex (1,7,9),true,(148609/1000000)⟩⟩, .regular ⟨.polynomial 40,[24, 197, 7, 214, 231, 38, 180],⟨areaIndex (0,2,7),true,(98587/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(98587/1000000)⟩, ⟨areaIndex (1,7,9),true,(148609/1000000)⟩, ⟨areaIndex (1,3,7),true,(39537/200000)⟩,
   ⟨areaIndex (7,8,9),true,(46741/500000)⟩, ⟨areaIndex (5,7,8),true,(66841/500000)⟩, ⟨areaIndex (0,7,8),true,(128929/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(92991/500000)⟩, ⟨areaIndex (1,5,7),true,(4877/40000)⟩, ⟨areaIndex (0,3,5),true,(57709/500000)⟩,
   ⟨areaIndex (2,3,8),true,(164201/1000000)⟩, ⟨areaIndex (3,5,8),true,(94923/1000000)⟩, ⟨areaIndex (1,3,8),true,(78349/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 12,[234, 196, 13, 6, 24, 208, 186],⟨areaIndex (2,4,7),true,(128621/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 37, 24, 201, 47, 196, 162],⟨areaIndex (1,4,8),true,(98793/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[24, 219, 10, 42, 231, 37, 186],⟨areaIndex (5,7,9),true,(54609/500000)⟩⟩, .regular ⟨.polynomial 42,[189, 34, 5],⟨areaIndex (0,3,7),false,(32937/62500)⟩⟩,
   .regular ⟨.polynomial 50,[190, 227, 15],⟨areaIndex (0,1,8),false,(630781/1000000)⟩⟩, .regular ⟨.polynomial 43,[36, 10, 37],⟨areaIndex (0,1,8),true,(393027/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 12, 5],⟨areaIndex (0,2,4),true,(41319/100000)⟩⟩, .regular ⟨.polynomial 14,[7, 12, 48],⟨areaIndex (0,2,8),true,(348341/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 225, 48],⟨areaIndex (0,2,9),true,(44839/125000)⟩⟩, .regular ⟨.polynomial 46,[232, 14, 201],⟨areaIndex (0,3,7),true,(314929/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[218, 17, 48],⟨areaIndex (1,4,5),true,(41319/100000)⟩⟩, .regular ⟨.polynomial 52,[9, 39, 199],⟨areaIndex (1,4,9),true,(177539/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(177539/500000)⟩, ⟨areaIndex (1,4,5),true,(41319/100000)⟩, ⟨areaIndex (0,3,7),true,(314929/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(44839/125000)⟩, ⟨areaIndex (0,2,8),true,(348341/1000000)⟩, ⟨areaIndex (0,2,4),true,(41319/100000)⟩,
   ⟨areaIndex (0,1,8),true,(393027/1000000)⟩, ⟨areaIndex (0,1,8),false,(630781/1000000)⟩, ⟨areaIndex (0,3,7),false,(32937/62500)⟩,
   ⟨areaIndex (5,7,9),true,(54609/500000)⟩, ⟨areaIndex (1,4,8),true,(98793/1000000)⟩, ⟨areaIndex (2,4,7),true,(128621/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[21, 212, 207],⟨areaIndex (2,3,4),true,(350201/1000000)⟩⟩, .regular ⟨.polynomial 16,[12, 211, 51],⟨areaIndex (2,4,5),true,(209943/500000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 206, 18],⟨areaIndex (3,5,7),true,(64321/200000)⟩⟩, .regular ⟨.polynomial 58,[205, 203, 18],⟨areaIndex (4,7,9),true,(139741/500000)⟩⟩,
   .regular ⟨.polynomial 17,[29],⟨areaIndex (1,2,5),true,(109037/1000000)⟩⟩, .regular ⟨.polynomial 18,[39],⟨areaIndex (3,4,5),false,(11173/40000)⟩⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (2,4,5),false,(649799/1000000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (2,3,4),false,(290057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[206, 22, 10, 51, 241, 9, 217],⟨areaIndex (4,5,7),true,(8301/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[207, 32, 244, 15, 255, 205],⟨areaIndex (0,2,8),false,(63443/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[208, 33, 245, 16, 243, 11, 219],⟨areaIndex (4,5,8),true,(126819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[208, 231, 29, 54, 15, 49, 223],⟨areaIndex (2,7,8),true,(122717/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(122717/1000000)⟩, ⟨areaIndex (4,5,8),true,(126819/1000000)⟩, ⟨areaIndex (0,2,8),false,(63443/100000)⟩,
   ⟨areaIndex (4,5,7),true,(8301/40000)⟩, ⟨areaIndex (2,3,4),false,(290057/500000)⟩, ⟨areaIndex (2,4,5),false,(649799/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(11173/40000)⟩, ⟨areaIndex (1,2,5),true,(109037/1000000)⟩, ⟨areaIndex (4,7,9),true,(139741/500000)⟩,
   ⟨areaIndex (3,5,7),true,(64321/200000)⟩, ⟨areaIndex (2,4,5),true,(209943/500000)⟩, ⟨areaIndex (2,3,4),true,(350201/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[209, 232, 30, 55, 15, 237, 40],⟨areaIndex (2,7,9),true,(4239/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[20, 57, 30, 56, 49, 38, 34],⟨areaIndex (2,3,7),true,(227671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[210, 35, 249, 18, 34, 48],⟨areaIndex (3,5,8),true,(95603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 3, 32, 27, 249, 229, 218],⟨areaIndex (3,7,9),true,(128977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[24, 220, 33, 251, 53, 30],⟨areaIndex (1,3,8),true,(79927/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[25, 221, 34, 252, 53, 3],⟨areaIndex (2,3,8),true,(167357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 225, 230, 0, 245, 32, 238],⟨areaIndex (1,7,8),true,(54891/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[192, 16, 229, 5, 265, 56, 263],⟨areaIndex (0,1,7),true,(78037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 11, 230, 31, 12, 14],⟨areaIndex (3,4,7),false,(8751/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 12, 231, 32, 194, 230],⟨areaIndex (3,5,7),false,(146087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 224, 226, 229, 46, 22, 35],⟨areaIndex (1,8,9),true,(168607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 225, 227, 230, 237, 51, 10],⟨areaIndex (2,8,9),true,(81377/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(81377/500000)⟩, ⟨areaIndex (1,8,9),true,(168607/1000000)⟩, ⟨areaIndex (3,5,7),false,(146087/250000)⟩,
   ⟨areaIndex (3,4,7),false,(8751/20000)⟩, ⟨areaIndex (0,1,7),true,(78037/500000)⟩, ⟨areaIndex (1,7,8),true,(54891/500000)⟩,
   ⟨areaIndex (2,3,8),true,(167357/1000000)⟩, ⟨areaIndex (1,3,8),true,(79927/500000)⟩, ⟨areaIndex (3,7,9),true,(128977/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(95603/1000000)⟩, ⟨areaIndex (2,3,7),true,(227671/1000000)⟩, ⟨areaIndex (2,7,9),true,(4239/25000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 40, 228, 9, 49, 19, 251],⟨areaIndex (1,2,8),true,(99221/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 229],⟨areaIndex (0,1,3),true,(11088/15625)⟩⟩,
   .regular ⟨.polynomial 21,[14, 230],⟨areaIndex (0,2,3),true,(722567/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 231],⟨areaIndex (1,3,5),true,(11088/15625)⟩⟩,
   .regular ⟨.polynomial 23,[16, 232],⟨areaIndex (2,3,5),true,(722567/1000000)⟩⟩, .regular ⟨.polynomial 0,[227, 9, 43],⟨areaIndex (0,3,7),false,(1646/3125)⟩⟩,
   .regular ⟨.polynomial 24,[13, 40, 237],⟨areaIndex (1,3,4),true,(351647/1000000)⟩⟩, .regular ⟨.polynomial 25,[41, 8, 231],⟨areaIndex (1,4,9),true,(901/2500)⟩⟩,
   .regular ⟨.polynomial 26,[14, 244, 239],⟨areaIndex (2,3,4),true,(353357/1000000)⟩⟩, .regular ⟨.polynomial 27,[44, 243, 24],⟨areaIndex (2,4,5),true,(214573/500000)⟩⟩,
   .regular ⟨.polynomial 28,[246, 10, 234],⟨areaIndex (2,4,9),true,(174377/500000)⟩⟩, .regular ⟨.polynomial 29,[245, 22, 44],⟨areaIndex (2,5,9),true,(185889/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(185889/500000)⟩, ⟨areaIndex (2,4,9),true,(174377/500000)⟩, ⟨areaIndex (2,4,5),true,(214573/500000)⟩,
   ⟨areaIndex (2,3,4),true,(353357/1000000)⟩, ⟨areaIndex (1,4,9),true,(901/2500)⟩, ⟨areaIndex (1,3,4),true,(351647/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(1646/3125)⟩, ⟨areaIndex (2,3,5),true,(722567/1000000)⟩, ⟨areaIndex (1,3,5),true,(11088/15625)⟩,
   ⟨areaIndex (0,2,3),true,(722567/1000000)⟩, ⟨areaIndex (0,1,3),true,(11088/15625)⟩, ⟨areaIndex (1,2,8),true,(99221/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 53,[21, 240, 52],⟨areaIndex (3,5,7),true,(64457/200000)⟩⟩, .regular ⟨.polynomial 3,[283, 251, 10, 262, 231],⟨areaIndex (1,2,3),true,(10929/100000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 252, 272, 0, 234],⟨areaIndex (1,3,9),true,(107293/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 243, 274, 53, 9],⟨areaIndex (1,3,8),true,(160199/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[60, 22, 275, 11, 236],⟨areaIndex (3,5,8),true,(24051/250000)⟩⟩, .regular ⟨.polynomial 6,[14, 245, 276, 27, 11],⟨areaIndex (2,3,8),true,(83889/500000)⟩⟩,
   .regular ⟨.polynomial 33,[283, 251, 275, 13, 35],⟨areaIndex (0,3,5),true,(29181/250000)⟩⟩, .regular ⟨.polynomial 55,[38, 45, 253, 17, 270, 0, 239],⟨areaIndex (1,5,7),true,(61821/500000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 276, 253, 56, 10, 46, 217],⟨areaIndex (0,4,7),true,(48837/250000)⟩⟩, .regular ⟨.polynomial 36,[47, 257, 249, 50, 280, 56, 37],⟨areaIndex (0,7,8),true,(68673/500000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 258, 250, 12, 5, 57, 38],⟨areaIndex (5,7,8),true,(70897/500000)⟩⟩, .regular ⟨.polynomial 56,[251, 12, 250, 58, 31, 259, 39],⟨areaIndex (7,8,9),true,(48603/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(48603/500000)⟩, ⟨areaIndex (5,7,8),true,(70897/500000)⟩, ⟨areaIndex (0,7,8),true,(68673/500000)⟩,
   ⟨areaIndex (0,4,7),true,(48837/250000)⟩, ⟨areaIndex (1,5,7),true,(61821/500000)⟩, ⟨areaIndex (0,3,5),true,(29181/250000)⟩,
   ⟨areaIndex (2,3,8),true,(83889/500000)⟩, ⟨areaIndex (3,5,8),true,(24051/250000)⟩, ⟨areaIndex (1,3,8),true,(160199/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(107293/1000000)⟩, ⟨areaIndex (1,2,3),true,(10929/100000)⟩, ⟨areaIndex (3,5,7),true,(64457/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[17, 258, 256, 43, 268, 19, 41],⟨areaIndex (1,3,7),true,(200559/1000000)⟩⟩, .regular ⟨.polynomial 39,[269, 13, 45, 44, 17, 259, 42],⟨areaIndex (1,7,9),true,(151687/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 260, 7, 277, 294, 36, 243],⟨areaIndex (0,2,7),true,(24857/250000)⟩⟩, .regular ⟨.polynomial 12,[297, 259, 13, 6, 24, 271, 249],⟨areaIndex (2,4,7),true,(130037/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 41, 24, 264, 47, 259, 225],⟨areaIndex (1,4,8),true,(12403/125000)⟩⟩, .regular ⟨.polynomial 49,[24, 282, 10, 40, 294, 37, 249],⟨areaIndex (5,7,9),true,(110071/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[252, 34, 5],⟨areaIndex (0,3,7),false,(261923/500000)⟩⟩, .regular ⟨.polynomial 50,[253, 290, 15],⟨areaIndex (0,1,8),false,(7841/12500)⟩⟩,
   .regular ⟨.polynomial 43,[36, 10, 37],⟨areaIndex (0,1,8),true,(201601/500000)⟩⟩, .regular ⟨.polynomial 51,[6, 12, 5],⟨areaIndex (0,2,4),true,(424813/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 12, 46],⟨areaIndex (0,2,8),true,(359491/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 288, 46],⟨areaIndex (0,2,9),true,(90497/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(90497/250000)⟩, ⟨areaIndex (0,2,8),true,(359491/1000000)⟩, ⟨areaIndex (0,2,4),true,(424813/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(201601/500000)⟩, ⟨areaIndex (0,1,8),false,(7841/12500)⟩, ⟨areaIndex (0,3,7),false,(261923/500000)⟩,
   ⟨areaIndex (5,7,9),true,(110071/1000000)⟩, ⟨areaIndex (1,4,8),true,(12403/125000)⟩, ⟨areaIndex (2,4,7),true,(130037/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(24857/250000)⟩, ⟨areaIndex (1,7,9),true,(151687/1000000)⟩, ⟨areaIndex (1,3,7),true,(200559/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 46,[295, 14, 264],⟨areaIndex (0,3,7),true,(161673/500000)⟩⟩, .regular ⟨.polynomial 57,[281, 17, 52],⟨areaIndex (1,4,5),true,(424167/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 39, 262],⟨areaIndex (1,4,9),true,(360831/1000000)⟩⟩, .regular ⟨.polynomial 15,[21, 275, 270],⟨areaIndex (2,3,4),true,(176889/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 274, 55],⟨areaIndex (2,4,5),true,(215281/500000)⟩⟩, .regular ⟨.polynomial 47,[24, 269, 18],⟨areaIndex (3,5,7),true,(165499/500000)⟩⟩,
   .regular ⟨.polynomial 58,[268, 266, 18],⟨areaIndex (4,7,9),true,(141603/500000)⟩⟩, .support 59 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [275, 12] ⟨areaIndex (0,3,4),true,(34033/250000)⟩,
   .regular ⟨.polynomial 17,[30],⟨areaIndex (1,2,5),true,(10929/100000)⟩⟩, .regular ⟨.polynomial 18,[40],⟨areaIndex (3,4,5),false,(277433/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(323111/500000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (2,3,4),false,(284719/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(284719/500000)⟩, ⟨areaIndex (2,4,5),false,(323111/500000)⟩, ⟨areaIndex (3,4,5),false,(277433/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(10929/100000)⟩, ⟨areaIndex (0,3,4),true,(34033/250000)⟩, ⟨areaIndex (4,7,9),true,(141603/500000)⟩,
   ⟨areaIndex (3,5,7),true,(165499/500000)⟩, ⟨areaIndex (2,4,5),true,(215281/500000)⟩, ⟨areaIndex (2,3,4),true,(176889/500000)⟩,
   ⟨areaIndex (1,4,9),true,(360831/1000000)⟩, ⟨areaIndex (1,4,5),true,(424167/1000000)⟩, ⟨areaIndex (0,3,7),true,(161673/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[270, 23, 11, 52, 305, 10, 281],⟨areaIndex (4,5,7),true,(214617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[271, 33, 308, 16, 319, 269],⟨areaIndex (0,2,8),false,(315427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[271, 294, 29, 54, 15, 49, 286],⟨areaIndex (2,7,8),true,(62071/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[272, 295, 30, 55, 15, 300, 40],⟨areaIndex (2,7,9),true,(170779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[20, 57, 30, 56, 49, 38, 34],⟨areaIndex (2,3,7),true,(231173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[273, 35, 312, 18, 34, 48],⟨areaIndex (3,5,8),true,(96501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 3, 32, 27, 312, 292, 281],⟨areaIndex (3,7,9),true,(129601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[24, 283, 33, 314, 53, 30],⟨areaIndex (1,3,8),true,(161589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[25, 284, 34, 315, 53, 3],⟨areaIndex (2,3,8),true,(4233/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 288, 293, 0, 308, 32, 301],⟨areaIndex (1,7,8),true,(55283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[255, 16, 292, 5, 328, 56, 326],⟨areaIndex (0,1,7),true,(78113/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 10, 293, 31, 11, 13],⟨areaIndex (3,4,7),false,(42873/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(42873/100000)⟩, ⟨areaIndex (0,1,7),true,(78113/500000)⟩, ⟨areaIndex (1,7,8),true,(55283/500000)⟩,
   ⟨areaIndex (2,3,8),true,(4233/25000)⟩, ⟨areaIndex (1,3,8),true,(161589/1000000)⟩, ⟨areaIndex (3,7,9),true,(129601/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(96501/1000000)⟩, ⟨areaIndex (2,3,7),true,(231173/1000000)⟩, ⟨areaIndex (2,7,9),true,(170779/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(62071/500000)⟩, ⟨areaIndex (0,2,8),false,(315427/500000)⟩, ⟨areaIndex (4,5,7),true,(214617/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 11, 294, 32, 257, 293],⟨areaIndex (3,5,7),false,(23223/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 287, 289, 292, 46, 22, 35],⟨areaIndex (1,8,9),true,(2149/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 288, 290, 293, 300, 51, 10],⟨areaIndex (2,8,9),true,(165349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 40, 291, 9, 49, 18, 314],⟨areaIndex (1,2,8),true,(99587/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 292],⟨areaIndex (0,1,3),true,(44401/62500)⟩⟩, .regular ⟨.polynomial 21,[14, 293],⟨areaIndex (0,2,3),true,(90499/125000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 294],⟨areaIndex (2,3,5),true,(90499/125000)⟩⟩, .regular ⟨.polynomial 0,[289, 8, 42],⟨areaIndex (0,3,7),false,(261847/500000)⟩⟩,
   .regular ⟨.polynomial 0,[290, 9, 31],⟨areaIndex (1,3,7),false,(400907/1000000)⟩⟩, .regular ⟨.polynomial 24,[13, 40, 300],⟨areaIndex (1,3,4),true,(353813/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[41, 8, 294],⟨areaIndex (1,4,9),true,(22759/62500)⟩⟩, .regular ⟨.polynomial 26,[14, 307, 302],⟨areaIndex (2,3,4),true,(8883/25000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(8883/25000)⟩, ⟨areaIndex (1,4,9),true,(22759/62500)⟩, ⟨areaIndex (1,3,4),true,(353813/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(400907/1000000)⟩, ⟨areaIndex (0,3,7),false,(261847/500000)⟩, ⟨areaIndex (2,3,5),true,(90499/125000)⟩,
   ⟨areaIndex (0,2,3),true,(90499/125000)⟩, ⟨areaIndex (0,1,3),true,(44401/62500)⟩, ⟨areaIndex (1,2,8),true,(99587/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(165349/1000000)⟩, ⟨areaIndex (1,8,9),true,(2149/12500)⟩, ⟨areaIndex (3,5,7),false,(23223/40000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 27,[44, 306, 23],⟨areaIndex (2,4,5),true,(218827/500000)⟩⟩, .regular ⟨.polynomial 28,[309, 10, 297],⟨areaIndex (2,4,9),true,(351349/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[308, 22, 44],⟨areaIndex (2,5,9),true,(7477/20000)⟩⟩, .regular ⟨.polynomial 53,[21, 303, 52],⟨areaIndex (3,5,7),true,(66259/200000)⟩⟩,
   .regular ⟨.polynomial 60,[62, 320, 327, 6, 7],⟨areaIndex (1,2,4),true,(107427/1000000)⟩⟩, .regular ⟨.polynomial 3,[347, 315, 11, 326, 295],⟨areaIndex (1,2,3),true,(109481/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 316, 336, 0, 298],⟨areaIndex (1,3,9),true,(53717/500000)⟩⟩, .regular ⟨.polynomial 32,[14, 307, 338, 54, 11],⟨areaIndex (1,3,8),true,(6471/40000)⟩⟩,
   .regular ⟨.polynomial 54,[61, 23, 339, 13, 300],⟨areaIndex (3,5,8),true,(96849/1000000)⟩⟩, .regular ⟨.polynomial 6,[15, 309, 340, 28, 13],⟨areaIndex (2,3,8),true,(84811/500000)⟩⟩,
   .regular ⟨.polynomial 33,[347, 315, 339, 15, 35],⟨areaIndex (0,3,5),true,(14697/125000)⟩⟩, .regular ⟨.polynomial 61,[6, 46, 327, 17, 334, 39, 305],⟨areaIndex (2,4,7),true,(130301/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(130301/1000000)⟩, ⟨areaIndex (0,3,5),true,(14697/125000)⟩, ⟨areaIndex (2,3,8),true,(84811/500000)⟩,
   ⟨areaIndex (3,5,8),true,(96849/1000000)⟩, ⟨areaIndex (1,3,8),true,(6471/40000)⟩, ⟨areaIndex (1,3,9),true,(53717/500000)⟩,
   ⟨areaIndex (1,2,3),true,(109481/1000000)⟩, ⟨areaIndex (1,2,4),true,(107427/1000000)⟩, ⟨areaIndex (3,5,7),true,(66259/200000)⟩,
   ⟨areaIndex (2,5,9),true,(7477/20000)⟩, ⟨areaIndex (2,4,9),true,(351349/1000000)⟩, ⟨areaIndex (2,4,5),true,(218827/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 62,[7, 343, 320, 19, 20, 40, 304],⟨areaIndex (1,4,8),true,(99653/1000000)⟩⟩, .regular ⟨.polynomial 55,[40, 48, 319, 20, 336, 2, 305],⟨areaIndex (1,5,7),true,(124923/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 342, 319, 59, 13, 49, 283],⟨areaIndex (0,4,7),true,(202651/1000000)⟩⟩, .regular ⟨.polynomial 36,[50, 323, 315, 53, 346, 3, 39],⟨areaIndex (0,7,8),true,(143469/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 324, 316, 15, 7, 4, 40],⟨areaIndex (5,7,8),true,(29549/200000)⟩⟩, .regular ⟨.polynomial 56,[317, 15, 316, 5, 34, 325, 41],⟨areaIndex (7,8,9),true,(24957/250000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 324, 322, 45, 334, 23, 43],⟨areaIndex (1,3,7),true,(40459/200000)⟩⟩, .regular ⟨.polynomial 39,[335, 16, 48, 46, 20, 325, 44],⟨areaIndex (1,7,9),true,(154103/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[27, 326, 9, 343, 360, 39, 309],⟨areaIndex (0,2,7),true,(99913/1000000)⟩⟩, .regular ⟨.polynomial 12,[363, 325, 15, 6, 27, 337, 315],⟨areaIndex (2,4,7),true,(65569/500000)⟩⟩,
   .regular ⟨.polynomial 49,[27, 347, 11, 42, 359, 39, 314],⟨areaIndex (5,7,9),true,(110603/1000000)⟩⟩, .regular ⟨.polynomial 42,[317, 36, 4],⟨areaIndex (0,3,7),false,(260979/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(260979/500000)⟩, ⟨areaIndex (5,7,9),true,(110603/1000000)⟩, ⟨areaIndex (2,4,7),true,(65569/500000)⟩,
   ⟨areaIndex (0,2,7),true,(99913/1000000)⟩, ⟨areaIndex (1,7,9),true,(154103/1000000)⟩, ⟨areaIndex (1,3,7),true,(40459/200000)⟩,
   ⟨areaIndex (7,8,9),true,(24957/250000)⟩, ⟨areaIndex (5,7,8),true,(29549/200000)⟩, ⟨areaIndex (0,7,8),true,(143469/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(202651/1000000)⟩, ⟨areaIndex (1,5,7),true,(124923/1000000)⟩, ⟨areaIndex (1,4,8),true,(99653/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 50,[318, 355, 16],⟨areaIndex (0,1,8),false,(78213/125000)⟩⟩, .regular ⟨.polynomial 43,[38, 9, 39],⟨areaIndex (0,1,8),true,(410261/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 11, 4],⟨areaIndex (0,2,4),true,(216851/500000)⟩⟩, .regular ⟨.polynomial 14,[6, 11, 48],⟨areaIndex (0,2,8),true,(91881/250000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 353, 48],⟨areaIndex (0,2,9),true,(90923/250000)⟩⟩, .regular ⟨.polynomial 46,[360, 13, 329],⟨areaIndex (0,3,7),true,(329469/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[346, 16, 53],⟨areaIndex (1,4,5),true,(21627/50000)⟩⟩, .regular ⟨.polynomial 52,[18, 41, 327],⟨areaIndex (1,4,9),true,(364573/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 340, 335],⟨areaIndex (2,3,4),true,(177811/500000)⟩⟩, .regular ⟨.polynomial 16,[11, 339, 56],⟨areaIndex (2,4,5),true,(87751/200000)⟩⟩,
   .regular ⟨.polynomial 47,[25, 334, 17],⟨areaIndex (3,5,7),true,(168797/500000)⟩⟩, .regular ⟨.polynomial 58,[333, 331, 17],⟨areaIndex (4,7,9),true,(71457/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(71457/250000)⟩, ⟨areaIndex (3,5,7),true,(168797/500000)⟩, ⟨areaIndex (2,4,5),true,(87751/200000)⟩,
   ⟨areaIndex (2,3,4),true,(177811/500000)⟩, ⟨areaIndex (1,4,9),true,(364573/1000000)⟩, ⟨areaIndex (1,4,5),true,(21627/50000)⟩,
   ⟨areaIndex (0,3,7),true,(329469/1000000)⟩, ⟨areaIndex (0,2,9),true,(90923/250000)⟩, ⟨areaIndex (0,2,8),true,(91881/250000)⟩,
   ⟨areaIndex (0,2,4),true,(216851/500000)⟩, ⟨areaIndex (0,1,8),true,(410261/1000000)⟩, ⟨areaIndex (0,1,8),false,(78213/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.support 59 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [340, 12] ⟨areaIndex (0,3,4),true,(136647/1000000)⟩, .regular ⟨.polynomial 17,[31],⟨areaIndex (1,2,5),true,(109481/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43],⟨areaIndex (3,4,5),false,(34501/125000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(322189/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (2,3,4),false,(112249/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[335, 22, 11, 54, 370, 10, 346],⟨areaIndex (4,5,7),true,(220053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[336, 34, 373, 16, 384, 334],⟨areaIndex (0,2,8),false,(125849/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[336, 359, 28, 56, 15, 51, 351],⟨areaIndex (2,7,8),true,(125181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[337, 360, 29, 57, 15, 365, 42],⟨areaIndex (2,7,9),true,(171501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[20, 59, 29, 58, 51, 39, 35],⟨areaIndex (2,3,7),true,(46617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[338, 36, 377, 18, 35, 51],⟨areaIndex (3,5,8),true,(97049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 3, 31, 26, 377, 357, 346],⟨areaIndex (3,7,9),true,(65001/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(65001/500000)⟩, ⟨areaIndex (3,5,8),true,(97049/1000000)⟩, ⟨areaIndex (2,3,7),true,(46617/200000)⟩,
   ⟨areaIndex (2,7,9),true,(171501/1000000)⟩, ⟨areaIndex (2,7,8),true,(125181/1000000)⟩, ⟨areaIndex (0,2,8),false,(125849/200000)⟩,
   ⟨areaIndex (4,5,7),true,(220053/1000000)⟩, ⟨areaIndex (2,3,4),false,(112249/200000)⟩, ⟨areaIndex (2,4,5),false,(322189/500000)⟩,
   ⟨areaIndex (3,4,5),false,(34501/125000)⟩, ⟨areaIndex (1,2,5),true,(109481/1000000)⟩, ⟨areaIndex (0,3,4),true,(136647/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[24, 348, 32, 379, 55, 29],⟨areaIndex (1,3,8),true,(81311/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[25, 349, 33, 380, 55, 3],⟨areaIndex (2,3,8),true,(170527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 353, 358, 0, 373, 31, 366],⟨areaIndex (1,7,8),true,(11111/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[320, 16, 357, 5, 393, 58, 391],⟨areaIndex (0,1,7),true,(156307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 10, 358, 30, 11, 13],⟨areaIndex (3,4,7),false,(84439/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 11, 359, 31, 322, 358],⟨areaIndex (3,5,7),false,(578091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 352, 354, 357, 47, 22, 34],⟨areaIndex (1,8,9),true,(43589/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 353, 355, 358, 365, 53, 10],⟨areaIndex (2,8,9),true,(209/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 39, 356, 9, 50, 18, 379],⟨areaIndex (1,2,8),true,(99863/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 357],⟨areaIndex (0,1,3),true,(8887/12500)⟩⟩,
   .regular ⟨.polynomial 21,[14, 358],⟨areaIndex (0,2,3),true,(725031/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 359],⟨areaIndex (2,3,5),true,(725031/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(725031/1000000)⟩, ⟨areaIndex (0,2,3),true,(725031/1000000)⟩, ⟨areaIndex (0,1,3),true,(8887/12500)⟩,
   ⟨areaIndex (1,2,8),true,(99863/1000000)⟩, ⟨areaIndex (2,8,9),true,(209/1250)⟩, ⟨areaIndex (1,8,9),true,(43589/250000)⟩,
   ⟨areaIndex (3,5,7),false,(578091/1000000)⟩, ⟨areaIndex (3,4,7),false,(84439/200000)⟩, ⟨areaIndex (0,1,7),true,(156307/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(11111/100000)⟩, ⟨areaIndex (2,3,8),true,(170527/1000000)⟩, ⟨areaIndex (1,3,8),true,(81311/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 0,[354, 8, 41],⟨areaIndex (0,3,7),false,(521877/1000000)⟩⟩, .regular ⟨.polynomial 0,[355, 9, 31],⟨areaIndex (1,3,7),false,(394703/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 49, 365],⟨areaIndex (1,3,4),true,(14211/40000)⟩⟩, .regular ⟨.polynomial 25,[50, 8, 359],⟨areaIndex (1,4,9),true,(367009/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 372, 367],⟨areaIndex (2,3,4),true,(356527/1000000)⟩⟩, .regular ⟨.polynomial 27,[43, 371, 23],⟨areaIndex (2,4,5),true,(444191/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[374, 10, 362],⟨areaIndex (2,4,9),true,(883/2500)⟩⟩, .regular ⟨.polynomial 29,[373, 22, 44],⟨areaIndex (2,5,9),true,(5861/15625)⟩⟩,
   .regular ⟨.polynomial 53,[21, 368, 51],⟨areaIndex (3,5,7),true,(168897/500000)⟩⟩, .regular ⟨.polynomial 60,[63, 385, 392, 6, 7],⟨areaIndex (1,2,4),true,(21901/200000)⟩⟩,
   .regular ⟨.polynomial 3,[412, 380, 11, 391, 360],⟨areaIndex (1,2,3),true,(5481/50000)⟩⟩, .regular ⟨.polynomial 5,[13, 381, 401, 0, 363],⟨areaIndex (1,3,9),true,(107533/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(107533/1000000)⟩, ⟨areaIndex (1,2,3),true,(5481/50000)⟩, ⟨areaIndex (1,2,4),true,(21901/200000)⟩,
   ⟨areaIndex (3,5,7),true,(168897/500000)⟩, ⟨areaIndex (2,5,9),true,(5861/15625)⟩, ⟨areaIndex (2,4,9),true,(883/2500)⟩,
   ⟨areaIndex (2,4,5),true,(444191/1000000)⟩, ⟨areaIndex (2,3,4),true,(356527/1000000)⟩, ⟨areaIndex (1,4,9),true,(367009/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(14211/40000)⟩, ⟨areaIndex (1,3,7),false,(394703/1000000)⟩, ⟨areaIndex (0,3,7),false,(521877/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 32,[14, 372, 403, 53, 11],⟨areaIndex (1,3,8),true,(20343/125000)⟩⟩, .regular ⟨.polynomial 54,[62, 23, 404, 13, 365],⟨areaIndex (3,5,8),true,(48637/500000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 374, 405, 28, 13],⟨areaIndex (2,3,8),true,(170739/1000000)⟩⟩, .regular ⟨.polynomial 33,[412, 380, 404, 15, 35],⟨areaIndex (0,3,5),true,(59031/500000)⟩⟩,
   .regular ⟨.polynomial 61,[6, 46, 392, 17, 399, 39, 370],⟨areaIndex (2,4,7),true,(13199/100000)⟩⟩, .regular ⟨.polynomial 62,[7, 408, 385, 19, 20, 40, 369],⟨areaIndex (1,4,8),true,(100023/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 48, 384, 20, 401, 2, 370],⟨areaIndex (1,5,7),true,(31461/250000)⟩⟩, .regular ⟨.polynomial 34,[14, 407, 384, 58, 13, 49, 348],⟨areaIndex (0,4,7),true,(104077/500000)⟩⟩,
   .regular ⟨.polynomial 36,[50, 388, 380, 53, 411, 3, 39],⟨areaIndex (0,7,8),true,(14833/100000)⟩⟩, .regular ⟨.polynomial 37,[12, 389, 381, 15, 7, 4, 40],⟨areaIndex (5,7,8),true,(152453/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[382, 15, 381, 5, 34, 390, 41],⟨areaIndex (7,8,9),true,(101939/1000000)⟩⟩, .regular ⟨.polynomial 38,[20, 389, 387, 45, 399, 23, 43],⟨areaIndex (1,3,7),true,(101659/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(101659/500000)⟩, ⟨areaIndex (7,8,9),true,(101939/1000000)⟩, ⟨areaIndex (5,7,8),true,(152453/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(14833/100000)⟩, ⟨areaIndex (0,4,7),true,(104077/500000)⟩, ⟨areaIndex (1,5,7),true,(31461/250000)⟩,
   ⟨areaIndex (1,4,8),true,(100023/1000000)⟩, ⟨areaIndex (2,4,7),true,(13199/100000)⟩, ⟨areaIndex (0,3,5),true,(59031/500000)⟩,
   ⟨areaIndex (2,3,8),true,(170739/1000000)⟩, ⟨areaIndex (3,5,8),true,(48637/500000)⟩, ⟨areaIndex (1,3,8),true,(20343/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[400, 16, 48, 46, 20, 390, 44],⟨areaIndex (1,7,9),true,(38917/250000)⟩⟩, .regular ⟨.polynomial 40,[27, 391, 9, 408, 425, 39, 374],⟨areaIndex (0,2,7),true,(100191/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[26, 411, 10, 41, 423, 38, 378],⟨areaIndex (5,7,9),true,(110939/1000000)⟩⟩, .regular ⟨.polynomial 42,[381, 35, 3],⟨areaIndex (0,3,7),false,(260427/500000)⟩⟩,
   .regular ⟨.polynomial 50,[382, 419, 15],⟨areaIndex (0,1,8),false,(124947/200000)⟩⟩, .regular ⟨.polynomial 43,[37, 8, 38],⟨areaIndex (0,1,8),true,(415747/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 10, 13],⟨areaIndex (0,2,4),true,(88067/200000)⟩⟩, .regular ⟨.polynomial 14,[5, 10, 47],⟨areaIndex (0,2,8),true,(186851/500000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 417, 47],⟨areaIndex (0,2,9),true,(91173/250000)⟩⟩, .regular ⟨.polynomial 46,[424, 12, 393],⟨areaIndex (0,3,7),true,(33433/100000)⟩⟩,
   .regular ⟨.polynomial 57,[410, 15, 52],⟨areaIndex (1,4,5),true,(438897/1000000)⟩⟩, .regular ⟨.polynomial 52,[17, 40, 391],⟨areaIndex (1,4,9),true,(367379/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(367379/1000000)⟩, ⟨areaIndex (1,4,5),true,(438897/1000000)⟩, ⟨areaIndex (0,3,7),true,(33433/100000)⟩,
   ⟨areaIndex (0,2,9),true,(91173/250000)⟩, ⟨areaIndex (0,2,8),true,(186851/500000)⟩, ⟨areaIndex (0,2,4),true,(88067/200000)⟩,
   ⟨areaIndex (0,1,8),true,(415747/1000000)⟩, ⟨areaIndex (0,1,8),false,(124947/200000)⟩, ⟨areaIndex (0,3,7),false,(260427/500000)⟩,
   ⟨areaIndex (5,7,9),true,(110939/1000000)⟩, ⟨areaIndex (0,2,7),true,(100191/1000000)⟩, ⟨areaIndex (1,7,9),true,(38917/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 15,[21, 404, 399],⟨areaIndex (2,3,4),true,(356739/1000000)⟩⟩, .regular ⟨.polynomial 16,[20, 403, 55],⟨areaIndex (2,4,5),true,(445043/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 398, 16],⟨areaIndex (3,5,7),true,(342727/1000000)⟩⟩, .regular ⟨.polynomial 58,[397, 395, 16],⟨areaIndex (4,7,9),true,(287939/1000000)⟩⟩,
   .support 59 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [404, 12] ⟨areaIndex (0,3,4),true,(34237/250000)⟩, .regular ⟨.polynomial 17,[30],⟨areaIndex (1,2,5),true,(5481/50000)⟩⟩,
   .regular ⟨.polynomial 18,[42],⟨areaIndex (3,4,5),false,(274969/1000000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(643261/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (2,3,4),false,(554957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[399, 21, 11, 53, 434, 10, 410],⟨areaIndex (4,5,7),true,(224341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[400, 33, 437, 16, 448, 398],⟨areaIndex (0,2,8),false,(125651/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[400, 423, 27, 55, 15, 50, 415],⟨areaIndex (2,7,8),true,(125981/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(125981/1000000)⟩, ⟨areaIndex (0,2,8),false,(125651/200000)⟩, ⟨areaIndex (4,5,7),true,(224341/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(554957/1000000)⟩, ⟨areaIndex (2,4,5),false,(643261/1000000)⟩, ⟨areaIndex (3,4,5),false,(274969/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(5481/50000)⟩, ⟨areaIndex (0,3,4),true,(34237/250000)⟩, ⟨areaIndex (4,7,9),true,(287939/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(342727/1000000)⟩, ⟨areaIndex (2,4,5),true,(445043/1000000)⟩, ⟨areaIndex (2,3,4),true,(356739/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[401, 424, 28, 56, 15, 429, 41],⟨areaIndex (2,7,9),true,(10749/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[20, 58, 28, 57, 50, 38, 34],⟨areaIndex (2,3,7),true,(234363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[402, 35, 441, 18, 34, 50],⟨areaIndex (3,5,8),true,(48697/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 3, 30, 25, 441, 421, 410],⟨areaIndex (3,7,9),true,(130297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[24, 412, 31, 443, 54, 28],⟨areaIndex (1,3,8),true,(163247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[25, 413, 32, 444, 54, 3],⟨areaIndex (2,3,8),true,(85651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 417, 422, 0, 437, 30, 430],⟨areaIndex (1,7,8),true,(111487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[384, 16, 421, 5, 457, 57, 455],⟨areaIndex (0,1,7),true,(156363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 10, 422, 39, 11, 13],⟨areaIndex (3,4,7),false,(208637/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[0, 415, 417, 420, 46, 47, 440],⟨areaIndex (1,2,8),true,(50191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 416, 418, 421, 46, 22, 33],⟨areaIndex (1,8,9),true,(88087/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 417, 419, 422, 429, 52, 10],⟨areaIndex (2,8,9),true,(33719/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(33719/200000)⟩, ⟨areaIndex (1,8,9),true,(88087/500000)⟩, ⟨areaIndex (1,2,8),true,(50191/500000)⟩,
   ⟨areaIndex (3,4,7),false,(208637/500000)⟩, ⟨areaIndex (0,1,7),true,(156363/1000000)⟩, ⟨areaIndex (1,7,8),true,(111487/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(85651/500000)⟩, ⟨areaIndex (1,3,8),true,(163247/1000000)⟩, ⟨areaIndex (3,7,9),true,(130297/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(48697/500000)⟩, ⟨areaIndex (2,3,7),true,(234363/1000000)⟩, ⟨areaIndex (2,7,9),true,(10749/62500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 20,[5, 420],⟨areaIndex (0,1,3),true,(711337/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 421],⟨areaIndex (0,2,3),true,(725831/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 422],⟨areaIndex (2,3,5),true,(725831/1000000)⟩⟩, .regular ⟨.polynomial 0,[417, 7, 39],⟨areaIndex (0,3,7),false,(260399/500000)⟩⟩,
   .regular ⟨.polynomial 0,[418, 8, 30],⟨areaIndex (1,3,7),false,(194893/500000)⟩⟩, .regular ⟨.polynomial 24,[12, 47, 428],⟨areaIndex (1,3,4),true,(35627/100000)⟩⟩,
   .regular ⟨.polynomial 25,[48, 7, 422],⟨areaIndex (1,4,9),true,(369197/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 435, 430],⟨areaIndex (2,3,4),true,(178651/500000)⟩⟩,
   .regular ⟨.polynomial 27,[51, 434, 22],⟨areaIndex (2,4,5),true,(449331/1000000)⟩⟩, .regular ⟨.polynomial 28,[437, 9, 425],⟨areaIndex (2,4,9),true,(70919/200000)⟩⟩,
   .regular ⟨.polynomial 29,[436, 21, 43],⟨areaIndex (2,5,9),true,(375923/1000000)⟩⟩, .regular ⟨.polynomial 53,[20, 431, 49],⟨areaIndex (3,5,7),true,(342847/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(342847/1000000)⟩, ⟨areaIndex (2,5,9),true,(375923/1000000)⟩, ⟨areaIndex (2,4,9),true,(70919/200000)⟩,
   ⟨areaIndex (2,4,5),true,(449331/1000000)⟩, ⟨areaIndex (2,3,4),true,(178651/500000)⟩, ⟨areaIndex (1,4,9),true,(369197/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(35627/100000)⟩, ⟨areaIndex (1,3,7),false,(194893/500000)⟩, ⟨areaIndex (0,3,7),false,(260399/500000)⟩,
   ⟨areaIndex (2,3,5),true,(725831/1000000)⟩, ⟨areaIndex (0,2,3),true,(725831/1000000)⟩, ⟨areaIndex (0,1,3),true,(711337/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 60,[61, 448, 455, 6, 7],⟨areaIndex (1,2,4),true,(111157/1000000)⟩⟩, .regular ⟨.polynomial 3,[475, 443, 11, 454, 423],⟨areaIndex (1,2,3),true,(3429/31250)⟩⟩,
   .regular ⟨.polynomial 5,[13, 444, 464, 0, 426],⟨areaIndex (1,3,9),true,(53803/500000)⟩⟩, .regular ⟨.polynomial 32,[14, 435, 466, 51, 11],⟨areaIndex (1,3,8),true,(163331/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[60, 22, 467, 13, 428],⟨areaIndex (3,5,8),true,(97551/1000000)⟩⟩, .regular ⟨.polynomial 6,[15, 437, 468, 27, 13],⟨areaIndex (2,3,8),true,(171463/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[475, 443, 467, 15, 34],⟨areaIndex (0,3,5),true,(118383/1000000)⟩⟩, .regular ⟨.polynomial 61,[6, 45, 455, 17, 462, 38, 433],⟨areaIndex (2,4,7),true,(66669/500000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 471, 448, 19, 22, 39, 432],⟨areaIndex (1,4,8),true,(20069/200000)⟩⟩, .regular ⟨.polynomial 55,[39, 47, 447, 20, 464, 2, 433],⟨areaIndex (1,5,7),true,(126559/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 470, 447, 56, 13, 48, 411],⟨areaIndex (0,4,7),true,(212537/1000000)⟩⟩, .regular ⟨.polynomial 36,[49, 451, 443, 52, 474, 3, 38],⟨areaIndex (0,7,8),true,(152163/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(152163/1000000)⟩, ⟨areaIndex (0,4,7),true,(212537/1000000)⟩, ⟨areaIndex (1,5,7),true,(126559/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(20069/200000)⟩, ⟨areaIndex (2,4,7),true,(66669/500000)⟩, ⟨areaIndex (0,3,5),true,(118383/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(171463/1000000)⟩, ⟨areaIndex (3,5,8),true,(97551/1000000)⟩, ⟨areaIndex (1,3,8),true,(163331/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(53803/500000)⟩, ⟨areaIndex (1,2,3),true,(3429/31250)⟩, ⟨areaIndex (1,2,4),true,(111157/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 37,[12, 452, 444, 15, 7, 4, 39],⟨areaIndex (5,7,8),true,(156191/1000000)⟩⟩, .regular ⟨.polynomial 56,[445, 15, 444, 5, 33, 453, 40],⟨areaIndex (7,8,9),true,(103603/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 452, 450, 44, 462, 23, 42],⟨areaIndex (1,3,7),true,(20399/100000)⟩⟩, .regular ⟨.polynomial 39,[463, 16, 47, 45, 20, 453, 43],⟨areaIndex (1,7,9),true,(78397/500000)⟩⟩,
   .regular ⟨.polynomial 40,[27, 454, 9, 471, 488, 38, 437],⟨areaIndex (0,2,7),true,(100377/1000000)⟩⟩, .regular ⟨.polynomial 49,[26, 474, 10, 40, 486, 37, 441],⟨areaIndex (5,7,9),true,(111177/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[444, 34, 3],⟨areaIndex (0,3,7),false,(260063/500000)⟩⟩, .regular ⟨.polynomial 50,[445, 482, 15],⟨areaIndex (0,1,8),false,(156037/250000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 8, 37],⟨areaIndex (0,1,8),true,(420013/1000000)⟩⟩, .regular ⟨.polynomial 51,[4, 10, 13],⟨areaIndex (0,2,4),true,(111563/250000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 10, 46],⟨areaIndex (0,2,8),true,(378521/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 480, 46],⟨areaIndex (0,2,9),true,(365361/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(365361/1000000)⟩, ⟨areaIndex (0,2,8),true,(378521/1000000)⟩, ⟨areaIndex (0,2,4),true,(111563/250000)⟩,
   ⟨areaIndex (0,1,8),true,(420013/1000000)⟩, ⟨areaIndex (0,1,8),false,(156037/250000)⟩, ⟨areaIndex (0,3,7),false,(260063/500000)⟩,
   ⟨areaIndex (5,7,9),true,(111177/1000000)⟩, ⟨areaIndex (0,2,7),true,(100377/1000000)⟩, ⟨areaIndex (1,7,9),true,(78397/500000)⟩,
   ⟨areaIndex (1,3,7),true,(20399/100000)⟩, ⟨areaIndex (7,8,9),true,(103603/1000000)⟩, ⟨areaIndex (5,7,8),true,(156191/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 46,[487, 12, 456],⟨areaIndex (0,3,7),true,(338163/1000000)⟩⟩, .regular ⟨.polynomial 57,[473, 15, 51],⟨areaIndex (1,4,5),true,(4439/10000)⟩⟩,
   .regular ⟨.polynomial 52,[17, 39, 454],⟨areaIndex (1,4,9),true,(369519/1000000)⟩⟩, .regular ⟨.polynomial 15,[21, 467, 462],⟨areaIndex (2,3,4),true,(357463/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 466, 54],⟨areaIndex (2,4,5),true,(450679/1000000)⟩⟩, .regular ⟨.polynomial 47,[24, 461, 16],⟨areaIndex (3,5,7),true,(173371/500000)⟩⟩,
   .regular ⟨.polynomial 58,[460, 458, 16],⟨areaIndex (4,7,9),true,(289603/1000000)⟩⟩, .support 59 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [467, 12] ⟨areaIndex (0,3,4),true,(137147/1000000)⟩,
   .regular ⟨.polynomial 17,[30],⟨areaIndex (1,2,5),true,(3429/31250)⟩⟩, .regular ⟨.polynomial 18,[42],⟨areaIndex (3,4,5),false,(274169/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(642537/1000000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (2,3,4),false,(549321/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(549321/1000000)⟩, ⟨areaIndex (2,4,5),false,(642537/1000000)⟩, ⟨areaIndex (3,4,5),false,(274169/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(3429/31250)⟩, ⟨areaIndex (0,3,4),true,(137147/1000000)⟩, ⟨areaIndex (4,7,9),true,(289603/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(173371/500000)⟩, ⟨areaIndex (2,4,5),true,(450679/1000000)⟩, ⟨areaIndex (2,3,4),true,(357463/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(369519/1000000)⟩, ⟨areaIndex (1,4,5),true,(4439/10000)⟩, ⟨areaIndex (0,3,7),true,(338163/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[462, 21, 11, 52, 497, 10, 473],⟨areaIndex (4,5,7),true,(227769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[463, 33, 500, 16, 511, 461],⟨areaIndex (0,2,8),false,(78457/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[463, 486, 27, 54, 15, 52, 478],⟨areaIndex (2,7,8),true,(63343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[464, 487, 28, 55, 15, 492, 41],⟨areaIndex (2,7,9),true,(172337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[20, 57, 28, 56, 50, 38, 34],⟨areaIndex (2,3,7),true,(235243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[465, 35, 504, 18, 34, 50],⟨areaIndex (3,5,8),true,(97633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 3, 30, 25, 504, 484, 473],⟨areaIndex (3,7,9),true,(65271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[24, 475, 31, 506, 54, 28],⟨areaIndex (1,3,8),true,(163663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[25, 476, 32, 507, 54, 3],⟨areaIndex (2,3,8),true,(85921/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 480, 485, 0, 500, 30, 493],⟨areaIndex (1,7,8),true,(11179/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[447, 16, 484, 5, 520, 57, 518],⟨areaIndex (0,1,7),true,(156401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 10, 485, 39, 11, 13],⟨areaIndex (3,4,7),false,(206357/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(206357/500000)⟩, ⟨areaIndex (0,1,7),true,(156401/1000000)⟩, ⟨areaIndex (1,7,8),true,(11179/100000)⟩,
   ⟨areaIndex (2,3,8),true,(85921/500000)⟩, ⟨areaIndex (1,3,8),true,(163663/1000000)⟩, ⟨areaIndex (3,7,9),true,(65271/500000)⟩,
   ⟨areaIndex (3,5,8),true,(97633/1000000)⟩, ⟨areaIndex (2,3,7),true,(235243/1000000)⟩, ⟨areaIndex (2,7,9),true,(172337/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(63343/500000)⟩, ⟨areaIndex (0,2,8),false,(78457/125000)⟩, ⟨areaIndex (4,5,7),true,(227769/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[0, 478, 480, 483, 46, 47, 503],⟨areaIndex (1,2,8),true,(5043/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 479, 481, 484, 46, 22, 33],⟨areaIndex (1,8,9),true,(44427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 480, 482, 485, 492, 52, 10],⟨areaIndex (2,8,9),true,(5307/31250)⟩⟩, .regular ⟨.polynomial 20,[5, 483],⟨areaIndex (0,1,3),true,(17791/25000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 484],⟨areaIndex (0,2,3),true,(90817/125000)⟩⟩, .regular ⟨.polynomial 23,[14, 485],⟨areaIndex (2,3,5),true,(90817/125000)⟩⟩,
   .regular ⟨.polynomial 0,[480, 7, 39],⟨areaIndex (0,3,7),false,(65011/125000)⟩⟩, .regular ⟨.polynomial 0,[481, 8, 30],⟨areaIndex (1,3,7),false,(77183/200000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 47, 491],⟨areaIndex (1,3,4),true,(22313/62500)⟩⟩, .regular ⟨.polynomial 25,[48, 7, 485],⟨areaIndex (1,4,9),true,(371053/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 498, 493],⟨areaIndex (2,3,4),true,(178921/500000)⟩⟩, .regular ⟨.polynomial 27,[51, 497, 22],⟨areaIndex (2,4,5),true,(454107/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(454107/1000000)⟩, ⟨areaIndex (2,3,4),true,(178921/500000)⟩, ⟨areaIndex (1,4,9),true,(371053/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(22313/62500)⟩, ⟨areaIndex (1,3,7),false,(77183/200000)⟩, ⟨areaIndex (0,3,7),false,(65011/125000)⟩,
   ⟨areaIndex (2,3,5),true,(90817/125000)⟩, ⟨areaIndex (0,2,3),true,(90817/125000)⟩, ⟨areaIndex (0,1,3),true,(17791/25000)⟩,
   ⟨areaIndex (2,8,9),true,(5307/31250)⟩, ⟨areaIndex (1,8,9),true,(44427/250000)⟩, ⟨areaIndex (1,2,8),true,(5043/50000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 28,[500, 9, 488],⟨areaIndex (2,4,9),true,(22239/62500)⟩⟩, .regular ⟨.polynomial 29,[499, 21, 43],⟨areaIndex (2,5,9),true,(188257/500000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 494, 49],⟨areaIndex (3,5,7),true,(43353/125000)⟩⟩, .regular ⟨.polynomial 60,[61, 511, 518, 6, 7],⟨areaIndex (1,2,4),true,(28119/250000)⟩⟩,
   .regular ⟨.polynomial 3,[538, 506, 11, 517, 486],⟨areaIndex (1,2,3),true,(54911/500000)⟩⟩, .regular ⟨.polynomial 5,[13, 507, 527, 0, 489],⟨areaIndex (1,3,9),true,(53833/500000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 498, 529, 51, 11],⟨areaIndex (1,3,8),true,(163729/1000000)⟩⟩, .regular ⟨.polynomial 54,[60, 22, 530, 13, 491],⟨areaIndex (3,5,8),true,(24439/250000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 500, 531, 27, 13],⟨areaIndex (2,3,8),true,(171981/1000000)⟩⟩, .regular ⟨.polynomial 33,[538, 506, 530, 15, 34],⟨areaIndex (0,3,5),true,(59309/500000)⟩⟩,
   .regular ⟨.polynomial 61,[6, 45, 518, 17, 525, 38, 496],⟨areaIndex (2,4,7),true,(16803/125000)⟩⟩, .regular ⟨.polynomial 62,[7, 534, 511, 19, 22, 39, 495],⟨areaIndex (1,4,8),true,(1572/15625)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(1572/15625)⟩, ⟨areaIndex (2,4,7),true,(16803/125000)⟩, ⟨areaIndex (0,3,5),true,(59309/500000)⟩,
   ⟨areaIndex (2,3,8),true,(171981/1000000)⟩, ⟨areaIndex (3,5,8),true,(24439/250000)⟩, ⟨areaIndex (1,3,8),true,(163729/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(53833/500000)⟩, ⟨areaIndex (1,2,3),true,(54911/500000)⟩, ⟨areaIndex (1,2,4),true,(28119/250000)⟩,
   ⟨areaIndex (3,5,7),true,(43353/125000)⟩, ⟨areaIndex (2,5,9),true,(188257/500000)⟩, ⟨areaIndex (2,4,9),true,(22239/62500)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 55,[39, 47, 510, 20, 527, 2, 496],⟨areaIndex (1,5,7),true,(127123/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 533, 510, 56, 13, 48, 474],⟨areaIndex (0,4,7),true,(216291/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[49, 514, 506, 52, 537, 3, 38],⟨areaIndex (0,7,8),true,(155559/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 515, 507, 15, 7, 4, 39],⟨areaIndex (5,7,8),true,(159519/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[508, 15, 507, 5, 33, 516, 40],⟨areaIndex (7,8,9),true,(105099/1000000)⟩⟩, .regular ⟨.polynomial 38,[20, 515, 513, 44, 525, 23, 42],⟨areaIndex (1,3,7),true,(51119/250000)⟩⟩,
   .regular ⟨.polynomial 39,[526, 16, 47, 45, 20, 516, 43],⟨areaIndex (1,7,9),true,(78829/500000)⟩⟩, .regular ⟨.polynomial 40,[27, 517, 9, 534, 551, 38, 500],⟨areaIndex (0,2,7),true,(100511/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[26, 537, 10, 40, 549, 37, 504],⟨areaIndex (5,7,9),true,(55683/500000)⟩⟩, .regular ⟨.polynomial 42,[507, 34, 3],⟨areaIndex (0,3,7),false,(259801/500000)⟩⟩,
   .regular ⟨.polynomial 50,[508, 545, 15],⟨areaIndex (0,1,8),false,(499/800)⟩⟩, .regular ⟨.polynomial 51,[3, 9, 12],⟨areaIndex (0,2,4),true,(225613/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(225613/500000)⟩, ⟨areaIndex (0,1,8),false,(499/800)⟩, ⟨areaIndex (0,3,7),false,(259801/500000)⟩,
   ⟨areaIndex (5,7,9),true,(55683/500000)⟩, ⟨areaIndex (0,2,7),true,(100511/1000000)⟩, ⟨areaIndex (1,7,9),true,(78829/500000)⟩,
   ⟨areaIndex (1,3,7),true,(51119/250000)⟩, ⟨areaIndex (7,8,9),true,(105099/1000000)⟩, ⟨areaIndex (5,7,8),true,(159519/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(155559/1000000)⟩, ⟨areaIndex (0,4,7),true,(216291/1000000)⟩, ⟨areaIndex (1,5,7),true,(127123/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 14,[4, 9, 45],⟨areaIndex (0,2,8),true,(95689/250000)⟩⟩, .regular ⟨.polynomial 45,[5, 542, 45],⟨areaIndex (0,2,9),true,(45731/125000)⟩⟩,
   .regular ⟨.polynomial 46,[549, 11, 518],⟨areaIndex (0,3,7),true,(341559/1000000)⟩⟩, .regular ⟨.polynomial 57,[535, 14, 50],⟨areaIndex (1,4,5),true,(111973/250000)⟩⟩,
   .regular ⟨.polynomial 52,[16, 38, 516],⟨areaIndex (1,4,9),true,(92829/250000)⟩⟩, .regular ⟨.polynomial 15,[20, 529, 524],⟨areaIndex (2,3,4),true,(357981/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 528, 53],⟨areaIndex (2,4,5),true,(455193/1000000)⟩⟩, .regular ⟨.polynomial 47,[23, 523, 15],⟨areaIndex (3,5,7),true,(14011/40000)⟩⟩,
   .regular ⟨.polynomial 58,[522, 520, 15],⟨areaIndex (4,7,9),true,(291099/1000000)⟩⟩, .support 59 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [529, 11] ⟨areaIndex (0,3,4),true,(13729/100000)⟩,
   .regular ⟨.polynomial 17,[29],⟨areaIndex (1,2,5),true,(54911/500000)⟩⟩, .regular ⟨.polynomial 18,[41],⟨areaIndex (3,4,5),false,(34183/125000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(34183/125000)⟩, ⟨areaIndex (1,2,5),true,(54911/500000)⟩, ⟨areaIndex (0,3,4),true,(13729/100000)⟩,
   ⟨areaIndex (4,7,9),true,(291099/1000000)⟩, ⟨areaIndex (3,5,7),true,(14011/40000)⟩, ⟨areaIndex (2,4,5),true,(455193/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(357981/1000000)⟩, ⟨areaIndex (1,4,9),true,(92829/250000)⟩, ⟨areaIndex (1,4,5),true,(111973/250000)⟩,
   ⟨areaIndex (0,3,7),true,(341559/1000000)⟩, ⟨areaIndex (0,2,9),true,(45731/125000)⟩, ⟨areaIndex (0,2,8),true,(95689/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(642019/1000000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (2,3,4),false,(544807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[524, 20, 11, 51, 559, 10, 535],⟨areaIndex (4,5,7),true,(230671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[524, 547, 25, 52, 14, 50, 539],⟨areaIndex (2,7,8),true,(25463/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[525, 548, 26, 53, 14, 553, 39],⟨areaIndex (2,7,9),true,(86317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[18, 55, 26, 54, 48, 36, 32],⟨areaIndex (2,3,7),true,(7373/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[526, 33, 565, 17, 32, 48],⟨areaIndex (3,5,8),true,(97819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[21, 535, 28, 566, 51, 25],⟨areaIndex (1,3,8),true,(163969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[22, 536, 29, 567, 51, 2],⟨areaIndex (2,3,8),true,(86133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 540, 545, 0, 560, 27, 553],⟨areaIndex (1,7,8),true,(112029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[507, 14, 544, 4, 580, 54, 578],⟨areaIndex (0,1,7),true,(9777/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 8, 545, 36, 9, 11],⟨areaIndex (3,4,7),false,(102269/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(102269/250000)⟩, ⟨areaIndex (0,1,7),true,(9777/62500)⟩, ⟨areaIndex (1,7,8),true,(112029/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(86133/500000)⟩, ⟨areaIndex (1,3,8),true,(163969/1000000)⟩, ⟨areaIndex (3,5,8),true,(97819/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(7373/31250)⟩, ⟨areaIndex (2,7,9),true,(86317/500000)⟩, ⟨areaIndex (2,7,8),true,(25463/200000)⟩,
   ⟨areaIndex (4,5,7),true,(230671/1000000)⟩, ⟨areaIndex (2,3,4),false,(544807/1000000)⟩, ⟨areaIndex (2,4,5),false,(642019/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[0, 538, 540, 543, 43, 44, 563],⟨areaIndex (1,2,8),true,(25313/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 539, 541, 544, 43, 20, 30],⟨areaIndex (1,8,9),true,(178969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 540, 542, 545, 552, 49, 9],⟨areaIndex (2,8,9),true,(85427/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 543],⟨areaIndex (0,1,3),true,(711879/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 544],⟨areaIndex (0,2,3),true,(145433/200000)⟩⟩, .regular ⟨.polynomial 23,[13, 545],⟨areaIndex (2,3,5),true,(145433/200000)⟩⟩,
   .regular ⟨.polynomial 0,[540, 7, 36],⟨areaIndex (0,3,7),false,(519571/1000000)⟩⟩, .regular ⟨.polynomial 0,[541, 8, 28],⟨areaIndex (1,3,7),false,(47811/125000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 44, 551],⟨areaIndex (1,3,4),true,(357577/1000000)⟩⟩, .regular ⟨.polynomial 25,[45, 7, 545],⟨areaIndex (1,4,9),true,(372577/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 558, 553],⟨areaIndex (2,3,4),true,(179133/500000)⟩⟩, .regular ⟨.polynomial 27,[48, 557, 20],⟨areaIndex (2,4,5),true,(91619/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(91619/200000)⟩, ⟨areaIndex (2,3,4),true,(179133/500000)⟩, ⟨areaIndex (1,4,9),true,(372577/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(357577/1000000)⟩, ⟨areaIndex (1,3,7),false,(47811/125000)⟩, ⟨areaIndex (0,3,7),false,(519571/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(145433/200000)⟩, ⟨areaIndex (0,2,3),true,(145433/200000)⟩, ⟨areaIndex (0,1,3),true,(711879/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(85427/500000)⟩, ⟨areaIndex (1,8,9),true,(178969/1000000)⟩, ⟨areaIndex (1,2,8),true,(25313/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 28,[560, 9, 548],⟨areaIndex (2,4,9),true,(178427/500000)⟩⟩, .regular ⟨.polynomial 29,[559, 20, 40],⟨areaIndex (2,5,9),true,(377/1000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 554, 46],⟨areaIndex (3,5,7),true,(175169/500000)⟩⟩, .regular ⟨.polynomial 60,[58, 571, 578, 6, 7],⟨areaIndex (1,2,4),true,(22729/200000)⟩⟩,
   .regular ⟨.polynomial 3,[598, 566, 11, 577, 546],⟨areaIndex (1,2,3),true,(54953/500000)⟩⟩, .regular ⟨.polynomial 5,[13, 567, 587, 0, 549],⟨areaIndex (1,3,9),true,(107717/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 558, 589, 48, 11],⟨areaIndex (1,3,8),true,(164021/1000000)⟩⟩, .regular ⟨.polynomial 54,[57, 22, 590, 13, 551],⟨areaIndex (3,5,8),true,(48961/500000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 560, 591, 26, 13],⟨areaIndex (2,3,8),true,(172389/1000000)⟩⟩, .regular ⟨.polynomial 33,[598, 566, 590, 15, 32],⟨areaIndex (0,3,5),true,(23761/200000)⟩⟩,
   .regular ⟨.polynomial 61,[6, 43, 578, 17, 585, 36, 556],⟨areaIndex (2,4,7),true,(135393/1000000)⟩⟩, .regular ⟨.polynomial 62,[7, 594, 571, 19, 22, 37, 555],⟨areaIndex (1,4,8),true,(100829/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(100829/1000000)⟩, ⟨areaIndex (2,4,7),true,(135393/1000000)⟩, ⟨areaIndex (0,3,5),true,(23761/200000)⟩,
   ⟨areaIndex (2,3,8),true,(172389/1000000)⟩, ⟨areaIndex (3,5,8),true,(48961/500000)⟩, ⟨areaIndex (1,3,8),true,(164021/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(107717/1000000)⟩, ⟨areaIndex (1,2,3),true,(54953/500000)⟩, ⟨areaIndex (1,2,4),true,(22729/200000)⟩,
   ⟨areaIndex (3,5,7),true,(175169/500000)⟩, ⟨areaIndex (2,5,9),true,(377/1000)⟩, ⟨areaIndex (2,4,9),true,(178427/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 55,[37, 45, 570, 20, 587, 2, 556],⟨areaIndex (1,5,7),true,(127617/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 593, 570, 53, 13, 46, 534],⟨areaIndex (0,4,7),true,(4391/20000)⟩⟩,
   .regular ⟨.polynomial 36,[47, 574, 566, 50, 597, 3, 36],⟨areaIndex (0,7,8),true,(79221/500000)⟩⟩, .regular ⟨.polynomial 37,[12, 575, 567, 15, 7, 4, 37],⟨areaIndex (5,7,8),true,(5073/31250)⟩⟩,
   .regular ⟨.polynomial 38,[19, 574, 572, 41, 584, 22, 39],⟨areaIndex (1,3,7),true,(40971/200000)⟩⟩, .regular ⟨.polynomial 39,[585, 15, 44, 42, 19, 575, 40],⟨areaIndex (1,7,9),true,(79187/500000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 576, 8, 593, 610, 36, 559],⟨areaIndex (0,2,7),true,(12577/125000)⟩⟩, .regular ⟨.polynomial 50,[565, 602, 12],⟨areaIndex (0,1,8),false,(311729/500000)⟩⟩,
   .regular ⟨.polynomial 63,[33, 6, 588],⟨areaIndex (0,1,4),true,(234491/500000)⟩⟩, .regular ⟨.polynomial 43,[34, 6, 35],⟨areaIndex (0,1,8),true,(426903/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[605, 7, 574],⟨areaIndex (0,3,7),true,(172221/500000)⟩⟩, .regular ⟨.polynomial 57,[591, 10, 44],⟨areaIndex (1,4,5),true,(56411/125000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(56411/125000)⟩, ⟨areaIndex (0,3,7),true,(172221/500000)⟩, ⟨areaIndex (0,1,8),true,(426903/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(234491/500000)⟩, ⟨areaIndex (0,1,8),false,(311729/500000)⟩, ⟨areaIndex (0,2,7),true,(12577/125000)⟩,
   ⟨areaIndex (1,7,9),true,(79187/500000)⟩, ⟨areaIndex (1,3,7),true,(40971/200000)⟩, ⟨areaIndex (5,7,8),true,(5073/31250)⟩,
   ⟨areaIndex (0,7,8),true,(79221/500000)⟩, ⟨areaIndex (0,4,7),true,(4391/20000)⟩, ⟨areaIndex (1,5,7),true,(127617/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 52,[12, 34, 572],⟨areaIndex (1,4,9),true,(186399/500000)⟩⟩, .regular ⟨.polynomial 15,[16, 585, 580],⟨areaIndex (2,3,4),true,(358389/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 584, 47],⟨areaIndex (2,4,5),true,(57383/125000)⟩⟩, .regular ⟨.polynomial 47,[19, 579, 11],⟨areaIndex (3,5,7),true,(176629/500000)⟩⟩,
   .regular ⟨.polynomial 18,[34],⟨areaIndex (3,4,5),false,(54567/200000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (2,4,5),false,(641611/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(67617/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[11, 45, 16, 44, 38, 26, 22],⟨areaIndex (2,3,7),true,(118249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[576, 0, 9, 13, 613, 5, 589],⟨areaIndex (4,5,7),true,(233209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[554, 5, 591, 1, 627, 41, 625],⟨areaIndex (0,1,7),true,(156457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[4, 1, 592, 23, 3, 5],⟨areaIndex (3,4,7),false,(202977/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 2, 593, 24, 5],⟨areaIndex (4,5,7),false,(206609/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(206609/500000)⟩, ⟨areaIndex (3,4,7),false,(202977/500000)⟩, ⟨areaIndex (0,1,7),true,(156457/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(233209/1000000)⟩, ⟨areaIndex (2,3,7),true,(118249/500000)⟩, ⟨areaIndex (2,3,4),false,(67617/125000)⟩,
   ⟨areaIndex (2,4,5),false,(641611/1000000)⟩, ⟨areaIndex (3,4,5),false,(54567/200000)⟩, ⟨areaIndex (3,5,7),true,(176629/500000)⟩,
   ⟨areaIndex (2,4,5),true,(57383/125000)⟩, ⟨areaIndex (2,3,4),true,(358389/1000000)⟩, ⟨areaIndex (1,4,9),true,(186399/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[1, 586, 588, 591, 31, 32, 611],⟨areaIndex (1,2,8),true,(50801/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 587, 589, 592, 31, 12, 19],⟨areaIndex (1,8,9),true,(180049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[3, 588, 590, 593, 9, 2],⟨areaIndex (4,5,8),false,(143197/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(143197/500000)⟩, ⟨areaIndex (1,8,9),true,(180049/1000000)⟩, ⟨areaIndex (1,2,8),true,(50801/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(711879/1000000)⟩, ⟨areaIndex (0,1,4),true,(234491/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(156457/1000000)⟩, ⟨areaIndex (0,1,8),true,(426903/1000000)⟩, ⟨areaIndex (0,2,3),true,(145433/200000)⟩,
   ⟨areaIndex (0,3,7),true,(172221/500000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(50801/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(40971/200000)⟩, ⟨areaIndex (1,4,5),true,(56411/125000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(127617/1000000)⟩, ⟨areaIndex (1,8,9),true,(180049/1000000)⟩, ⟨areaIndex (2,3,4),true,(358389/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(118249/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(641611/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(178427/500000)⟩, ⟨areaIndex (4,5,8),false,(143197/500000)⟩]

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
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hsub : exported.all (state48.contains) = true := by decide +kernel
  intro e he
  exact hb49 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmppStage0
