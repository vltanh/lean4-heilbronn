module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((248153/1000000),(7689/10000)), ((24739/200000),(201211/500000)), ((473677/1000000),(440709/500000)), ((61851/100000),(907/1000)), ((24739/200000),(873727/1000000)), ((618231/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((78427/500000),(322127/500000)), ((171821/1000000),(64559/100000)), ((419827/1000000),(440709/500000)), ((185531/1000000),(678137/1000000)), ((647433/1000000),(1)), ((122733/1000000),(575659/1000000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(798999428143/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(412777760241/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(955948039/1000000000)⟩,
   ⟨areaIndex (1,3,5),false,(197699273/200000000)⟩, ⟨areaIndex (1,2,3),false,(687254761/1000000000)⟩, ⟨areaIndex (0,3,9),false,(784267/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(677366182843/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(634729954649/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(4453119129/5000000000)⟩,
   ⟨areaIndex (0,1,8),false,(133299074183/200000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(123653102181/200000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(58792861823/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (798999428143/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (412777760241/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955948039/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197699273/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (687254761/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (784267/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (677366182843/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (634729954649/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (4453119129/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (133299074183/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (123653102181/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (58792861823/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 7 9 0 2 3 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,2,7,9)

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (1,2,3,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def terms10 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation13 : Relation := .fan (0,1,8) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (0,1,9) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (0,2,9) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (1,2,3) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,5,9) 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 3 0 1 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 1 3 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 9 0 1 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,1,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   clause10_holds S hs,
   clause11_holds S hs,
   clause12_holds S hs,
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 38, 22],⟨areaIndex (0,3,7),false,(16207/31250)⟩⟩, .regular ⟨.polynomial 1,[9, 38, 22],⟨areaIndex (0,3,8),false,(16207/31250)⟩⟩,
   .regular ⟨.polynomial 2,[42, 21, 41, 24, 4],⟨areaIndex (0,2,7),true,(47329/500000)⟩⟩, .regular ⟨.polynomial 3,[47, 24, 43, 31, 7],⟨areaIndex (0,3,8),true,(33423/250000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 25, 32, 27, 8],⟨areaIndex (3,5,8),true,(177577/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 19, 38, 27, 4],⟨areaIndex (2,7,9),true,(12619/125000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 27, 43, 34, 4],⟨areaIndex (1,2,8),true,(5003/50000)⟩⟩, .regular ⟨.polynomial 7,[30, 40, 43, 1, 46, 21, 15],⟨areaIndex (5,7,9),true,(112143/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 41, 2],⟨areaIndex (0,2,9),true,(28861/100000)⟩⟩, .regular ⟨.polynomial 9,[2, 37, 30],⟨areaIndex (1,2,3),true,(14303/50000)⟩⟩,
   .regular ⟨.polynomial 10,[0],⟨areaIndex (1,2,5),true,(14303/50000)⟩⟩, .regular ⟨.polynomial 11,[27],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(14303/50000)⟩, ⟨areaIndex (1,2,3),true,(14303/50000)⟩,
   ⟨areaIndex (0,2,9),true,(28861/100000)⟩, ⟨areaIndex (5,7,9),true,(112143/1000000)⟩, ⟨areaIndex (1,2,8),true,(5003/50000)⟩,
   ⟨areaIndex (2,7,9),true,(12619/125000)⟩, ⟨areaIndex (3,5,8),true,(177577/1000000)⟩, ⟨areaIndex (0,3,8),true,(33423/250000)⟩,
   ⟨areaIndex (0,2,7),true,(47329/500000)⟩, ⟨areaIndex (0,3,8),false,(16207/31250)⟩, ⟨areaIndex (0,3,7),false,(16207/31250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[36],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[22, 39, 47, 55, 4, 44, 30],⟨areaIndex (2,7,9),true,(60147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[21, 32, 48, 11, 50, 37, 9],⟨areaIndex (3,5,7),true,(19367/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[21, 1, 48, 12, 20, 16],⟨areaIndex (3,7,9),false,(623667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[21, 29, 48, 12, 61, 6, 47],⟨areaIndex (1,2,8),true,(115893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[21, 38, 45, 0, 6, 5],⟨areaIndex (2,5,8),false,(311409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[6, 3, 37, 40, 58, 57],⟨areaIndex (0,2,7),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[7, 4, 38, 41, 9, 8],⟨areaIndex (1,2,7),true,(4693/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[2, 32, 38, 39, 65, 63, 61],⟨areaIndex (0,1,7),true,(120773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[5, 32, 34, 36, 11, 1, 52],⟨areaIndex (1,2,8),true,(15677/125000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 56, 48],⟨areaIndex (0,1,8),true,(306773/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 56, 48],⟨areaIndex (0,1,9),true,(306773/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(306773/1000000)⟩, ⟨areaIndex (0,1,8),true,(306773/1000000)⟩, ⟨areaIndex (1,2,8),true,(15677/125000)⟩,
   ⟨areaIndex (0,1,7),true,(120773/1000000)⟩, ⟨areaIndex (1,2,7),true,(4693/40000)⟩, ⟨areaIndex (0,2,7),true,(99767/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(311409/500000)⟩, ⟨areaIndex (1,2,8),true,(115893/1000000)⟩, ⟨areaIndex (3,7,9),false,(623667/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(19367/100000)⟩, ⟨areaIndex (2,7,9),true,(60147/500000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 15,[5, 57, 10],⟨areaIndex (0,2,9),true,(313061/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 53, 46],⟨areaIndex (1,2,3),true,(38927/125000)⟩⟩,
   .regular ⟨.polynomial 17,[45, 12, 18],⟨areaIndex (2,5,9),true,(325437/1000000)⟩⟩, .regular ⟨.polynomial 18,[66, 43, 62, 50, 14],⟨areaIndex (0,3,5),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 48, 60, 2, 4, 49, 36],⟨areaIndex (1,8,9),true,(19317/200000)⟩⟩, .regular ⟨.polynomial 20,[58, 2, 43, 18, 56, 48, 17],⟨areaIndex (1,7,9),true,(14997/100000)⟩⟩,
   .regular ⟨.polynomial 21,[60, 63, 2, 0, 73, 44, 40],⟨areaIndex (5,7,9),true,(4787/40000)⟩⟩, .regular ⟨.polynomial 22,[59, 2, 44],⟨areaIndex (1,3,9),true,(56517/200000)⟩⟩,
   .regular ⟨.polynomial 10,[6],⟨areaIndex (1,2,5),true,(38927/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[42, 59, 67, 12, 8, 64, 50],⟨areaIndex (2,7,9),true,(61853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[41, 52, 68, 15, 6, 57, 29],⟨areaIndex (3,5,7),true,(200279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[41, 1, 68, 16, 40, 36],⟨areaIndex (3,7,9),false,(617751/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(617751/1000000)⟩, ⟨areaIndex (3,5,7),true,(200279/1000000)⟩, ⟨areaIndex (2,7,9),true,(61853/500000)⟩,
   ⟨areaIndex (1,2,5),true,(38927/125000)⟩, ⟨areaIndex (1,3,9),true,(56517/200000)⟩, ⟨areaIndex (5,7,9),true,(4787/40000)⟩,
   ⟨areaIndex (1,7,9),true,(14997/100000)⟩, ⟨areaIndex (1,8,9),true,(19317/200000)⟩, ⟨areaIndex (0,3,5),true,(101513/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(325437/1000000)⟩, ⟨areaIndex (1,2,3),true,(38927/125000)⟩, ⟨areaIndex (0,2,9),true,(313061/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[40, 57, 64, 14, 3, 24],⟨areaIndex (2,5,8),false,(619387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[25, 2, 56, 59, 11, 4],⟨areaIndex (1,2,7),true,(5109/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 50, 56, 57, 83, 81, 15],⟨areaIndex (0,1,7),true,(125097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[3, 50, 52, 54, 13, 1, 70],⟨areaIndex (1,2,8),true,(131109/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 74, 66],⟨areaIndex (0,1,8),true,(311097/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 74, 11],⟨areaIndex (0,1,9),true,(368067/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 75, 8],⟨areaIndex (0,2,9),true,(316473/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 71, 64],⟨areaIndex (1,2,3),true,(317109/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[63, 10, 13],⟨areaIndex (2,5,9),true,(336381/1000000)⟩⟩, .regular ⟨.polynomial 23,[88, 68, 17, 12, 48],⟨areaIndex (0,2,5),true,(97273/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 62, 81, 69, 33],⟨areaIndex (0,3,5),true,(6379/62500)⟩⟩, .regular ⟨.polynomial 19,[6, 67, 79, 3, 5, 68, 55],⟨areaIndex (1,8,9),true,(3251/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(3251/31250)⟩, ⟨areaIndex (0,3,5),true,(6379/62500)⟩, ⟨areaIndex (0,2,5),true,(97273/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(336381/1000000)⟩, ⟨areaIndex (1,2,3),true,(317109/1000000)⟩, ⟨areaIndex (0,2,9),true,(316473/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(368067/1000000)⟩, ⟨areaIndex (0,1,8),true,(311097/1000000)⟩, ⟨areaIndex (1,2,8),true,(131109/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(125097/1000000)⟩, ⟨areaIndex (1,2,7),true,(5109/40000)⟩, ⟨areaIndex (2,5,8),false,(619387/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 20,[77, 3, 62, 15, 16, 67, 36],⟨areaIndex (1,7,9),true,(7963/50000)⟩⟩, .regular ⟨.polynomial 21,[79, 82, 2, 0, 92, 63, 59],⟨areaIndex (5,7,9),true,(60463/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 83, 1],⟨areaIndex (0,1,9),true,(377357/1000000)⟩⟩, .regular ⟨.polynomial 22,[79, 3, 64],⟨areaIndex (1,3,9),true,(18127/62500)⟩⟩,
   .regular ⟨.polynomial 10,[8],⟨areaIndex (1,2,5),true,(317109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[62, 79, 87, 14, 10, 84, 70],⟨areaIndex (2,7,9),true,(62091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[61, 72, 88, 35, 7, 77, 49],⟨areaIndex (3,5,7),true,(200663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[43, 0, 74, 77, 95, 9],⟨areaIndex (0,2,7),true,(101081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[44, 1, 75, 78, 12, 3],⟨areaIndex (1,2,7),true,(6503/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[57, 7, 3, 76, 102, 100, 6],⟨areaIndex (0,1,7),true,(126097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[22, 69, 71, 73, 14, 1, 89],⟨areaIndex (1,2,8),true,(132317/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 93, 85],⟨areaIndex (0,1,8),true,(312097/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(312097/1000000)⟩, ⟨areaIndex (1,2,8),true,(132317/1000000)⟩, ⟨areaIndex (0,1,7),true,(126097/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(6503/50000)⟩, ⟨areaIndex (0,2,7),true,(101081/1000000)⟩, ⟨areaIndex (3,5,7),true,(200663/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(62091/500000)⟩, ⟨areaIndex (1,2,5),true,(317109/1000000)⟩, ⟨areaIndex (1,3,9),true,(18127/62500)⟩,
   ⟨areaIndex (0,1,9),true,(377357/1000000)⟩, ⟨areaIndex (5,7,9),true,(60463/500000)⟩, ⟨areaIndex (1,7,9),true,(7963/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[2, 93, 11],⟨areaIndex (0,1,9),true,(378357/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 94, 7],⟨areaIndex (0,2,9),true,(318263/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 90, 83],⟨areaIndex (1,2,3),true,(318317/1000000)⟩⟩, .regular ⟨.polynomial 17,[82, 9, 13],⟨areaIndex (2,5,9),true,(84527/250000)⟩⟩,
   .regular ⟨.polynomial 23,[107, 87, 17, 11, 67],⟨areaIndex (0,2,5),true,(19607/200000)⟩⟩, .regular ⟨.polynomial 18,[0, 81, 100, 88, 52],⟨areaIndex (0,3,5),true,(51081/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 86, 98, 3, 5, 87, 74],⟨areaIndex (1,8,9),true,(105337/1000000)⟩⟩, .regular ⟨.polynomial 20,[96, 3, 81, 14, 15, 86, 55],⟨areaIndex (1,7,9),true,(161951/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[98, 101, 2, 0, 111, 82, 78],⟨areaIndex (5,7,9),true,(60639/500000)⟩⟩, .regular ⟨.polynomial 24,[11, 102, 1],⟨areaIndex (0,1,9),true,(47631/125000)⟩⟩,
   .regular ⟨.polynomial 22,[98, 3, 83],⟨areaIndex (1,3,9),true,(291337/1000000)⟩⟩, .regular ⟨.polynomial 10,[8],⟨areaIndex (1,2,5),true,(318317/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(318317/1000000)⟩, ⟨areaIndex (1,3,9),true,(291337/1000000)⟩, ⟨areaIndex (0,1,9),true,(47631/125000)⟩,
   ⟨areaIndex (5,7,9),true,(60639/500000)⟩, ⟨areaIndex (1,7,9),true,(161951/1000000)⟩, ⟨areaIndex (1,8,9),true,(105337/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(51081/500000)⟩, ⟨areaIndex (0,2,5),true,(19607/200000)⟩, ⟨areaIndex (2,5,9),true,(84527/250000)⟩,
   ⟨areaIndex (1,2,3),true,(318317/1000000)⟩, ⟨areaIndex (0,2,9),true,(318263/1000000)⟩, ⟨areaIndex (0,1,9),true,(378357/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[81, 98, 106, 14, 10, 103, 89],⟨areaIndex (2,7,9),true,(7777/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[80, 91, 107, 17, 7, 96, 68],⟨areaIndex (3,5,7),true,(200887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[80, 1, 107, 18, 79, 75],⟨areaIndex (3,7,9),false,(61623/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[63, 1, 94, 97, 115, 10],⟨areaIndex (0,2,7),true,(25329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[64, 2, 95, 98, 13, 4],⟨areaIndex (1,2,7),true,(26111/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[77, 8, 4, 96, 122, 120, 7],⟨areaIndex (0,1,7),true,(126527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[3, 89, 91, 93, 15, 1, 109],⟨areaIndex (1,2,8),true,(2073/15625)⟩⟩, .regular ⟨.polynomial 13,[1, 113, 105],⟨areaIndex (0,1,8),true,(312527/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 113, 12],⟨areaIndex (0,1,9),true,(190739/500000)⟩⟩, .regular ⟨.polynomial 15,[5, 114, 8],⟨areaIndex (0,2,9),true,(79687/250000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 110, 103],⟨areaIndex (1,2,3),true,(19917/62500)⟩⟩, .regular ⟨.polynomial 17,[102, 10, 14],⟨areaIndex (2,5,9),true,(33871/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(33871/100000)⟩, ⟨areaIndex (1,2,3),true,(19917/62500)⟩, ⟨areaIndex (0,2,9),true,(79687/250000)⟩,
   ⟨areaIndex (0,1,9),true,(190739/500000)⟩, ⟨areaIndex (0,1,8),true,(312527/1000000)⟩, ⟨areaIndex (1,2,8),true,(2073/15625)⟩,
   ⟨areaIndex (0,1,7),true,(126527/1000000)⟩, ⟨areaIndex (1,2,7),true,(26111/200000)⟩, ⟨areaIndex (0,2,7),true,(25329/250000)⟩,
   ⟨areaIndex (3,7,9),false,(61623/100000)⟩, ⟨areaIndex (3,5,7),true,(200887/1000000)⟩, ⟨areaIndex (2,7,9),true,(7777/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[127, 107, 18, 12, 87],⟨areaIndex (0,2,5),true,(98191/1000000)⟩⟩, .regular ⟨.polynomial 18,[0, 101, 120, 108, 72],⟨areaIndex (0,3,5),true,(51091/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 106, 118, 3, 5, 107, 94],⟨areaIndex (1,8,9),true,(6609/62500)⟩⟩, .regular ⟨.polynomial 20,[116, 3, 101, 15, 16, 106, 75],⟨areaIndex (1,7,9),true,(162519/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[118, 121, 2, 0, 131, 102, 98],⟨areaIndex (5,7,9),true,(15169/125000)⟩⟩, .regular ⟨.polynomial 24,[11, 122, 1],⟨areaIndex (0,1,9),true,(191023/500000)⟩⟩,
   .regular ⟨.polynomial 22,[118, 3, 103],⟨areaIndex (1,3,9),true,(9117/31250)⟩⟩, .regular ⟨.polynomial 10,[8],⟨areaIndex (1,2,5),true,(19917/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[101, 118, 126, 14, 10, 123, 109],⟨areaIndex (2,7,9),true,(124499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[100, 111, 127, 17, 7, 116, 88],⟨areaIndex (3,5,7),true,(200929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[100, 1, 127, 18, 99, 95],⟨areaIndex (3,7,9),false,(307979/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[83, 1, 114, 117, 135, 10],⟨areaIndex (0,2,7),true,(25341/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(25341/250000)⟩, ⟨areaIndex (3,7,9),false,(307979/500000)⟩, ⟨areaIndex (3,5,7),true,(200929/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(124499/1000000)⟩, ⟨areaIndex (1,2,5),true,(19917/62500)⟩, ⟨areaIndex (1,3,9),true,(9117/31250)⟩,
   ⟨areaIndex (0,1,9),true,(191023/500000)⟩, ⟨areaIndex (5,7,9),true,(15169/125000)⟩, ⟨areaIndex (1,7,9),true,(162519/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(6609/62500)⟩, ⟨areaIndex (0,3,5),true,(51091/500000)⟩, ⟨areaIndex (0,2,5),true,(98191/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[84, 2, 115, 118, 13, 4],⟨areaIndex (1,2,7),true,(130701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[97, 8, 4, 116, 142, 140, 7],⟨areaIndex (0,1,7),true,(126643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[3, 109, 111, 113, 15, 1, 129],⟨areaIndex (1,2,8),true,(26553/200000)⟩⟩, .regular ⟨.polynomial 13,[1, 133, 125],⟨areaIndex (0,1,8),true,(312643/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 133, 12],⟨areaIndex (0,1,9),true,(191081/500000)⟩⟩, .regular ⟨.polynomial 15,[5, 134, 8],⟨areaIndex (0,2,9),true,(318863/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 130, 123],⟨areaIndex (1,2,3),true,(63753/200000)⟩⟩, .regular ⟨.polynomial 17,[122, 10, 14],⟨areaIndex (2,5,9),true,(338851/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[147, 127, 18, 12, 107],⟨areaIndex (0,2,5),true,(49117/500000)⟩⟩, .regular ⟨.polynomial 18,[0, 121, 140, 128, 92],⟨areaIndex (0,3,5),true,(25547/250000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 126, 138, 3, 5, 127, 114],⟨areaIndex (1,8,9),true,(52919/500000)⟩⟩, .regular ⟨.polynomial 20,[136, 3, 121, 15, 16, 126, 95],⟨areaIndex (1,7,9),true,(40671/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(40671/250000)⟩, ⟨areaIndex (1,8,9),true,(52919/500000)⟩, ⟨areaIndex (0,3,5),true,(25547/250000)⟩,
   ⟨areaIndex (0,2,5),true,(49117/500000)⟩, ⟨areaIndex (2,5,9),true,(338851/1000000)⟩, ⟨areaIndex (1,2,3),true,(63753/200000)⟩,
   ⟨areaIndex (0,2,9),true,(318863/1000000)⟩, ⟨areaIndex (0,1,9),true,(191081/500000)⟩, ⟨areaIndex (0,1,8),true,(312643/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(26553/200000)⟩, ⟨areaIndex (0,1,7),true,(126643/1000000)⟩, ⟨areaIndex (1,2,7),true,(130701/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[138, 141, 2, 0, 151, 122, 118],⟨areaIndex (5,7,9),true,(60687/500000)⟩⟩, .regular ⟨.polynomial 24,[11, 142, 1],⟨areaIndex (0,1,9),true,(382327/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[138, 3, 123],⟨areaIndex (1,3,9),true,(145919/500000)⟩⟩, .regular ⟨.polynomial 10,[8],⟨areaIndex (1,2,5),true,(63753/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[121, 138, 146, 14, 10, 143, 129],⟨areaIndex (2,7,9),true,(24903/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[120, 131, 147, 17, 7, 136, 108],⟨areaIndex (3,5,7),true,(200939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[120, 1, 147, 18, 119, 115],⟨areaIndex (3,7,9),false,(307951/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[103, 1, 134, 137, 155, 10],⟨areaIndex (0,2,7),true,(101377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[104, 2, 135, 138, 13, 4],⟨areaIndex (1,2,7),true,(130739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[117, 8, 4, 136, 162, 160, 7],⟨areaIndex (0,1,7),true,(31669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[3, 129, 131, 133, 15, 1, 149],⟨areaIndex (1,2,8),true,(33197/250000)⟩⟩, .regular ⟨.polynomial 13,[1, 153, 145],⟨areaIndex (0,1,8),true,(78169/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(78169/250000)⟩, ⟨areaIndex (1,2,8),true,(33197/250000)⟩, ⟨areaIndex (0,1,7),true,(31669/250000)⟩,
   ⟨areaIndex (1,2,7),true,(130739/1000000)⟩, ⟨areaIndex (0,2,7),true,(101377/1000000)⟩, ⟨areaIndex (3,7,9),false,(307951/500000)⟩,
   ⟨areaIndex (3,5,7),true,(200939/1000000)⟩, ⟨areaIndex (2,7,9),true,(24903/200000)⟩, ⟨areaIndex (1,2,5),true,(63753/200000)⟩,
   ⟨areaIndex (1,3,9),true,(145919/500000)⟩, ⟨areaIndex (0,1,9),true,(382327/1000000)⟩, ⟨areaIndex (5,7,9),true,(60687/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[2, 153, 12],⟨areaIndex (0,1,9),true,(9559/25000)⟩⟩, .regular ⟨.polynomial 15,[5, 154, 8],⟨areaIndex (0,2,9),true,(79723/250000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 150, 143],⟨areaIndex (1,2,3),true,(79697/250000)⟩⟩, .regular ⟨.polynomial 17,[142, 10, 14],⟨areaIndex (2,5,9),true,(338889/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[167, 147, 18, 12, 127],⟨areaIndex (0,2,5),true,(49123/500000)⟩⟩, .regular ⟨.polynomial 18,[0, 141, 160, 148, 112],⟨areaIndex (0,3,5),true,(102189/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 146, 158, 3, 5, 147, 134],⟨areaIndex (1,8,9),true,(13233/125000)⟩⟩, .regular ⟨.polynomial 20,[156, 3, 141, 15, 16, 146, 115],⟨areaIndex (1,7,9),true,(81363/500000)⟩⟩,
   .regular ⟨.polynomial 21,[158, 161, 2, 0, 171, 142, 138],⟨areaIndex (5,7,9),true,(121379/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 162, 1],⟨areaIndex (0,1,9),true,(191201/500000)⟩⟩,
   .regular ⟨.polynomial 22,[158, 3, 143],⟨areaIndex (1,3,9),true,(36483/125000)⟩⟩, .regular ⟨.polynomial 10,[8],⟨areaIndex (1,2,5),true,(79697/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(79697/250000)⟩, ⟨areaIndex (1,3,9),true,(36483/125000)⟩, ⟨areaIndex (0,1,9),true,(191201/500000)⟩,
   ⟨areaIndex (5,7,9),true,(121379/1000000)⟩, ⟨areaIndex (1,7,9),true,(81363/500000)⟩, ⟨areaIndex (1,8,9),true,(13233/125000)⟩,
   ⟨areaIndex (0,3,5),true,(102189/1000000)⟩, ⟨areaIndex (0,2,5),true,(49123/500000)⟩, ⟨areaIndex (2,5,9),true,(338889/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(79697/250000)⟩, ⟨areaIndex (0,2,9),true,(79723/250000)⟩, ⟨areaIndex (0,1,9),true,(9559/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[141, 158, 166, 14, 10, 163, 149],⟨areaIndex (2,7,9),true,(3113/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[140, 151, 167, 17, 7, 156, 128],⟨areaIndex (3,5,7),true,(200941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[140, 1, 167, 18, 139, 135],⟨areaIndex (3,7,9),false,(615887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[123, 1, 154, 157, 175, 10],⟨areaIndex (0,2,7),true,(101381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[124, 2, 155, 158, 13, 4],⟨areaIndex (1,2,7),true,(32687/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[137, 8, 4, 156, 182, 180, 7],⟨areaIndex (0,1,7),true,(25337/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[3, 149, 151, 153, 15, 1, 169],⟨areaIndex (1,2,8),true,(66397/500000)⟩⟩, .regular ⟨.polynomial 13,[1, 173, 165],⟨areaIndex (0,1,8),true,(62537/200000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 173, 12],⟨areaIndex (0,1,9),true,(382411/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 174, 8],⟨areaIndex (0,2,9),true,(318901/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 170, 163],⟨areaIndex (1,2,3),true,(159397/500000)⟩⟩, .regular ⟨.polynomial 17,[162, 10, 14],⟨areaIndex (2,5,9),true,(338899/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(338899/1000000)⟩, ⟨areaIndex (1,2,3),true,(159397/500000)⟩, ⟨areaIndex (0,2,9),true,(318901/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(382411/1000000)⟩, ⟨areaIndex (0,1,8),true,(62537/200000)⟩, ⟨areaIndex (1,2,8),true,(66397/500000)⟩,
   ⟨areaIndex (0,1,7),true,(25337/200000)⟩, ⟨areaIndex (1,2,7),true,(32687/250000)⟩, ⟨areaIndex (0,2,7),true,(101381/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(615887/1000000)⟩, ⟨areaIndex (3,5,7),true,(200941/1000000)⟩, ⟨areaIndex (2,7,9),true,(3113/25000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[187, 167, 18, 12, 147],⟨areaIndex (0,2,5),true,(12281/125000)⟩⟩, .regular ⟨.polynomial 18,[0, 161, 180, 168, 132],⟨areaIndex (0,3,5),true,(10219/100000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 166, 178, 3, 5, 167, 154],⟨areaIndex (1,8,9),true,(105871/1000000)⟩⟩, .regular ⟨.polynomial 20,[176, 3, 161, 15, 16, 166, 135],⟨areaIndex (1,7,9),true,(162737/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[178, 181, 2, 0, 191, 162, 158],⟨areaIndex (5,7,9),true,(121381/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 182, 1],⟨areaIndex (0,1,9),true,(191211/500000)⟩⟩,
   .regular ⟨.polynomial 22,[178, 3, 163],⟨areaIndex (1,3,9),true,(291871/1000000)⟩⟩, .regular ⟨.polynomial 10,[8],⟨areaIndex (1,2,5),true,(159397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[161, 178, 186, 14, 10, 183, 169],⟨areaIndex (2,7,9),true,(124521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[160, 171, 187, 17, 7, 176, 148],⟨areaIndex (3,5,7),true,(100471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[160, 1, 187, 18, 159, 155],⟨areaIndex (3,7,9),false,(615883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[143, 1, 174, 177, 12, 3],⟨areaIndex (1,2,7),true,(130751/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(130751/1000000)⟩, ⟨areaIndex (3,7,9),false,(615883/1000000)⟩, ⟨areaIndex (3,5,7),true,(100471/500000)⟩,
   ⟨areaIndex (2,7,9),true,(124521/1000000)⟩, ⟨areaIndex (1,2,5),true,(159397/500000)⟩, ⟨areaIndex (1,3,9),true,(291871/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(191211/500000)⟩, ⟨areaIndex (5,7,9),true,(121381/1000000)⟩, ⟨areaIndex (1,7,9),true,(162737/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(105871/1000000)⟩, ⟨areaIndex (0,3,5),true,(10219/100000)⟩, ⟨areaIndex (0,2,5),true,(12281/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[156, 7, 3, 175, 201, 199, 6],⟨areaIndex (0,1,7),true,(126687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[2, 168, 170, 172, 14, 1, 188],⟨areaIndex (1,2,8),true,(33199/250000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 192, 184],⟨areaIndex (0,1,8),true,(312687/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 192, 11],⟨areaIndex (0,1,9),true,(47803/125000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 188, 181],⟨areaIndex (1,2,3),true,(79699/250000)⟩⟩, .regular ⟨.polynomial 17,[180, 8, 12],⟨areaIndex (2,5,9),true,(169451/500000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 182, 194, 1, 2, 183, 170],⟨areaIndex (1,8,9),true,(105873/1000000)⟩⟩, .regular ⟨.polynomial 20,[192, 1, 177, 11, 12, 182, 151],⟨areaIndex (1,7,9),true,(8137/50000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 197, 0],⟨areaIndex (0,1,9),true,(382427/1000000)⟩⟩, .regular ⟨.polynomial 22,[193, 2, 178],⟨areaIndex (1,3,9),true,(291873/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5],⟨areaIndex (1,2,5),true,(79699/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[155, 13, 186, 189, 6, 0],⟨areaIndex (1,2,7),true,(2043/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(2043/15625)⟩, ⟨areaIndex (1,2,5),true,(79699/250000)⟩, ⟨areaIndex (1,3,9),true,(291873/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(382427/1000000)⟩, ⟨areaIndex (1,7,9),true,(8137/50000)⟩, ⟨areaIndex (1,8,9),true,(105873/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(169451/500000)⟩, ⟨areaIndex (1,2,3),true,(79699/250000)⟩, ⟨areaIndex (0,1,9),true,(47803/125000)⟩,
   ⟨areaIndex (0,1,8),true,(312687/1000000)⟩, ⟨areaIndex (1,2,8),true,(33199/250000)⟩, ⟨areaIndex (0,1,7),true,(126687/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[156, 14, 187, 190, 1, 198],⟨areaIndex (1,5,7),true,(67011/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[169, 20, 16, 188, 214, 212, 4],⟨areaIndex (0,1,7),true,(3959/31250)⟩⟩,
   .regular ⟨.polynomial 13,[0, 204, 196],⟨areaIndex (0,1,8),true,(19543/62500)⟩⟩, .regular ⟨.polynomial 20,[200, 9, 185, 4, 5, 190, 159],⟨areaIndex (1,7,9),true,(162741/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 205, 0],⟨areaIndex (0,1,9),true,(382429/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(382429/1000000)⟩, ⟨areaIndex (1,7,9),true,(162741/1000000)⟩, ⟨areaIndex (0,1,8),true,(19543/62500)⟩,
   ⟨areaIndex (0,1,7),true,(3959/31250)⟩, ⟨areaIndex (1,5,7),true,(67011/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(19543/62500)⟩, ⟨areaIndex (0,1,9),true,(382429/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(79699/250000)⟩,
   ⟨areaIndex (1,2,7),true,(2043/15625)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(291873/1000000)⟩, ⟨areaIndex (1,5,7),true,(67011/500000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmStage1
