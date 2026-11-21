module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((33869/200000),(531969/1000000)), ((137077/1000000),(294151/1000000)), ((93/250),(435531/500000)), ((107773/250000),(843049/1000000)), ((137077/1000000),(294151/1000000)), ((485167/1000000),(843049/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((24829/62500),(764869/1000000)), ((194193/1000000),(288351/500000)), ((5869/20000),(376847/500000)), ((267589/500000),(438431/500000)), ((678761/1000000),(1)), ((126519/1000000),(349851/500000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(396188046473/500000000000)⟩, ⟨areaIndex (2,3,8),false,(12337816699/20000000000)⟩, ⟨areaIndex (2,3,4),false,(826051600227/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(294151/1000000)⟩, ⟨areaIndex (1,3,5),false,(843049/1000000)⟩, ⟨areaIndex (1,3,4),false,(862923/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(581307829683/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(294151/1000000)⟩, ⟨areaIndex (0,1,3),false,(15586837327/25000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(173948399773/1000000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(137077/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(705849/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(9413162673/25000000000)⟩, ⟨areaIndex (0,2,4),true,(247028246613/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(137077/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (396188046473/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (12337816699/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (826051600227/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (294151/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (843049/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (862923/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (581307829683/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (294151/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (15586837327/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (173948399773/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (137077/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (705849/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (9413162673/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (247028246613/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (137077/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 4 0 3 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 8 1 3 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 8 0 1 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 1 2 3 4

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 0 1 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,4,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (1,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,3,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (3,4,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 3 8 0 2 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 9 0 1 4 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 9 2 3 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,1,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,1,3,4)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,1,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,3,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 28, 16],⟨areaIndex (1,3,8),false,(676923/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 26, 23],⟨areaIndex (3,4,7),false,(160013/250000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 39, 44, 42, 9],⟨areaIndex (0,2,5),true,(6719/62500)⟩⟩, .regular ⟨.polynomial 3,[47, 35, 46, 38, 11],⟨areaIndex (1,2,4),true,(62867/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 28, 37, 30, 4],⟨areaIndex (1,2,3),true,(9621/100000)⟩⟩, .regular ⟨.polynomial 5,[31, 25, 30, 26, 6],⟨areaIndex (2,4,7),true,(29661/250000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 23, 37, 32, 11],⟨areaIndex (2,3,7),true,(105901/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 24, 39, 1, 9],⟨areaIndex (1,4,7),true,(71923/500000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 17, 0, 24, 6],⟨areaIndex (1,4,8),true,(123461/1000000)⟩⟩, .regular ⟨.polynomial 9,[35, 18, 3, 25, 7],⟨areaIndex (2,4,8),true,(118077/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 5, 30, 42, 0, 41, 9],⟨areaIndex (2,4,7),true,(63207/500000)⟩⟩, .regular ⟨.polynomial 11,[23, 51, 47, 37, 49, 0, 11],⟨areaIndex (0,3,7),true,(31321/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(31321/250000)⟩, ⟨areaIndex (2,4,7),true,(63207/500000)⟩, ⟨areaIndex (2,4,8),true,(118077/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(123461/1000000)⟩, ⟨areaIndex (1,4,7),true,(71923/500000)⟩, ⟨areaIndex (2,3,7),true,(105901/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(29661/250000)⟩, ⟨areaIndex (1,2,3),true,(9621/100000)⟩, ⟨areaIndex (1,2,4),true,(62867/500000)⟩,
   ⟨areaIndex (0,2,5),true,(6719/62500)⟩, ⟨areaIndex (3,4,7),false,(160013/250000)⟩, ⟨areaIndex (1,3,8),false,(676923/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 32, 29, 46, 43, 2, 13],⟨areaIndex (1,4,7),true,(2598/15625)⟩⟩, .regular ⟨.polynomial 13,[56, 27, 50, 43, 55, 29, 16],⟨areaIndex (0,3,8),true,(160951/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 23, 46, 34, 10, 27, 16],⟨areaIndex (1,7,8),true,(52227/500000)⟩⟩, .regular ⟨.polynomial 15,[47, 51, 54, 42, 58, 27, 23],⟨areaIndex (4,7,9),true,(90949/500000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 4, 47],⟨areaIndex (0,1,3),true,(77821/250000)⟩⟩, .regular ⟨.polynomial 17,[48, 2, 30],⟨areaIndex (1,3,8),true,(145227/500000)⟩⟩,
   .regular ⟨.polynomial 18,[20, 11, 7],⟨areaIndex (3,4,7),false,(593737/1000000)⟩⟩, .regular ⟨.polynomial 19,[21, 9, 35],⟨areaIndex (2,3,8),false,(24599/40000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 40, 33],⟨areaIndex (2,3,8),true,(291901/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 40, 5],⟨areaIndex (2,4,9),true,(12541/31250)⟩⟩,
   .regular ⟨.polynomial 22,[40],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[49],⟨areaIndex (2,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,4,9),true,(12541/31250)⟩,
   ⟨areaIndex (2,3,8),true,(291901/1000000)⟩, ⟨areaIndex (2,3,8),false,(24599/40000)⟩, ⟨areaIndex (3,4,7),false,(593737/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(145227/500000)⟩, ⟨areaIndex (0,1,3),true,(77821/250000)⟩, ⟨areaIndex (4,7,9),true,(90949/500000)⟩,
   ⟨areaIndex (1,7,8),true,(52227/500000)⟩, ⟨areaIndex (0,3,8),true,(160951/1000000)⟩, ⟨areaIndex (1,4,7),true,(2598/15625)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[30, 51, 60, 65, 10, 6, 35],⟨areaIndex (3,7,8),true,(6773/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[30, 42, 12, 56, 58, 49, 3],⟨areaIndex (2,7,9),true,(126227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[28, 42, 16, 5, 70, 9, 69],⟨areaIndex (0,1,8),true,(139777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 2, 47, 20, 71, 10, 0],⟨areaIndex (0,1,7),true,(26813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[8, 3, 48, 21, 24, 60, 19],⟨areaIndex (1,4,7),true,(212033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[10, 38, 4, 45, 12, 72, 1],⟨areaIndex (0,1,8),true,(16251/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[11, 39, 5, 46, 62, 1],⟨areaIndex (1,4,8),true,(35943/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[12, 40, 6, 47, 57, 20],⟨areaIndex (2,4,8),true,(25701/200000)⟩⟩,
   .regular ⟨.polynomial 24,[37, 63, 3],⟨areaIndex (3,4,7),false,(55789/100000)⟩⟩, .regular ⟨.polynomial 0,[38, 2, 49],⟨areaIndex (1,3,8),false,(626151/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[36, 2, 50],⟨areaIndex (2,3,8),false,(604547/1000000)⟩⟩, .regular ⟨.polynomial 26,[28, 55, 10],⟨areaIndex (2,3,8),true,(334361/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(334361/1000000)⟩, ⟨areaIndex (2,3,8),false,(604547/1000000)⟩, ⟨areaIndex (1,3,8),false,(626151/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(55789/100000)⟩, ⟨areaIndex (2,4,8),true,(25701/200000)⟩, ⟨areaIndex (1,4,8),true,(35943/250000)⟩,
   ⟨areaIndex (0,1,8),true,(16251/100000)⟩, ⟨areaIndex (1,4,7),true,(212033/1000000)⟩, ⟨areaIndex (0,1,7),true,(26813/200000)⟩,
   ⟨areaIndex (0,1,8),true,(139777/1000000)⟩, ⟨areaIndex (2,7,9),true,(126227/1000000)⟩, ⟨areaIndex (3,7,8),true,(6773/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 27,[52, 11, 45],⟨areaIndex (3,4,7),true,(16073/50000)⟩⟩, .regular ⟨.polynomial 3,[81, 69, 80, 32, 45],⟨areaIndex (1,2,4),true,(3161/25000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 62, 71, 64, 38],⟨areaIndex (1,2,3),true,(96293/1000000)⟩⟩, .regular ⟨.polynomial 5,[65, 59, 32, 7, 4],⟨areaIndex (2,4,7),true,(129271/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 3, 71, 66, 45],⟨areaIndex (2,3,7),true,(55333/500000)⟩⟩, .regular ⟨.polynomial 28,[81, 59, 78, 67, 17],⟨areaIndex (0,3,4),true,(436153/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[74, 51, 13, 58, 9],⟨areaIndex (1,4,8),true,(15301/100000)⟩⟩, .regular ⟨.polynomial 9,[69, 52, 3, 59, 10],⟨areaIndex (2,4,8),true,(68619/500000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 5, 64, 76, 0, 75, 10],⟨areaIndex (2,4,7),true,(69761/500000)⟩⟩, .regular ⟨.polynomial 11,[57, 85, 81, 71, 83, 0, 45],⟨areaIndex (0,3,7),true,(63411/500000)⟩⟩,
   .regular ⟨.polynomial 29,[86, 60, 83, 10, 43, 62, 22],⟨areaIndex (0,3,8),true,(209369/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 56, 79, 67, 9, 22, 49],⟨areaIndex (1,7,8),true,(55521/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(55521/500000)⟩, ⟨areaIndex (0,3,8),true,(209369/1000000)⟩, ⟨areaIndex (0,3,7),true,(63411/500000)⟩,
   ⟨areaIndex (2,4,7),true,(69761/500000)⟩, ⟨areaIndex (2,4,8),true,(68619/500000)⟩, ⟨areaIndex (1,4,8),true,(15301/100000)⟩,
   ⟨areaIndex (0,3,4),true,(436153/1000000)⟩, ⟨areaIndex (2,3,7),true,(55333/500000)⟩, ⟨areaIndex (2,4,7),true,(129271/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(96293/1000000)⟩, ⟨areaIndex (1,2,4),true,(3161/25000)⟩, ⟨areaIndex (3,4,7),true,(16073/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 15,[80, 84, 6, 75, 91, 60, 56],⟨areaIndex (4,7,9),true,(23849/125000)⟩⟩, .regular ⟨.polynomial 30,[78, 85, 86, 76, 91, 0, 56],⟨areaIndex (5,7,9),true,(133063/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[76, 0, 68, 24, 73, 62, 27],⟨areaIndex (4,7,9),true,(99681/500000)⟩⟩, .regular ⟨.polynomial 16,[23, 5, 82],⟨areaIndex (0,1,3),true,(353887/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[83, 4, 27],⟨areaIndex (1,3,8),true,(169751/500000)⟩⟩, .regular ⟨.polynomial 19,[55, 9, 69],⟨areaIndex (2,3,8),false,(297907/500000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 74, 29],⟨areaIndex (2,3,8),true,(169563/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 29, 4],⟨areaIndex (2,4,9),true,(465111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[62, 83, 92, 28, 9, 3, 67],⟨areaIndex (3,7,8),true,(151053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[62, 20, 28, 88, 90, 81, 1],⟨areaIndex (2,7,9),true,(133103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[60, 74, 14, 3, 19, 63],⟨areaIndex (1,3,8),false,(38223/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 2, 79, 18, 103, 7, 29],⟨areaIndex (0,1,7),true,(18329/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(18329/125000)⟩, ⟨areaIndex (1,3,8),false,(38223/62500)⟩, ⟨areaIndex (2,7,9),true,(133103/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(151053/1000000)⟩, ⟨areaIndex (2,4,9),true,(465111/1000000)⟩, ⟨areaIndex (2,3,8),true,(169563/500000)⟩,
   ⟨areaIndex (2,3,8),false,(297907/500000)⟩, ⟨areaIndex (1,3,8),true,(169751/500000)⟩, ⟨areaIndex (0,1,3),true,(353887/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(99681/500000)⟩, ⟨areaIndex (5,7,9),true,(133063/1000000)⟩, ⟨areaIndex (4,7,9),true,(23849/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[6, 3, 80, 19, 22, 92, 17],⟨areaIndex (1,4,7),true,(110907/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[28, 70, 4, 77, 9, 104, 1],⟨areaIndex (0,1,8),true,(174811/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 71],⟨areaIndex (1,3,4),true,(177723/250000)⟩⟩, .regular ⟨.polynomial 33,[3, 17, 94],⟨areaIndex (0,1,3),true,(183227/500000)⟩⟩,
   .regular ⟨.polynomial 24,[69, 95, 3],⟨areaIndex (3,4,7),false,(548109/1000000)⟩⟩, .regular ⟨.polynomial 26,[24, 85, 8],⟨areaIndex (2,3,8),true,(354719/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[82, 9, 75],⟨areaIndex (3,4,7),true,(337053/1000000)⟩⟩, .regular ⟨.polynomial 3,[111, 4, 110, 28, 75],⟨areaIndex (1,2,4),true,(12721/100000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 97, 110, 5, 72],⟨areaIndex (0,1,4),true,(27601/200000)⟩⟩, .regular ⟨.polynomial 4,[1, 93, 102, 95, 69],⟨areaIndex (1,2,3),true,(1506/15625)⟩⟩,
   .regular ⟨.polynomial 35,[28, 82, 24, 85, 5],⟨areaIndex (0,3,9),true,(47761/500000)⟩⟩, .regular ⟨.polynomial 6,[1, 4, 102, 97, 76],⟨areaIndex (2,3,7),true,(112441/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(112441/1000000)⟩, ⟨areaIndex (0,3,9),true,(47761/500000)⟩, ⟨areaIndex (1,2,3),true,(1506/15625)⟩,
   ⟨areaIndex (0,1,4),true,(27601/200000)⟩, ⟨areaIndex (1,2,4),true,(12721/100000)⟩, ⟨areaIndex (3,4,7),true,(337053/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(354719/1000000)⟩, ⟨areaIndex (3,4,7),false,(548109/1000000)⟩, ⟨areaIndex (0,1,3),true,(183227/500000)⟩,
   ⟨areaIndex (1,3,4),true,(177723/250000)⟩, ⟨areaIndex (0,1,8),true,(174811/1000000)⟩, ⟨areaIndex (1,4,7),true,(110907/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[9, 81, 11, 88, 7],⟨areaIndex (1,4,8),true,(9891/62500)⟩⟩, .regular ⟨.polynomial 9,[99, 82, 28, 89, 8],⟨areaIndex (2,4,8),true,(141427/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[83, 4, 94, 11, 0, 105, 15],⟨areaIndex (2,4,7),true,(144267/1000000)⟩⟩, .regular ⟨.polynomial 11,[87, 115, 111, 101, 4, 0, 75],⟨areaIndex (0,3,7),true,(63919/500000)⟩⟩,
   .regular ⟨.polynomial 29,[116, 90, 113, 10, 73, 92, 52],⟨areaIndex (0,3,8),true,(53889/250000)⟩⟩, .regular ⟨.polynomial 14,[7, 86, 14, 97, 9, 20, 79],⟨areaIndex (1,7,8),true,(114147/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[107, 114, 115, 105, 120, 27, 85],⟨areaIndex (5,7,9),true,(135773/1000000)⟩⟩, .regular ⟨.polynomial 31,[105, 0, 97, 21, 102, 91, 56],⟨areaIndex (4,7,9),true,(204631/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 4, 111],⟨areaIndex (0,1,3),true,(36747/100000)⟩⟩, .regular ⟨.polynomial 17,[112, 3, 24],⟨areaIndex (1,3,8),true,(1791/5000)⟩⟩,
   .regular ⟨.polynomial 19,[84, 8, 98],⟨areaIndex (2,3,8),false,(4733/8000)⟩⟩, .regular ⟨.polynomial 20,[11, 103, 26],⟨areaIndex (2,3,8),true,(178247/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(178247/500000)⟩, ⟨areaIndex (2,3,8),false,(4733/8000)⟩, ⟨areaIndex (1,3,8),true,(1791/5000)⟩,
   ⟨areaIndex (0,1,3),true,(36747/100000)⟩, ⟨areaIndex (4,7,9),true,(204631/1000000)⟩, ⟨areaIndex (5,7,9),true,(135773/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(114147/1000000)⟩, ⟨areaIndex (0,3,8),true,(53889/250000)⟩, ⟨areaIndex (0,3,7),true,(63919/500000)⟩,
   ⟨areaIndex (2,4,7),true,(144267/1000000)⟩, ⟨areaIndex (2,4,8),true,(141427/1000000)⟩, ⟨areaIndex (1,4,8),true,(9891/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[9, 26, 4],⟨areaIndex (2,4,9),true,(482001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[91, 112, 121, 25, 8, 3, 96],⟨areaIndex (3,7,8),true,(77517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[91, 19, 25, 117, 119, 110, 1],⟨areaIndex (2,7,9),true,(134923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[89, 103, 13, 3, 17, 92],⟨areaIndex (1,3,8),false,(607181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 2, 108, 16, 132, 7, 26],⟨areaIndex (0,1,7),true,(151693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[6, 3, 109, 17, 21, 26, 16],⟨areaIndex (1,4,7),true,(224861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[25, 99, 4, 106, 9, 21, 1],⟨areaIndex (0,1,8),true,(179261/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 100],⟨areaIndex (1,3,4),true,(713997/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 16, 123],⟨areaIndex (0,1,3),true,(372531/1000000)⟩⟩, .regular ⟨.polynomial 24,[98, 124, 3],⟨areaIndex (3,4,7),false,(272531/500000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 114, 8],⟨areaIndex (2,3,8),true,(14419/40000)⟩⟩, .regular ⟨.polynomial 27,[111, 9, 104],⟨areaIndex (3,4,7),true,(170517/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(170517/500000)⟩, ⟨areaIndex (2,3,8),true,(14419/40000)⟩, ⟨areaIndex (3,4,7),false,(272531/500000)⟩,
   ⟨areaIndex (0,1,3),true,(372531/1000000)⟩, ⟨areaIndex (1,3,4),true,(713997/1000000)⟩, ⟨areaIndex (0,1,8),true,(179261/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(224861/1000000)⟩, ⟨areaIndex (0,1,7),true,(151693/1000000)⟩, ⟨areaIndex (1,3,8),false,(607181/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(134923/1000000)⟩, ⟨areaIndex (3,7,8),true,(77517/500000)⟩, ⟨areaIndex (2,4,9),true,(482001/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 3,[140, 4, 27, 26, 104],⟨areaIndex (1,2,4),true,(127837/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 126, 139, 5, 101],⟨areaIndex (0,1,4),true,(17417/125000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 122, 131, 124, 98],⟨areaIndex (1,2,3),true,(96457/1000000)⟩⟩, .regular ⟨.polynomial 35,[57, 111, 23, 114, 5],⟨areaIndex (0,3,9),true,(96229/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 4, 131, 126, 105],⟨areaIndex (2,3,7),true,(22583/200000)⟩⟩, .regular ⟨.polynomial 8,[9, 110, 11, 117, 7],⟨areaIndex (1,4,8),true,(16019/100000)⟩⟩,
   .regular ⟨.polynomial 9,[128, 111, 27, 118, 8],⟨areaIndex (2,4,8),true,(143027/1000000)⟩⟩, .regular ⟨.polynomial 10,[112, 4, 123, 11, 0, 134, 15],⟨areaIndex (2,4,7),true,(146041/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[116, 144, 140, 130, 4, 0, 104],⟨areaIndex (0,3,7),true,(64091/500000)⟩⟩, .regular ⟨.polynomial 29,[145, 119, 142, 10, 102, 121, 81],⟨areaIndex (0,3,8),true,(108653/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 115, 14, 126, 9, 20, 108],⟨areaIndex (1,7,8),true,(28809/250000)⟩⟩, .regular ⟨.polynomial 30,[136, 143, 144, 134, 149, 27, 114],⟨areaIndex (5,7,9),true,(137439/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(137439/1000000)⟩, ⟨areaIndex (1,7,8),true,(28809/250000)⟩, ⟨areaIndex (0,3,8),true,(108653/500000)⟩,
   ⟨areaIndex (0,3,7),true,(64091/500000)⟩, ⟨areaIndex (2,4,7),true,(146041/1000000)⟩, ⟨areaIndex (2,4,8),true,(143027/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(16019/100000)⟩, ⟨areaIndex (2,3,7),true,(22583/200000)⟩, ⟨areaIndex (0,3,9),true,(96229/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(96457/1000000)⟩, ⟨areaIndex (0,1,4),true,(17417/125000)⟩, ⟨areaIndex (1,2,4),true,(127837/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[134, 0, 126, 21, 131, 120, 85],⟨areaIndex (4,7,9),true,(206939/1000000)⟩⟩, .regular ⟨.polynomial 16,[20, 4, 140],⟨areaIndex (0,1,3),true,(2983/8000)⟩⟩,
   .regular ⟨.polynomial 17,[141, 3, 24],⟨areaIndex (1,3,8),true,(36327/100000)⟩⟩, .regular ⟨.polynomial 19,[113, 8, 127],⟨areaIndex (2,3,8),false,(23601/40000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 132, 26],⟨areaIndex (2,3,8),true,(360949/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 26, 4],⟨areaIndex (2,4,9),true,(487903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[120, 141, 150, 25, 8, 3, 125],⟨areaIndex (3,7,8),true,(1249/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[120, 19, 25, 146, 148, 139, 1],⟨areaIndex (2,7,9),true,(135559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[118, 132, 13, 3, 17, 121],⟨areaIndex (1,3,8),false,(302751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 2, 137, 16, 161, 7, 26],⟨areaIndex (0,1,7),true,(76811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[6, 3, 138, 17, 21, 26, 16],⟨areaIndex (1,4,7),true,(226419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[25, 128, 4, 135, 9, 21, 1],⟨areaIndex (0,1,8),true,(9081/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(9081/50000)⟩, ⟨areaIndex (1,4,7),true,(226419/1000000)⟩, ⟨areaIndex (0,1,7),true,(76811/500000)⟩,
   ⟨areaIndex (1,3,8),false,(302751/500000)⟩, ⟨areaIndex (2,7,9),true,(135559/1000000)⟩, ⟨areaIndex (3,7,8),true,(1249/8000)⟩,
   ⟨areaIndex (2,4,9),true,(487903/1000000)⟩, ⟨areaIndex (2,3,8),true,(360949/1000000)⟩, ⟨areaIndex (2,3,8),false,(23601/40000)⟩,
   ⟨areaIndex (1,3,8),true,(36327/100000)⟩, ⟨areaIndex (0,1,3),true,(2983/8000)⟩, ⟨areaIndex (4,7,9),true,(206939/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 32,[13, 129],⟨areaIndex (1,3,4),true,(357543/500000)⟩⟩, .regular ⟨.polynomial 33,[3, 16, 152],⟨areaIndex (0,1,3),true,(93701/250000)⟩⟩,
   .regular ⟨.polynomial 24,[127, 153, 3],⟨areaIndex (3,4,7),false,(33969/62500)⟩⟩, .regular ⟨.polynomial 26,[22, 143, 8],⟨areaIndex (2,3,8),true,(9051/25000)⟩⟩,
   .regular ⟨.polynomial 27,[140, 9, 133],⟨areaIndex (3,4,7),true,(2737/8000)⟩⟩, .regular ⟨.polynomial 3,[169, 4, 27, 26, 133],⟨areaIndex (1,2,4),true,(128221/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 155, 168, 5, 130],⟨areaIndex (0,1,4),true,(5593/40000)⟩⟩, .regular ⟨.polynomial 4,[1, 151, 160, 153, 127],⟨areaIndex (1,2,3),true,(48251/500000)⟩⟩,
   .regular ⟨.polynomial 35,[86, 140, 23, 143, 5],⟨areaIndex (0,3,9),true,(24141/250000)⟩⟩, .regular ⟨.polynomial 6,[1, 4, 160, 155, 134],⟨areaIndex (2,3,7),true,(56527/500000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 139, 11, 146, 7],⟨areaIndex (1,4,8),true,(80551/500000)⟩⟩, .regular ⟨.polynomial 9,[157, 140, 27, 147, 8],⟨areaIndex (2,4,8),true,(143741/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(143741/1000000)⟩, ⟨areaIndex (1,4,8),true,(80551/500000)⟩, ⟨areaIndex (2,3,7),true,(56527/500000)⟩,
   ⟨areaIndex (0,3,9),true,(24141/250000)⟩, ⟨areaIndex (1,2,3),true,(48251/500000)⟩, ⟨areaIndex (0,1,4),true,(5593/40000)⟩,
   ⟨areaIndex (1,2,4),true,(128221/1000000)⟩, ⟨areaIndex (3,4,7),true,(2737/8000)⟩, ⟨areaIndex (2,3,8),true,(9051/25000)⟩,
   ⟨areaIndex (3,4,7),false,(33969/62500)⟩, ⟨areaIndex (0,1,3),true,(93701/250000)⟩, ⟨areaIndex (1,3,4),true,(357543/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 10,[141, 4, 152, 11, 0, 163, 15],⟨areaIndex (2,4,7),true,(14673/100000)⟩⟩, .regular ⟨.polynomial 11,[145, 173, 169, 159, 4, 0, 133],⟨areaIndex (0,3,7),true,(16041/125000)⟩⟩,
   .regular ⟨.polynomial 29,[174, 148, 171, 10, 131, 150, 110],⟨areaIndex (0,3,8),true,(217781/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 144, 14, 155, 9, 20, 137],⟨areaIndex (1,7,8),true,(23121/200000)⟩⟩,
   .regular ⟨.polynomial 30,[165, 172, 173, 163, 178, 27, 143],⟨areaIndex (5,7,9),true,(17271/125000)⟩⟩, .regular ⟨.polynomial 31,[163, 0, 155, 21, 160, 149, 114],⟨areaIndex (4,7,9),true,(207887/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 4, 169],⟨areaIndex (0,1,3),true,(7499/20000)⟩⟩, .regular ⟨.polynomial 17,[170, 3, 24],⟨areaIndex (1,3,8),true,(36473/100000)⟩⟩,
   .regular ⟨.polynomial 19,[142, 8, 156],⟨areaIndex (2,3,8),false,(589311/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 161, 26],⟨areaIndex (2,3,8),true,(362179/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 26, 4],⟨areaIndex (2,4,9),true,(7659/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[149, 170, 179, 25, 8, 3, 154],⟨areaIndex (3,7,8),true,(31287/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(31287/200000)⟩, ⟨areaIndex (2,4,9),true,(7659/15625)⟩, ⟨areaIndex (2,3,8),true,(362179/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(589311/1000000)⟩, ⟨areaIndex (1,3,8),true,(36473/100000)⟩, ⟨areaIndex (0,1,3),true,(7499/20000)⟩,
   ⟨areaIndex (4,7,9),true,(207887/1000000)⟩, ⟨areaIndex (5,7,9),true,(17271/125000)⟩, ⟨areaIndex (1,7,8),true,(23121/200000)⟩,
   ⟨areaIndex (0,3,8),true,(217781/1000000)⟩, ⟨areaIndex (0,3,7),true,(16041/125000)⟩, ⟨areaIndex (2,4,7),true,(14673/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[149, 19, 25, 175, 177, 168, 1],⟨areaIndex (2,7,9),true,(33951/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[147, 161, 13, 3, 17, 150],⟨areaIndex (1,3,8),false,(604751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 2, 166, 16, 190, 7, 26],⟨areaIndex (0,1,7),true,(30899/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[6, 3, 167, 17, 21, 26, 16],⟨areaIndex (1,4,7),true,(113571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[25, 157, 4, 164, 9, 21, 1],⟨areaIndex (0,1,8),true,(182567/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 158],⟨areaIndex (1,3,4),true,(143091/200000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 16, 181],⟨areaIndex (0,1,3),true,(375823/1000000)⟩⟩, .regular ⟨.polynomial 24,[156, 182, 3],⟨areaIndex (3,4,7),false,(542781/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 172, 8],⟨areaIndex (2,3,8),true,(362489/1000000)⟩⟩, .regular ⟨.polynomial 27,[169, 9, 162],⟨areaIndex (3,4,7),true,(68487/200000)⟩⟩,
   .regular ⟨.polynomial 3,[198, 4, 27, 26, 162],⟨areaIndex (1,2,4),true,(64181/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 184, 197, 5, 159],⟨areaIndex (0,1,4),true,(2188/15625)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(2188/15625)⟩, ⟨areaIndex (1,2,4),true,(64181/500000)⟩, ⟨areaIndex (3,4,7),true,(68487/200000)⟩,
   ⟨areaIndex (2,3,8),true,(362489/1000000)⟩, ⟨areaIndex (3,4,7),false,(542781/1000000)⟩, ⟨areaIndex (0,1,3),true,(375823/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(143091/200000)⟩, ⟨areaIndex (0,1,8),true,(182567/1000000)⟩, ⟨areaIndex (1,4,7),true,(113571/500000)⟩,
   ⟨areaIndex (0,1,7),true,(30899/200000)⟩, ⟨areaIndex (1,3,8),false,(604751/1000000)⟩, ⟨areaIndex (2,7,9),true,(33951/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 4,[1, 180, 189, 182, 156],⟨areaIndex (1,2,3),true,(96519/1000000)⟩⟩, .regular ⟨.polynomial 35,[115, 169, 23, 172, 5],⟨areaIndex (0,3,9),true,(48359/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 4, 189, 184, 163],⟨areaIndex (2,3,7),true,(14137/125000)⟩⟩, .regular ⟨.polynomial 8,[9, 168, 11, 175, 7],⟨areaIndex (1,4,8),true,(5047/31250)⟩⟩,
   .regular ⟨.polynomial 9,[186, 169, 27, 176, 8],⟨areaIndex (2,4,8),true,(2881/20000)⟩⟩, .regular ⟨.polynomial 10,[170, 4, 181, 11, 0, 192, 15],⟨areaIndex (2,4,7),true,(147019/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[174, 202, 198, 188, 4, 0, 162],⟨areaIndex (0,3,7),true,(16049/125000)⟩⟩, .regular ⟨.polynomial 29,[203, 177, 200, 10, 160, 179, 139],⟨areaIndex (0,3,8),true,(108959/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 173, 14, 184, 9, 20, 166],⟨areaIndex (1,7,8),true,(115723/1000000)⟩⟩, .regular ⟨.polynomial 30,[194, 201, 202, 192, 207, 27, 172],⟨areaIndex (5,7,9),true,(34617/250000)⟩⟩,
   .regular ⟨.polynomial 31,[192, 0, 184, 21, 189, 178, 143],⟨areaIndex (4,7,9),true,(20827/100000)⟩⟩, .regular ⟨.polynomial 16,[20, 4, 198],⟨areaIndex (0,1,3),true,(375887/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(375887/1000000)⟩, ⟨areaIndex (4,7,9),true,(20827/100000)⟩, ⟨areaIndex (5,7,9),true,(34617/250000)⟩,
   ⟨areaIndex (1,7,8),true,(115723/1000000)⟩, ⟨areaIndex (0,3,8),true,(108959/500000)⟩, ⟨areaIndex (0,3,7),true,(16049/125000)⟩,
   ⟨areaIndex (2,4,7),true,(147019/1000000)⟩, ⟨areaIndex (2,4,8),true,(2881/20000)⟩, ⟨areaIndex (1,4,8),true,(5047/31250)⟩,
   ⟨areaIndex (2,3,7),true,(14137/125000)⟩, ⟨areaIndex (0,3,9),true,(48359/500000)⟩, ⟨areaIndex (1,2,3),true,(96519/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 17,[199, 3, 24],⟨areaIndex (1,3,8),true,(182579/500000)⟩⟩, .regular ⟨.polynomial 19,[171, 8, 185],⟨areaIndex (2,3,8),false,(294501/500000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 190, 26],⟨areaIndex (2,3,8),true,(362531/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 26, 4],⟨areaIndex (2,4,9),true,(491093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[178, 199, 208, 25, 8, 3, 183],⟨areaIndex (3,7,8),true,(6261/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[178, 19, 25, 204, 206, 197, 1],⟨areaIndex (2,7,9),true,(135903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[176, 190, 13, 3, 17, 179],⟨areaIndex (1,3,8),false,(302213/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 2, 195, 16, 219, 7, 26],⟨areaIndex (0,1,7),true,(9679/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[6, 3, 196, 17, 21, 26, 16],⟨areaIndex (1,4,7),true,(7107/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[25, 186, 4, 193, 9, 21, 1],⟨areaIndex (0,1,8),true,(22873/125000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 187],⟨areaIndex (1,3,4),true,(715573/1000000)⟩⟩, .regular ⟨.polynomial 33,[3, 16, 210],⟨areaIndex (0,1,3),true,(5879/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(5879/15625)⟩, ⟨areaIndex (1,3,4),true,(715573/1000000)⟩, ⟨areaIndex (0,1,8),true,(22873/125000)⟩,
   ⟨areaIndex (1,4,7),true,(7107/31250)⟩, ⟨areaIndex (0,1,7),true,(9679/62500)⟩, ⟨areaIndex (1,3,8),false,(302213/500000)⟩,
   ⟨areaIndex (2,7,9),true,(135903/1000000)⟩, ⟨areaIndex (3,7,8),true,(6261/40000)⟩, ⟨areaIndex (2,4,9),true,(491093/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(362531/1000000)⟩, ⟨areaIndex (2,3,8),false,(294501/500000)⟩, ⟨areaIndex (1,3,8),true,(182579/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[185, 211, 3],⟨areaIndex (3,4,7),false,(542499/1000000)⟩⟩, .regular ⟨.polynomial 26,[22, 201, 8],⟨areaIndex (2,3,8),true,(362621/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[198, 9, 191],⟨areaIndex (3,4,7),true,(13701/40000)⟩⟩, .regular ⟨.polynomial 3,[227, 4, 27, 26, 191],⟨areaIndex (1,2,4),true,(4013/31250)⟩⟩,
   .regular ⟨.polynomial 34,[4, 213, 226, 5, 188],⟨areaIndex (0,1,4),true,(28023/200000)⟩⟩, .regular ⟨.polynomial 4,[1, 209, 218, 211, 185],⟨areaIndex (1,2,3),true,(3861/40000)⟩⟩,
   .regular ⟨.polynomial 35,[144, 198, 23, 201, 5],⟨areaIndex (0,3,9),true,(96779/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 4, 218, 213, 192],⟨areaIndex (2,3,7),true,(28277/250000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 197, 11, 204, 7],⟨areaIndex (1,4,8),true,(20207/125000)⟩⟩, .regular ⟨.polynomial 9,[215, 198, 27, 205, 8],⟨areaIndex (2,4,8),true,(72087/500000)⟩⟩,
   .regular ⟨.polynomial 10,[199, 4, 210, 11, 0, 221, 15],⟨areaIndex (2,4,7),true,(2299/15625)⟩⟩, .regular ⟨.polynomial 11,[203, 231, 227, 217, 4, 0, 191],⟨areaIndex (0,3,7),true,(128417/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(128417/1000000)⟩, ⟨areaIndex (2,4,7),true,(2299/15625)⟩, ⟨areaIndex (2,4,8),true,(72087/500000)⟩,
   ⟨areaIndex (1,4,8),true,(20207/125000)⟩, ⟨areaIndex (2,3,7),true,(28277/250000)⟩, ⟨areaIndex (0,3,9),true,(96779/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(3861/40000)⟩, ⟨areaIndex (0,1,4),true,(28023/200000)⟩, ⟨areaIndex (1,2,4),true,(4013/31250)⟩,
   ⟨areaIndex (3,4,7),true,(13701/40000)⟩, ⟨areaIndex (2,3,8),true,(362621/1000000)⟩, ⟨areaIndex (3,4,7),false,(542499/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 29,[232, 206, 229, 10, 189, 208, 168],⟨areaIndex (0,3,8),true,(108979/500000)⟩⟩, .regular ⟨.polynomial 14,[7, 202, 14, 213, 9, 20, 195],⟨areaIndex (1,7,8),true,(57881/500000)⟩⟩,
   .regular ⟨.polynomial 30,[223, 230, 231, 221, 236, 27, 201],⟨areaIndex (5,7,9),true,(138589/1000000)⟩⟩, .regular ⟨.polynomial 31,[221, 0, 213, 21, 218, 207, 172],⟨areaIndex (4,7,9),true,(8337/40000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 4, 227],⟨areaIndex (0,1,3),true,(376281/1000000)⟩⟩, .regular ⟨.polynomial 17,[228, 3, 24],⟨areaIndex (1,3,8),true,(365287/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[200, 8, 214],⟨areaIndex (2,3,8),false,(294439/500000)⟩⟩, .regular ⟨.polynomial 20,[11, 219, 26],⟨areaIndex (2,3,8),true,(362633/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 26, 4],⟨areaIndex (2,4,9),true,(61433/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[207, 228, 237, 25, 8, 3, 212],⟨areaIndex (3,7,8),true,(19569/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[207, 19, 25, 233, 235, 226, 1],⟨areaIndex (2,7,9),true,(135943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[205, 219, 13, 3, 17, 208],⟨areaIndex (1,3,8),false,(75537/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(75537/125000)⟩, ⟨areaIndex (2,7,9),true,(135943/1000000)⟩, ⟨areaIndex (3,7,8),true,(19569/125000)⟩,
   ⟨areaIndex (2,4,9),true,(61433/125000)⟩, ⟨areaIndex (2,3,8),true,(362633/1000000)⟩, ⟨areaIndex (2,3,8),false,(294439/500000)⟩,
   ⟨areaIndex (1,3,8),true,(365287/1000000)⟩, ⟨areaIndex (0,1,3),true,(376281/1000000)⟩, ⟨areaIndex (4,7,9),true,(8337/40000)⟩,
   ⟨areaIndex (5,7,9),true,(138589/1000000)⟩, ⟨areaIndex (1,7,8),true,(57881/500000)⟩, ⟨areaIndex (0,3,8),true,(108979/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 2, 224, 16, 248, 7, 26],⟨areaIndex (0,1,7),true,(155021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[6, 3, 225, 17, 21, 26, 16],⟨areaIndex (1,4,7),true,(28441/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[25, 215, 4, 222, 9, 21, 1],⟨areaIndex (0,1,8),true,(36631/200000)⟩⟩, .regular ⟨.polynomial 32,[13, 216],⟨areaIndex (1,3,4),true,(178903/250000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 16, 239],⟨areaIndex (0,1,3),true,(188219/500000)⟩⟩, .regular ⟨.polynomial 24,[214, 240, 3],⟨areaIndex (3,4,7),false,(108479/200000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 230, 8],⟨areaIndex (2,3,8),true,(18133/50000)⟩⟩, .regular ⟨.polynomial 27,[227, 9, 220],⟨areaIndex (3,4,7),true,(42819/125000)⟩⟩,
   .regular ⟨.polynomial 3,[256, 4, 27, 26, 220],⟨areaIndex (1,2,4),true,(32109/250000)⟩⟩, .regular ⟨.polynomial 34,[4, 242, 255, 5, 217],⟨areaIndex (0,1,4),true,(140149/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 238, 247, 240, 214],⟨areaIndex (1,2,3),true,(6033/62500)⟩⟩, .regular ⟨.polynomial 35,[173, 227, 23, 230, 5],⟨areaIndex (0,3,9),true,(48401/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(48401/500000)⟩, ⟨areaIndex (1,2,3),true,(6033/62500)⟩, ⟨areaIndex (0,1,4),true,(140149/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(32109/250000)⟩, ⟨areaIndex (3,4,7),true,(42819/125000)⟩, ⟨areaIndex (2,3,8),true,(18133/50000)⟩,
   ⟨areaIndex (3,4,7),false,(108479/200000)⟩, ⟨areaIndex (0,1,3),true,(188219/500000)⟩, ⟨areaIndex (1,3,4),true,(178903/250000)⟩,
   ⟨areaIndex (0,1,8),true,(36631/200000)⟩, ⟨areaIndex (1,4,7),true,(28441/125000)⟩, ⟨areaIndex (0,1,7),true,(155021/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 6,[1, 4, 247, 242, 221],⟨areaIndex (2,3,7),true,(113113/1000000)⟩⟩, .regular ⟨.polynomial 8,[9, 226, 11, 233, 7],⟨areaIndex (1,4,8),true,(10107/62500)⟩⟩,
   .regular ⟨.polynomial 9,[244, 227, 27, 234, 8],⟨areaIndex (2,4,8),true,(72111/500000)⟩⟩, .regular ⟨.polynomial 10,[228, 4, 239, 11, 0, 250, 15],⟨areaIndex (2,4,7),true,(73591/500000)⟩⟩,
   .regular ⟨.polynomial 11,[232, 260, 256, 246, 4, 0, 220],⟨areaIndex (0,3,7),true,(128427/1000000)⟩⟩, .regular ⟨.polynomial 29,[261, 235, 258, 10, 218, 237, 197],⟨areaIndex (0,3,8),true,(21797/100000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 231, 14, 242, 9, 20, 224],⟨areaIndex (1,7,8),true,(57887/500000)⟩⟩, .regular ⟨.polynomial 30,[252, 259, 260, 250, 265, 27, 230],⟨areaIndex (5,7,9),true,(69319/500000)⟩⟩,
   .regular ⟨.polynomial 31,[250, 0, 242, 21, 247, 236, 201],⟨areaIndex (4,7,9),true,(26061/125000)⟩⟩, .regular ⟨.polynomial 16,[20, 4, 256],⟨areaIndex (0,1,3),true,(5882/15625)⟩⟩,
   .regular ⟨.polynomial 17,[257, 3, 24],⟨areaIndex (1,3,8),true,(182663/500000)⟩⟩, .regular ⟨.polynomial 19,[229, 8, 243],⟨areaIndex (2,3,8),false,(58883/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(58883/100000)⟩, ⟨areaIndex (1,3,8),true,(182663/500000)⟩, ⟨areaIndex (0,1,3),true,(5882/15625)⟩,
   ⟨areaIndex (4,7,9),true,(26061/125000)⟩, ⟨areaIndex (5,7,9),true,(69319/500000)⟩, ⟨areaIndex (1,7,8),true,(57887/500000)⟩,
   ⟨areaIndex (0,3,8),true,(21797/100000)⟩, ⟨areaIndex (0,3,7),true,(128427/1000000)⟩, ⟨areaIndex (2,4,7),true,(73591/500000)⟩,
   ⟨areaIndex (2,4,8),true,(72111/500000)⟩, ⟨areaIndex (1,4,8),true,(10107/62500)⟩, ⟨areaIndex (2,3,7),true,(113113/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 20,[11, 248, 26],⟨areaIndex (2,3,8),true,(72533/200000)⟩⟩, .regular ⟨.polynomial 21,[9, 26, 4],⟨areaIndex (2,4,9),true,(491613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[236, 257, 266, 25, 8, 3, 241],⟨areaIndex (3,7,8),true,(156561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[236, 19, 25, 262, 264, 255, 1],⟨areaIndex (2,7,9),true,(135959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[234, 248, 13, 3, 17, 237],⟨areaIndex (1,3,8),false,(120849/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 2, 253, 16, 277, 7, 26],⟨areaIndex (0,1,7),true,(77543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[6, 3, 254, 17, 21, 26, 16],⟨areaIndex (1,4,7),true,(227567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[25, 244, 4, 251, 9, 21, 1],⟨areaIndex (0,1,8),true,(91613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[26, 245, 5, 252, 262, 16],⟨areaIndex (2,4,8),true,(14423/100000)⟩⟩, .regular ⟨.polynomial 32,[14, 246],⟨areaIndex (1,3,4),true,(89453/125000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 17, 269],⟨areaIndex (0,1,3),true,(376513/1000000)⟩⟩, .regular ⟨.polynomial 24,[244, 270, 4],⟨areaIndex (3,4,7),false,(135589/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(135589/250000)⟩, ⟨areaIndex (0,1,3),true,(376513/1000000)⟩, ⟨areaIndex (1,3,4),true,(89453/125000)⟩,
   ⟨areaIndex (2,4,8),true,(14423/100000)⟩, ⟨areaIndex (0,1,8),true,(91613/500000)⟩, ⟨areaIndex (1,4,7),true,(227567/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(77543/500000)⟩, ⟨areaIndex (1,3,8),false,(120849/200000)⟩, ⟨areaIndex (2,7,9),true,(135959/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(156561/1000000)⟩, ⟨areaIndex (2,4,9),true,(491613/1000000)⟩, ⟨areaIndex (2,3,8),true,(72533/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 26,[23, 260, 9],⟨areaIndex (2,3,8),true,(181337/500000)⟩⟩, .regular ⟨.polynomial 27,[257, 10, 250],⟨areaIndex (3,4,7),true,(342561/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[286, 4, 28, 27, 250],⟨areaIndex (1,2,4),true,(128443/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 272, 285, 5, 247],⟨areaIndex (0,1,4),true,(140163/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[202, 256, 23, 259, 4],⟨areaIndex (0,3,9),true,(9681/100000)⟩⟩, .regular ⟨.polynomial 6,[30, 3, 276, 271, 250],⟨areaIndex (2,3,7),true,(56557/500000)⟩⟩,
   .regular ⟨.polynomial 36,[286, 256, 283, 9, 222],⟨areaIndex (0,4,8),true,(118911/1000000)⟩⟩, .regular ⟨.polynomial 8,[9, 256, 12, 263, 7],⟨areaIndex (1,4,8),true,(40433/250000)⟩⟩,
   .regular ⟨.polynomial 9,[274, 257, 28, 264, 8],⟨areaIndex (2,4,8),true,(1803/12500)⟩⟩, .regular ⟨.polynomial 10,[258, 34, 269, 11, 0, 280, 16],⟨areaIndex (2,4,7),true,(147199/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[262, 290, 286, 276, 5, 0, 250],⟨areaIndex (0,3,7),true,(128431/1000000)⟩⟩, .regular ⟨.polynomial 29,[291, 265, 288, 10, 248, 267, 227],⟨areaIndex (0,3,8),true,(108987/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(108987/500000)⟩, ⟨areaIndex (0,3,7),true,(128431/1000000)⟩, ⟨areaIndex (2,4,7),true,(147199/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(1803/12500)⟩, ⟨areaIndex (1,4,8),true,(40433/250000)⟩, ⟨areaIndex (0,4,8),true,(118911/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(56557/500000)⟩, ⟨areaIndex (0,3,9),true,(9681/100000)⟩, ⟨areaIndex (0,1,4),true,(140163/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(128443/1000000)⟩, ⟨areaIndex (3,4,7),true,(342561/1000000)⟩, ⟨areaIndex (2,3,8),true,(181337/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 14,[37, 261, 14, 272, 9, 21, 254],⟨areaIndex (1,7,8),true,(57889/500000)⟩⟩, .regular ⟨.polynomial 30,[282, 289, 290, 280, 295, 28, 260],⟨areaIndex (5,7,9),true,(69329/500000)⟩⟩,
   .regular ⟨.polynomial 31,[280, 0, 272, 22, 277, 266, 231],⟨areaIndex (4,7,9),true,(208513/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 262, 260],⟨areaIndex (0,3,4),false,(780561/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 5, 287],⟨areaIndex (0,1,3),true,(376517/1000000)⟩⟩, .regular ⟨.polynomial 17,[288, 4, 26],⟨areaIndex (1,3,8),true,(365339/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[260, 9, 274],⟨areaIndex (2,3,8),false,(147203/250000)⟩⟩, .regular ⟨.polynomial 20,[13, 279, 28],⟨areaIndex (2,3,8),true,(14507/40000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 28, 5],⟨areaIndex (2,4,9),true,(491671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[267, 288, 297, 27, 9, 3, 272],⟨areaIndex (3,7,8),true,(156563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 278, 15, 10, 298, 274, 7],⟨areaIndex (7,8,9),true,(125257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[268, 21, 28, 294, 296, 287, 2],⟨areaIndex (2,7,9),true,(67983/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(67983/500000)⟩, ⟨areaIndex (7,8,9),true,(125257/1000000)⟩, ⟨areaIndex (3,7,8),true,(156563/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(491671/1000000)⟩, ⟨areaIndex (2,3,8),true,(14507/40000)⟩, ⟨areaIndex (2,3,8),false,(147203/250000)⟩,
   ⟨areaIndex (1,3,8),true,(365339/1000000)⟩, ⟨areaIndex (0,1,3),true,(376517/1000000)⟩, ⟨areaIndex (0,3,4),false,(780561/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(208513/1000000)⟩, ⟨areaIndex (5,7,9),true,(69329/500000)⟩, ⟨areaIndex (1,7,8),true,(57889/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[266, 280, 15, 4, 49, 269],⟨areaIndex (1,3,8),false,(604227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 3, 285, 19, 309, 8, 29],⟨areaIndex (0,1,7),true,(155113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[7, 4, 286, 20, 23, 28, 18],⟨areaIndex (1,4,7),true,(11379/50000)⟩⟩, .regular ⟨.polynomial 32,[14, 276],⟨areaIndex (1,3,4),true,(178907/250000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 304, 295],⟨areaIndex (0,1,9),true,(341113/1000000)⟩⟩, .regular ⟨.polynomial 24,[274, 300, 2],⟨areaIndex (3,4,7),false,(542343/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 290, 8],⟨areaIndex (2,3,8),true,(362677/1000000)⟩⟩, .regular ⟨.polynomial 39,[291, 7, 8],⟨areaIndex (2,8,9),true,(354223/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[288, 10, 281],⟨areaIndex (3,4,7),true,(342563/1000000)⟩⟩, .regular ⟨.polynomial 3,[317, 5, 29, 58, 281],⟨areaIndex (1,2,4),true,(64223/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 298, 307, 300, 274],⟨areaIndex (1,2,3),true,(96529/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 284, 8, 291, 5],⟨areaIndex (1,4,8),true,(161739/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(161739/1000000)⟩, ⟨areaIndex (1,2,3),true,(96529/1000000)⟩, ⟨areaIndex (1,2,4),true,(64223/500000)⟩,
   ⟨areaIndex (3,4,7),true,(342563/1000000)⟩, ⟨areaIndex (2,8,9),true,(354223/1000000)⟩, ⟨areaIndex (2,3,8),true,(362677/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(542343/1000000)⟩, ⟨areaIndex (0,1,9),true,(341113/1000000)⟩, ⟨areaIndex (1,3,4),true,(178907/250000)⟩,
   ⟨areaIndex (1,4,7),true,(11379/50000)⟩, ⟨areaIndex (0,1,7),true,(155113/1000000)⟩, ⟨areaIndex (1,3,8),false,(604227/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 9,[302, 285, 26, 292, 6],⟨areaIndex (2,4,8),true,(144247/1000000)⟩⟩, .regular ⟨.polynomial 10,[286, 2, 297, 9, 0, 308, 12],⟨areaIndex (2,4,7),true,(29441/200000)⟩⟩,
   .regular ⟨.polynomial 29,[318, 292, 315, 7, 275, 294, 254],⟨areaIndex (0,3,8),true,(8719/40000)⟩⟩, .regular ⟨.polynomial 14,[4, 288, 11, 299, 5, 17, 281],⟨areaIndex (1,7,8),true,(5789/50000)⟩⟩,
   .regular ⟨.polynomial 30,[309, 316, 317, 307, 322, 25, 287],⟨areaIndex (5,7,9),true,(69333/500000)⟩⟩, .regular ⟨.polynomial 31,[307, 0, 299, 17, 304, 293, 258],⟨areaIndex (4,7,9),true,(52131/250000)⟩⟩,
   .regular ⟨.polynomial 40,[287, 313, 9],⟨areaIndex (1,4,7),false,(2671/6250)⟩⟩, .regular ⟨.polynomial 17,[314, 3, 21],⟨areaIndex (1,3,8),true,(365343/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 20, 2],⟨areaIndex (2,4,9),true,(98339/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[291, 312, 321, 19, 6, 1, 296],⟨areaIndex (3,7,8),true,(39141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[291, 302, 10, 2, 291],⟨areaIndex (1,4,8),false,(20229/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[17, 296, 1, 303, 313, 9],⟨areaIndex (2,4,8),true,(18031/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(18031/125000)⟩, ⟨areaIndex (1,4,8),false,(20229/50000)⟩, ⟨areaIndex (3,7,8),true,(39141/250000)⟩,
   ⟨areaIndex (2,4,9),true,(98339/200000)⟩, ⟨areaIndex (1,3,8),true,(365343/1000000)⟩, ⟨areaIndex (1,4,7),false,(2671/6250)⟩,
   ⟨areaIndex (4,7,9),true,(52131/250000)⟩, ⟨areaIndex (5,7,9),true,(69333/500000)⟩, ⟨areaIndex (1,7,8),true,(5789/50000)⟩,
   ⟨areaIndex (0,3,8),true,(8719/40000)⟩, ⟨areaIndex (2,4,7),true,(29441/200000)⟩, ⟨areaIndex (2,4,8),true,(144247/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(341113/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),false,(2671/6250)⟩,
   ⟨areaIndex (1,4,8),false,(20229/50000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(18031/125000)⟩, ⟨areaIndex (2,4,9),true,(98339/200000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(354223/1000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(342563/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmpStage1
