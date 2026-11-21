module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmpStage0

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,7,9) false,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,9),false,(26065194889/31400000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (26065194889/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 1 4 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 2 4 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 7 0 1 3 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 7 0 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 7 1 2 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 8 0 2 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 0 2 3 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[(0,2,5),(0,2,7)]), ((-1156/625),[(0,2,5)]), ((-1156/625),[(0,5,7)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 7)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 7) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (2,3,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 4 3 5 7 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (3,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,5,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨0,2,3,5,7⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨0,2,3,5,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 0 3 2 4 7 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 0 4 3 5 7 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 40, 19],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 0,[9, 41, 39],⟨areaIndex (3,5,7),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 30, 21],⟨areaIndex (2,5,7),false,(148351/250000)⟩⟩, .regular ⟨.polynomial 2,[32, 28, 31, 29, 6],⟨areaIndex (2,5,7),true,(20813/200000)⟩⟩,
   .regular ⟨.polynomial 3,[49, 23, 44, 36, 12],⟨areaIndex (1,3,7),true,(3789/31250)⟩⟩, .regular ⟨.polynomial 4,[47, 24, 45, 34, 13],⟨areaIndex (2,3,7),true,(36561/250000)⟩⟩,
   .regular ⟨.polynomial 5,[50, 35, 47, 41, 10],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 6,[0, 26, 48, 3, 9],⟨areaIndex (0,5,7),true,(28121/250000)⟩⟩,
   .regular ⟨.polynomial 7,[49, 21, 0, 26, 6],⟨areaIndex (0,5,8),true,(27013/250000)⟩⟩, .regular ⟨.polynomial 8,[44, 28, 41, 5, 11],⟨areaIndex (1,5,7),true,(50843/500000)⟩⟩,
   .regular ⟨.polynomial 9,[42, 23, 0, 28, 8],⟨areaIndex (1,5,8),true,(21321/200000)⟩⟩, .regular ⟨.polynomial 10,[40, 24, 7, 29, 9],⟨areaIndex (2,5,8),true,(26731/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(26731/250000)⟩, ⟨areaIndex (1,5,8),true,(21321/200000)⟩, ⟨areaIndex (1,5,7),true,(50843/500000)⟩,
   ⟨areaIndex (0,5,8),true,(27013/250000)⟩, ⟨areaIndex (0,5,7),true,(28121/250000)⟩, ⟨areaIndex (0,2,5),true,(26073/200000)⟩,
   ⟨areaIndex (2,3,7),true,(36561/250000)⟩, ⟨areaIndex (1,3,7),true,(3789/31250)⟩, ⟨areaIndex (2,5,7),true,(20813/200000)⟩,
   ⟨areaIndex (2,5,7),false,(148351/250000)⟩, ⟨areaIndex (3,5,7),false,(694137/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[6, 28, 37, 31, 9],⟨areaIndex (3,4,7),true,(22497/200000)⟩⟩, .regular ⟨.polynomial 12,[44, 53, 29, 58, 43, 54, 22],⟨areaIndex (1,5,7),true,(78143/500000)⟩⟩,
   .regular ⟨.polynomial 13,[40, 54, 30, 56, 39, 55, 23],⟨areaIndex (2,5,7),true,(45551/250000)⟩⟩, .regular ⟨.polynomial 14,[60, 0, 56, 49, 59, 9, 19],⟨areaIndex (0,2,7),true,(106733/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[58, 32, 57, 41, 9, 3, 18],⟨areaIndex (0,4,7),true,(148517/1000000)⟩⟩, .regular ⟨.polynomial 16,[53, 33, 49, 42, 52, 4, 19],⟨areaIndex (1,4,7),true,(104567/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[60, 33, 47, 57, 11, 39, 26],⟨areaIndex (2,4,8),true,(111411/1000000)⟩⟩, .regular ⟨.polynomial 18,[61, 32, 60, 43, 12, 36, 21],⟨areaIndex (0,7,8),true,(101571/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[60, 3, 7],⟨areaIndex (0,3,4),true,(177001/500000)⟩⟩, .regular ⟨.polynomial 20,[61, 1, 38],⟨areaIndex (0,3,8),true,(287571/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[61, 13, 37],⟨areaIndex (0,4,5),true,(73513/250000)⟩⟩, .regular ⟨.polynomial 22,[27, 12, 41],⟨areaIndex (1,3,8),false,(395283/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(395283/500000)⟩, ⟨areaIndex (0,4,5),true,(73513/250000)⟩, ⟨areaIndex (0,3,8),true,(287571/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(177001/500000)⟩, ⟨areaIndex (0,7,8),true,(101571/1000000)⟩, ⟨areaIndex (2,4,8),true,(111411/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(104567/1000000)⟩, ⟨areaIndex (0,4,7),true,(148517/1000000)⟩, ⟨areaIndex (0,2,7),true,(106733/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(45551/250000)⟩, ⟨areaIndex (1,5,7),true,(78143/500000)⟩, ⟨areaIndex (3,4,7),true,(22497/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[18, 49, 11],⟨areaIndex (2,3,4),true,(351729/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 13, 40],⟨areaIndex (2,4,5),true,(62267/200000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (0,2,5),true,(73513/250000)⟩⟩, .regular ⟨.polynomial 26,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,5),false,(648271/1000000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,4),false,(137733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,5, true⟩,[39, 17, 13, 70, 71, 7],⟨areaIndex (0,5,7),true,(76821/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, true⟩,[39, 50, 0, 71, 42, 41],⟨areaIndex (0,2,7),false,(150303/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[40, 51, 1, 72, 5, 4],⟨areaIndex (2,5,7),false,(430433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[41, 51, 24, 11, 75, 6],⟨areaIndex (0,2,8),true,(62157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[41, 49, 25, 73, 40, 39],⟨areaIndex (0,8,9),false,(154929/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[42, 50, 26, 74, 78, 17, 21],⟨areaIndex (1,7,8),true,(25549/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(25549/250000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (0,2,8),true,(62157/500000)⟩,
   ⟨areaIndex (2,5,7),false,(430433/1000000)⟩, ⟨areaIndex (0,2,7),false,(150303/250000)⟩, ⟨areaIndex (0,5,7),true,(76821/500000)⟩,
   ⟨areaIndex (2,3,4),false,(137733/200000)⟩, ⟨areaIndex (2,4,5),false,(648271/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(73513/250000)⟩, ⟨areaIndex (2,4,5),true,(62267/200000)⟩, ⟨areaIndex (2,3,4),true,(351729/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[43, 51, 27, 75, 20, 61, 21],⟨areaIndex (2,7,8),true,(105337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[2, 49, 74, 17, 16, 58, 57],⟨areaIndex (3,4,7),true,(62167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[14, 55, 2, 33, 71, 65, 61],⟨areaIndex (2,7,9),true,(60763/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 1, 64, 33, 12, 80, 16],⟨areaIndex (0,5,7),true,(174031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[10, 2, 65, 34, 6, 18, 79],⟨areaIndex (0,7,8),true,(124929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 3, 66, 35, 13, 63],⟨areaIndex (3,5,7),false,(572157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[13, 57, 30, 23, 43, 42],⟨areaIndex (2,8,9),false,(766493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 55, 4, 6, 18, 64, 63],⟨areaIndex (3,4,7),true,(15549/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 57, 61, 62, 73, 29],⟨areaIndex (2,5,8),true,(7121/50000)⟩⟩, .support 28 ⟨areaIndex (0,2,5), areaIndex (0,2,7), areaIndex (0,5,7), (1156/625)⟩ [44, 13] ⟨areaIndex (0,2,5),false,(188213/250000)⟩,
   .regular ⟨.polynomial 29,[5, 59],⟨areaIndex (0,3,5),true,(724779/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 60],⟨areaIndex (2,3,5),true,(705187/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(705187/1000000)⟩, ⟨areaIndex (0,3,5),true,(724779/1000000)⟩, ⟨areaIndex (0,2,5),false,(188213/250000)⟩,
   ⟨areaIndex (2,5,8),true,(7121/50000)⟩, ⟨areaIndex (3,4,7),true,(15549/125000)⟩, ⟨areaIndex (2,8,9),false,(766493/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(572157/1000000)⟩, ⟨areaIndex (0,7,8),true,(124929/1000000)⟩, ⟨areaIndex (0,5,7),true,(174031/500000)⟩,
   ⟨areaIndex (2,7,9),true,(60763/500000)⟩, ⟨areaIndex (3,4,7),true,(62167/500000)⟩, ⟨areaIndex (2,7,8),true,(105337/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[56, 88, 8],⟨areaIndex (3,5,7),false,(17563/40000)⟩⟩, .regular ⟨.polynomial 31,[43, 74, 5],⟨areaIndex (2,3,4),true,(90909/250000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 5, 65],⟨areaIndex (2,4,5),true,(346831/1000000)⟩⟩, .regular ⟨.polynomial 4,[93, 70, 91, 3, 59],⟨areaIndex (2,3,7),true,(147427/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 65, 12, 70, 3],⟨areaIndex (0,5,8),true,(227237/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 66, 38, 71, 4],⟨areaIndex (2,5,8),true,(187957/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 70, 79, 73, 21],⟨areaIndex (3,4,7),true,(155841/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 95, 71, 97, 80, 8, 64],⟨areaIndex (2,5,7),true,(12063/62500)⟩⟩,
   .regular ⟨.polynomial 33,[75, 37, 69, 6, 74, 81, 27],⟨areaIndex (3,7,8),true,(7091/62500)⟩⟩, .regular ⟨.polynomial 15,[99, 73, 10, 82, 30, 2, 29],⟨areaIndex (0,4,7),true,(195593/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[100, 73, 10, 97, 31, 79, 66],⟨areaIndex (2,4,8),true,(129889/1000000)⟩⟩, .regular ⟨.polynomial 18,[101, 72, 12, 22, 32, 2, 31],⟨areaIndex (0,7,8),true,(144541/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(144541/1000000)⟩, ⟨areaIndex (2,4,8),true,(129889/1000000)⟩, ⟨areaIndex (0,4,7),true,(195593/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(7091/62500)⟩, ⟨areaIndex (2,5,7),true,(12063/62500)⟩, ⟨areaIndex (3,4,7),true,(155841/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(187957/1000000)⟩, ⟨areaIndex (0,5,8),true,(227237/1000000)⟩, ⟨areaIndex (2,3,7),true,(147427/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(346831/1000000)⟩, ⟨areaIndex (2,3,4),true,(90909/250000)⟩, ⟨areaIndex (3,5,7),false,(17563/40000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 19,[100, 2, 5],⟨areaIndex (0,3,4),true,(222217/500000)⟩⟩, .regular ⟨.polynomial 20,[101, 1, 4],⟨areaIndex (0,3,8),true,(350997/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[101, 9, 77],⟨areaIndex (0,4,5),true,(413237/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 88, 8],⟨areaIndex (2,3,4),true,(99067/250000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 10, 79],⟨areaIndex (2,4,5),true,(205423/500000)⟩⟩, .regular ⟨.polynomial 34,[83, 8, 78],⟨areaIndex (3,5,7),true,(4679/15625)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (0,2,5),true,(413237/1000000)⟩⟩, .regular ⟨.polynomial 25,[21],⟨areaIndex (0,4,5),false,(188213/250000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(150933/250000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,4),false,(294577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[78, 4, 30, 110, 112, 3],⟨areaIndex (0,2,7),true,(67313/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[79, 5, 31, 111, 79],⟨areaIndex (0,5,7),false,(487681/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(487681/1000000)⟩, ⟨areaIndex (0,2,7),true,(67313/500000)⟩, ⟨areaIndex (2,3,4),false,(294577/500000)⟩,
   ⟨areaIndex (2,4,5),false,(150933/250000)⟩, ⟨areaIndex (0,4,5),false,(188213/250000)⟩, ⟨areaIndex (0,2,5),true,(413237/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(4679/15625)⟩, ⟨areaIndex (2,4,5),true,(205423/500000)⟩, ⟨areaIndex (2,3,4),true,(99067/250000)⟩,
   ⟨areaIndex (0,4,5),true,(413237/1000000)⟩, ⟨areaIndex (0,3,8),true,(350997/1000000)⟩, ⟨areaIndex (0,3,4),true,(222217/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[80, 6, 32, 112, 114, 24],⟨areaIndex (2,3,7),true,(38193/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[81, 7, 33, 113, 6, 45],⟨areaIndex (2,5,7),false,(361967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,4, false⟩,[82, 8, 34, 114, 13, 96],⟨areaIndex (3,4,7),true,(2013/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[83, 93, 22, 13, 117, 8],⟨areaIndex (0,2,8),true,(224183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[8, 91, 23, 115, 5, 101, 20],⟨areaIndex (2,7,8),true,(3453/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 2, 102, 4, 10, 30, 14],⟨areaIndex (0,5,7),true,(231207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[8, 3, 103, 5, 2, 16, 117],⟨areaIndex (0,7,8),true,(169583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[30, 92, 22, 97, 32, 1],⟨areaIndex (0,5,8),true,(125729/500000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 93],⟨areaIndex (2,3,5),true,(355173/500000)⟩⟩, .regular ⟨.polynomial 0,[89, 121, 3],⟨areaIndex (3,5,7),false,(324723/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[122, 3, 25],⟨areaIndex (0,3,8),true,(376039/1000000)⟩⟩, .regular ⟨.polynomial 36,[1, 101, 96],⟨areaIndex (3,7,8),false,(138723/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(138723/1000000)⟩, ⟨areaIndex (0,3,8),true,(376039/1000000)⟩, ⟨areaIndex (3,5,7),false,(324723/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(355173/500000)⟩, ⟨areaIndex (0,5,8),true,(125729/500000)⟩, ⟨areaIndex (0,7,8),true,(169583/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(231207/500000)⟩, ⟨areaIndex (2,7,8),true,(3453/31250)⟩, ⟨areaIndex (0,2,8),true,(224183/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(2013/12500)⟩, ⟨areaIndex (2,5,7),false,(361967/1000000)⟩, ⟨areaIndex (2,3,7),true,(38193/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 37,[126, 6, 17, 124, 92],⟨areaIndex (0,2,7),true,(164511/1000000)⟩⟩, .regular ⟨.polynomial 38,[127, 5, 18, 2, 93],⟨areaIndex (0,2,8),true,(242271/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[128, 20, 126, 5, 94],⟨areaIndex (2,3,7),true,(76659/500000)⟩⟩, .regular ⟨.polynomial 39,[95, 18, 20, 109, 6],⟨areaIndex (0,4,5),false,(346969/500000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 104, 10, 113, 14],⟨areaIndex (0,4,7),true,(24561/100000)⟩⟩, .regular ⟨.polynomial 41,[17, 5, 129, 102, 23],⟨areaIndex (0,7,8),false,(49259/250000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 6, 3, 103, 24],⟨areaIndex (2,7,8),false,(120067/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 105, 130, 14, 1],⟨areaIndex (2,4,8),true,(20813/125000)⟩⟩,
   .regular ⟨.polynomial 44,[117, 9, 106, 134, 0, 132, 1],⟨areaIndex (0,3,4),true,(149599/250000)⟩⟩, .regular ⟨.polynomial 45,[9, 5, 106, 0, 111, 4, 132],⟨areaIndex (3,5,7),false,(2986/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(2986/15625)⟩, ⟨areaIndex (0,3,4),true,(149599/250000)⟩, ⟨areaIndex (2,4,8),true,(20813/125000)⟩,
   ⟨areaIndex (2,7,8),false,(120067/1000000)⟩, ⟨areaIndex (0,7,8),false,(49259/250000)⟩, ⟨areaIndex (0,4,7),true,(24561/100000)⟩,
   ⟨areaIndex (0,4,5),false,(346969/500000)⟩, ⟨areaIndex (2,3,7),true,(76659/500000)⟩, ⟨areaIndex (0,2,8),true,(242271/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(164511/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 28) (u := 0)
    (index := areaIndex (3,5,7)) (low := (4679/15625))
    (high := (2986/15625)) hb8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmpStage0
