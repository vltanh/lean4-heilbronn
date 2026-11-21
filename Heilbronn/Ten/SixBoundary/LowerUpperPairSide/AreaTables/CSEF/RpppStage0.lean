module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(344603/500000)), ((105659/1000000),(299233/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(299233/1000000)), ((86121/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((153741/500000),(907/1000)), ((119811/1000000),(667053/1000000)), ((121787/500000),(893993/1000000)), ((120971/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (1,3,7) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(130330263809/157000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,1,4),false,(299233/1000000)⟩, ⟨areaIndex (0,1,3),false,(377188576001/500000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(19580844907/200000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(94218092377/500000000000)⟩, ⟨areaIndex (0,2,3),true,(28746513/125000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (130330263809/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (377188576001/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (19580844907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (94218092377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (28746513/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37775002747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 2 4 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 7 0 1 3 4

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 5 0 2 4 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 5 0 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 2 4 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 7 0 3 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 7 2 3 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 0 2 3 4

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 0 3 4 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 1 2 3 4

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,3,4)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (3,4,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation31 : Relation := .fan (0,3,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,4,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 3 5 1 2 4 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 3 5 1 4 7 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 7 0 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (2,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,3,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 4 7 1 3 5 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (1,3,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,3,5) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,3,5) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 3 7 0 1 2 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,3,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,3,4,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,3,5,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,4,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,3,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨4,0,5,7,8⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 3 7 0 1 2 4

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 4 7 0 1 2 3

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,1,3,7)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,2,4,7)

def clause62 : Clause := [(relation62.index facts false).getD []]

def terms63 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation64 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨8,0,1,2,7⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 0 1 2 3 4 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 1 7 0 2 4 8

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 2 8 0 3 4 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 7 8 0 2 3 5

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 7 8 0 2 4 5

def clause80 : Clause := [(relation80.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 37, 34],⟨areaIndex (3,4,7),false,(164499/250000)⟩⟩, .regular ⟨.polynomial 1,[7, 34, 16],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 39, 34],⟨areaIndex (3,5,7),false,(694189/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 22, 18],⟨areaIndex (2,3,8),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 31, 47, 34, 12],⟨areaIndex (1,2,4),true,(12427/125000)⟩⟩, .regular ⟨.polynomial 5,[50, 31, 47, 35, 13],⟨areaIndex (1,2,5),true,(97021/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 24, 29, 25, 2],⟨areaIndex (2,4,7),true,(107071/1000000)⟩⟩, .regular ⟨.polynomial 7,[48, 23, 44, 32, 13],⟨areaIndex (2,3,7),true,(37903/250000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 21, 44, 25, 13],⟨areaIndex (3,4,8),true,(51403/500000)⟩⟩, .regular ⟨.polynomial 9,[34, 18, 2, 0, 8],⟨areaIndex (2,4,8),true,(114817/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 34, 48, 4, 13],⟨areaIndex (0,2,5),true,(133183/1000000)⟩⟩, .regular ⟨.polynomial 11,[20, 52, 29, 50, 1, 48, 9],⟨areaIndex (2,4,7),true,(72867/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(72867/500000)⟩, ⟨areaIndex (0,2,5),true,(133183/1000000)⟩, ⟨areaIndex (2,4,8),true,(114817/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(51403/500000)⟩, ⟨areaIndex (2,3,7),true,(37903/250000)⟩, ⟨areaIndex (2,4,7),true,(107071/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(97021/1000000)⟩, ⟨areaIndex (1,2,4),true,(12427/125000)⟩, ⟨areaIndex (2,3,8),false,(170893/250000)⟩,
   ⟨areaIndex (3,5,7),false,(694189/1000000)⟩, ⟨areaIndex (0,3,8),false,(6629/10000)⟩, ⟨areaIndex (3,4,7),false,(164499/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 0, 51, 41, 55, 4, 16],⟨areaIndex (0,2,7),true,(1147/10000)⟩⟩, .regular ⟨.polynomial 13,[53, 27, 1, 51, 0, 30, 14],⟨areaIndex (0,4,7),true,(17027/100000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 27, 23, 52, 45, 31, 11],⟨areaIndex (0,4,8),true,(32061/250000)⟩⟩, .regular ⟨.polynomial 15,[3, 28, 24, 39, 33, 32, 12],⟨areaIndex (2,4,8),true,(124957/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 25, 29, 2, 52, 27, 15],⟨areaIndex (0,5,8),true,(161587/1000000)⟩⟩, .regular ⟨.polynomial 17,[41, 26, 30, 5, 39, 28, 16],⟨areaIndex (2,5,8),true,(158119/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 27, 57, 36, 58, 30, 20],⟨areaIndex (0,7,8),true,(118971/1000000)⟩⟩, .regular ⟨.polynomial 19,[36, 0, 54, 31, 57, 28, 25],⟨areaIndex (5,7,8),true,(24813/250000)⟩⟩,
   .regular ⟨.polynomial 20,[50, 29, 47, 38, 15, 32, 22],⟨areaIndex (1,7,8),true,(3821/40000)⟩⟩, .regular ⟨.polynomial 21,[28, 60, 25],⟨areaIndex (0,1,3),false,(249787/500000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 3, 34],⟨areaIndex (0,3,8),true,(304971/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 41, 35],⟨areaIndex (2,3,8),true,(84403/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(84403/250000)⟩, ⟨areaIndex (0,3,8),true,(304971/1000000)⟩, ⟨areaIndex (0,1,3),false,(249787/500000)⟩,
   ⟨areaIndex (1,7,8),true,(3821/40000)⟩, ⟨areaIndex (5,7,8),true,(24813/250000)⟩, ⟨areaIndex (0,7,8),true,(118971/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(158119/1000000)⟩, ⟨areaIndex (0,5,8),true,(161587/1000000)⟩, ⟨areaIndex (2,4,8),true,(124957/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(32061/250000)⟩, ⟨areaIndex (0,4,7),true,(17027/100000)⟩, ⟨areaIndex (0,2,7),true,(1147/10000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[15, 36, 33],⟨areaIndex (3,4,7),true,(144403/500000)⟩⟩, .regular ⟨.polynomial 25,[38, 37, 5],⟨areaIndex (3,5,7),true,(71313/250000)⟩⟩,
   .regular ⟨.polynomial 26,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[33, 2, 13, 64, 72, 57, 22],⟨areaIndex (1,2,7),true,(46851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[34, 3, 14, 65, 69, 53],⟨areaIndex (2,3,7),true,(154269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[35, 4, 15, 66, 69, 31],⟨areaIndex (2,4,7),false,(10359/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[35, 43, 13, 7, 69, 47],⟨areaIndex (3,4,8),true,(2111/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[33, 6, 19, 2, 33],⟨areaIndex (3,4,7),false,(569569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[34, 1, 16, 8, 21, 70, 67],⟨areaIndex (0,5,8),true,(2303/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[35, 2, 17, 9, 35],⟨areaIndex (2,3,8),false,(127813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[7, 47, 16, 10, 59, 51],⟨areaIndex (3,4,8),true,(105777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[1, 47, 53, 6, 75, 74, 20],⟨areaIndex (0,4,7),true,(43867/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(43867/200000)⟩, ⟨areaIndex (3,4,8),true,(105777/1000000)⟩, ⟨areaIndex (2,3,8),false,(127813/200000)⟩,
   ⟨areaIndex (0,5,8),true,(2303/12500)⟩, ⟨areaIndex (3,4,7),false,(569569/1000000)⟩, ⟨areaIndex (3,4,8),true,(2111/20000)⟩,
   ⟨areaIndex (2,4,7),false,(10359/25000)⟩, ⟨areaIndex (2,3,7),true,(154269/1000000)⟩, ⟨areaIndex (1,2,7),true,(46851/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,7),true,(71313/250000)⟩, ⟨areaIndex (3,4,7),true,(144403/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[2, 48, 54, 7, 25, 74, 3],⟨areaIndex (0,5,7),true,(227121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[3, 49, 55, 8, 57, 54, 47],⟨areaIndex (4,5,7),true,(47421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 47, 50, 3, 76, 73, 1],⟨areaIndex (0,5,8),true,(5401/25000)⟩⟩, .regular ⟨.polynomial 27,[20, 48],⟨areaIndex (0,3,4),true,(718821/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 20],⟨areaIndex (0,3,5),true,(725073/1000000)⟩⟩, .regular ⟨.polynomial 29,[20, 21],⟨areaIndex (1,3,5),true,(701627/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[60, 22],⟨areaIndex (2,3,5),true,(349551/500000)⟩⟩, .regular ⟨.polynomial 0,[49, 80, 7],⟨areaIndex (3,4,7),false,(107313/200000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 81, 7],⟨areaIndex (3,5,7),false,(140017/250000)⟩⟩, .regular ⟨.polynomial 31,[50, 6, 58],⟨areaIndex (0,3,8),false,(571149/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 58, 55],⟨areaIndex (3,4,7),true,(291777/1000000)⟩⟩, .regular ⟨.polynomial 33,[92, 6, 89, 88, 25],⟨areaIndex (0,2,5),true,(177789/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(177789/1000000)⟩, ⟨areaIndex (3,4,7),true,(291777/1000000)⟩, ⟨areaIndex (0,3,8),false,(571149/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(140017/250000)⟩, ⟨areaIndex (3,4,7),false,(107313/200000)⟩, ⟨areaIndex (2,3,5),true,(349551/500000)⟩,
   ⟨areaIndex (1,3,5),true,(701627/1000000)⟩, ⟨areaIndex (0,3,5),true,(725073/1000000)⟩, ⟨areaIndex (0,3,4),true,(718821/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(5401/25000)⟩, ⟨areaIndex (4,5,7),true,(47421/500000)⟩, ⟨areaIndex (0,5,7),true,(227121/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[93, 75, 91, 78, 26],⟨areaIndex (1,2,4),true,(150123/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 70, 77, 74, 49],⟨areaIndex (1,2,3),true,(94567/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[91, 3, 87, 75, 56],⟨areaIndex (2,3,7),true,(77537/500000)⟩⟩, .regular ⟨.polynomial 8,[11, 64, 28, 68, 56],⟨areaIndex (3,4,8),true,(27043/250000)⟩⟩,
   .regular ⟨.polynomial 35,[95, 77, 12, 3, 56],⟨areaIndex (0,2,4),true,(4053/20000)⟩⟩, .regular ⟨.polynomial 9,[78, 62, 41, 1, 9],⟨areaIndex (2,4,8),true,(149667/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 63, 72, 7, 24],⟨areaIndex (3,7,8),true,(25073/250000)⟩⟩, .regular ⟨.polynomial 11,[64, 96, 73, 15, 1, 92, 9],⟨areaIndex (2,4,7),true,(178861/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[100, 0, 16, 28, 99, 5, 60],⟨areaIndex (0,2,7),true,(123851/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 31, 1, 16, 0, 74, 30],⟨areaIndex (0,4,7),true,(219417/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 71, 67, 17, 39, 75, 13],⟨areaIndex (0,4,8),true,(176589/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 33, 3, 17, 31, 76, 32],⟨areaIndex (1,4,7),true,(97591/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(97591/500000)⟩, ⟨areaIndex (0,4,8),true,(176589/1000000)⟩, ⟨areaIndex (0,4,7),true,(219417/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(123851/1000000)⟩, ⟨areaIndex (2,4,7),true,(178861/1000000)⟩, ⟨areaIndex (3,7,8),true,(25073/250000)⟩,
   ⟨areaIndex (2,4,8),true,(149667/1000000)⟩, ⟨areaIndex (0,2,4),true,(4053/20000)⟩, ⟨areaIndex (3,4,8),true,(27043/250000)⟩,
   ⟨areaIndex (2,3,7),true,(77537/500000)⟩, ⟨areaIndex (1,2,3),true,(94567/1000000)⟩, ⟨areaIndex (1,2,4),true,(150123/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[0, 73, 69, 18, 39, 77, 15],⟨areaIndex (1,4,8),true,(82389/500000)⟩⟩, .regular ⟨.polynomial 15,[5, 74, 70, 18, 79, 78, 16],⟨areaIndex (2,4,8),true,(161229/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[103, 24, 21, 6, 14, 15, 35],⟨areaIndex (0,4,7),true,(112113/500000)⟩⟩, .regular ⟨.polynomial 16,[22, 72, 76, 0, 40, 25, 19],⟨areaIndex (0,5,8),true,(109221/500000)⟩⟩,
   .regular ⟨.polynomial 18,[105, 73, 24, 82, 11, 9, 66],⟨areaIndex (0,7,8),true,(24969/200000)⟩⟩, .regular ⟨.polynomial 19,[82, 0, 100, 10, 24, 74, 71],⟨areaIndex (5,7,8),true,(52049/500000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 75, 93, 84, 17, 11, 68],⟨areaIndex (1,7,8),true,(51187/500000)⟩⟩, .regular ⟨.polynomial 21,[74, 27, 71],⟨areaIndex (0,1,3),false,(474753/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[74, 105, 5],⟨areaIndex (3,4,7),false,(265837/500000)⟩⟩, .regular ⟨.polynomial 22,[106, 4, 14],⟨areaIndex (0,3,8),true,(318137/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 88, 15],⟨areaIndex (2,3,8),true,(174183/500000)⟩⟩, .regular ⟨.polynomial 24,[19, 16, 80],⟨areaIndex (3,4,7),true,(37683/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(37683/125000)⟩, ⟨areaIndex (2,3,8),true,(174183/500000)⟩, ⟨areaIndex (0,3,8),true,(318137/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(265837/500000)⟩, ⟨areaIndex (0,1,3),false,(474753/1000000)⟩, ⟨areaIndex (1,7,8),true,(51187/500000)⟩,
   ⟨areaIndex (5,7,8),true,(52049/500000)⟩, ⟨areaIndex (0,7,8),true,(24969/200000)⟩, ⟨areaIndex (0,5,8),true,(109221/500000)⟩,
   ⟨areaIndex (0,4,7),true,(112113/500000)⟩, ⟨areaIndex (2,4,8),true,(161229/1000000)⟩, ⟨areaIndex (1,4,8),true,(82389/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[78, 0, 9, 109, 113, 97],⟨areaIndex (2,3,7),true,(78849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[79, 1, 10, 110, 20, 75],⟨areaIndex (2,4,7),false,(393537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[79, 87, 10, 4, 34, 91],⟨areaIndex (3,4,8),true,(27391/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[77, 3, 19, 2, 120, 119, 118],⟨areaIndex (0,1,7),true,(53623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[78, 1, 14, 5, 28, 35, 111],⟨areaIndex (0,5,8),true,(220877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[79, 2, 15, 6, 79],⟨areaIndex (2,3,8),false,(598779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[0, 23, 96, 5, 25, 38, 19],⟨areaIndex (0,4,7),true,(265171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[1, 24, 97, 6, 31, 38, 2],⟨areaIndex (0,5,7),true,(137069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[2, 25, 98, 7, 31, 107, 19],⟨areaIndex (1,4,7),true,(119753/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[3, 26, 99, 8, 101, 98, 91],⟨areaIndex (4,5,7),true,(1189/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[13, 91, 27, 7, 126, 125, 6],⟨areaIndex (0,1,8),true,(56967/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[14, 92, 28, 8, 42, 118, 3],⟨areaIndex (0,5,8),true,(240889/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(240889/1000000)⟩, ⟨areaIndex (0,1,8),true,(56967/500000)⟩, ⟨areaIndex (4,5,7),true,(1189/12500)⟩,
   ⟨areaIndex (1,4,7),true,(119753/500000)⟩, ⟨areaIndex (0,5,7),true,(137069/500000)⟩, ⟨areaIndex (0,4,7),true,(265171/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(598779/1000000)⟩, ⟨areaIndex (0,5,8),true,(220877/1000000)⟩, ⟨areaIndex (0,1,7),true,(53623/500000)⟩,
   ⟨areaIndex (3,4,8),true,(27391/250000)⟩, ⟨areaIndex (2,4,7),false,(393537/1000000)⟩, ⟨areaIndex (2,3,7),true,(78849/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[19, 93],⟨areaIndex (0,3,4),true,(144939/200000)⟩⟩, .regular ⟨.polynomial 28,[20, 19],⟨areaIndex (0,3,5),true,(735793/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[19, 95],⟨areaIndex (1,3,4),true,(43889/62500)⟩⟩, .regular ⟨.polynomial 29,[20, 21],⟨areaIndex (1,3,5),true,(356661/500000)⟩⟩,
   .regular ⟨.polynomial 30,[106, 22],⟨areaIndex (2,3,5),true,(175987/250000)⟩⟩, .regular ⟨.polynomial 0,[95, 126, 10],⟨areaIndex (3,4,7),false,(490729/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[95, 127, 10],⟨areaIndex (3,5,7),false,(513051/1000000)⟩⟩, .regular ⟨.polynomial 31,[96, 7, 104],⟨areaIndex (0,3,8),false,(5463/10000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 110, 37],⟨areaIndex (2,3,8),true,(35099/100000)⟩⟩, .regular ⟨.polynomial 32,[18, 38, 102],⟨areaIndex (3,4,7),true,(37857/125000)⟩⟩,
   .regular ⟨.polynomial 33,[139, 8, 136, 135, 26],⟨areaIndex (0,2,5),true,(37837/200000)⟩⟩, .regular ⟨.polynomial 4,[140, 8, 138, 45, 27],⟨areaIndex (1,2,4),true,(79303/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(79303/500000)⟩, ⟨areaIndex (0,2,5),true,(37837/200000)⟩, ⟨areaIndex (3,4,7),true,(37857/125000)⟩,
   ⟨areaIndex (2,3,8),true,(35099/100000)⟩, ⟨areaIndex (0,3,8),false,(5463/10000)⟩, ⟨areaIndex (3,5,7),false,(513051/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(490729/1000000)⟩, ⟨areaIndex (2,3,5),true,(175987/250000)⟩, ⟨areaIndex (1,3,5),true,(356661/500000)⟩,
   ⟨areaIndex (1,3,4),true,(43889/62500)⟩, ⟨areaIndex (0,3,5),true,(735793/1000000)⟩, ⟨areaIndex (0,3,4),true,(144939/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[0, 117, 124, 121, 96],⟨areaIndex (1,2,3),true,(47759/500000)⟩⟩, .regular ⟨.polynomial 7,[138, 3, 134, 122, 103],⟨areaIndex (2,3,7),true,(6323/40000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 111, 28, 115, 103],⟨areaIndex (3,4,8),true,(13773/125000)⟩⟩, .regular ⟨.polynomial 35,[142, 124, 14, 3, 103],⟨areaIndex (0,2,4),true,(21051/100000)⟩⟩,
   .regular ⟨.polynomial 9,[125, 109, 44, 1, 10],⟨areaIndex (2,4,8),true,(85841/500000)⟩⟩, .regular ⟨.polynomial 36,[3, 110, 119, 7, 27],⟨areaIndex (3,7,8),true,(54463/500000)⟩⟩,
   .regular ⟨.polynomial 11,[111, 143, 120, 17, 1, 139, 10],⟨areaIndex (2,4,7),true,(38349/200000)⟩⟩, .regular ⟨.polynomial 14,[24, 116, 112, 17, 38, 120, 12],⟨areaIndex (0,4,8),true,(204073/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 117, 113, 16, 37, 121, 13],⟨areaIndex (1,4,8),true,(95637/500000)⟩⟩, .regular ⟨.polynomial 16,[19, 114, 118, 26, 35, 23, 15],⟨areaIndex (0,5,8),true,(125681/500000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 115, 119, 3, 13, 24, 16],⟨areaIndex (2,5,8),true,(11889/50000)⟩⟩, .regular ⟨.polynomial 18,[148, 116, 22, 125, 7, 5, 109],⟨areaIndex (0,7,8),true,(12847/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(12847/100000)⟩, ⟨areaIndex (2,5,8),true,(11889/50000)⟩, ⟨areaIndex (0,5,8),true,(125681/500000)⟩,
   ⟨areaIndex (1,4,8),true,(95637/500000)⟩, ⟨areaIndex (0,4,8),true,(204073/1000000)⟩, ⟨areaIndex (2,4,7),true,(38349/200000)⟩,
   ⟨areaIndex (3,7,8),true,(54463/500000)⟩, ⟨areaIndex (2,4,8),true,(85841/500000)⟩, ⟨areaIndex (0,2,4),true,(21051/100000)⟩,
   ⟨areaIndex (3,4,8),true,(13773/125000)⟩, ⟨areaIndex (2,3,7),true,(6323/40000)⟩, ⟨areaIndex (1,2,3),true,(47759/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[125, 0, 143, 6, 22, 117, 114],⟨areaIndex (5,7,8),true,(13327/125000)⟩⟩, .regular ⟨.polynomial 20,[12, 118, 22, 127, 13, 7, 111],⟨areaIndex (1,7,8),true,(21037/200000)⟩⟩,
   .regular ⟨.polynomial 21,[117, 25, 114],⟨areaIndex (0,1,3),false,(468879/1000000)⟩⟩, .regular ⟨.polynomial 22,[148, 3, 9],⟨areaIndex (0,3,8),true,(82599/250000)⟩⟩,
   .regular ⟨.polynomial 43,[85, 5, 125],⟨areaIndex (2,3,8),false,(28811/50000)⟩⟩, .regular ⟨.polynomial 24,[14, 11, 122],⟨areaIndex (3,4,7),true,(31211/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[120, 0, 35, 151, 158, 27],⟨areaIndex (1,3,7),true,(26497/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[121, 1, 36, 152, 156, 140],⟨areaIndex (2,3,7),true,(80291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[122, 2, 37, 153, 16, 118],⟨areaIndex (2,4,7),false,(943/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[122, 130, 11, 5, 22, 90],⟨areaIndex (2,5,8),false,(450719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[123, 131, 12, 6, 33, 135],⟨areaIndex (3,4,8),true,(111479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 17, 137, 3, 164, 163, 36],⟨areaIndex (0,1,7),true,(108211/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(108211/1000000)⟩, ⟨areaIndex (3,4,8),true,(111479/1000000)⟩, ⟨areaIndex (2,5,8),false,(450719/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(943/2500)⟩, ⟨areaIndex (2,3,7),true,(80291/500000)⟩, ⟨areaIndex (1,3,7),true,(26497/200000)⟩,
   ⟨areaIndex (3,4,7),true,(31211/100000)⟩, ⟨areaIndex (2,3,8),false,(28811/50000)⟩, ⟨areaIndex (0,3,8),true,(82599/250000)⟩,
   ⟨areaIndex (0,1,3),false,(468879/1000000)⟩, ⟨areaIndex (1,7,8),true,(21037/200000)⟩, ⟨areaIndex (5,7,8),true,(13327/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[7, 18, 138, 4, 20, 35, 16],⟨areaIndex (0,4,7),true,(72329/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[8, 19, 139, 5, 26, 35, 15],⟨areaIndex (0,5,7),true,(294733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[9, 20, 140, 6, 26, 35, 17],⟨areaIndex (1,4,7),true,(31931/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[10, 21, 141, 7, 143, 140, 133],⟨areaIndex (4,5,7),true,(2981/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[34, 133, 22, 5, 168, 167, 4],⟨areaIndex (0,1,8),true,(2297/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[35, 134, 23, 6, 39, 160, 3],⟨areaIndex (0,5,8),true,(52129/200000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 135],⟨areaIndex (0,3,4),true,(2276/3125)⟩⟩, .regular ⟨.polynomial 28,[19, 18],⟨areaIndex (0,3,5),true,(46371/62500)⟩⟩,
   .regular ⟨.polynomial 41,[18, 137],⟨areaIndex (1,3,4),true,(141007/200000)⟩⟩, .regular ⟨.polynomial 29,[19, 20],⟨areaIndex (1,3,5),true,(718651/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[148, 21],⟨areaIndex (2,3,5),true,(353233/500000)⟩⟩, .regular ⟨.polynomial 0,[137, 168, 10],⟨areaIndex (3,4,7),false,(58323/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(58323/125000)⟩, ⟨areaIndex (2,3,5),true,(353233/500000)⟩, ⟨areaIndex (1,3,5),true,(718651/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(141007/200000)⟩, ⟨areaIndex (0,3,5),true,(46371/62500)⟩, ⟨areaIndex (0,3,4),true,(2276/3125)⟩,
   ⟨areaIndex (0,5,8),true,(52129/200000)⟩, ⟨areaIndex (0,1,8),true,(2297/20000)⟩, ⟨areaIndex (4,5,7),true,(2981/31250)⟩,
   ⟨areaIndex (1,4,7),true,(31931/125000)⟩, ⟨areaIndex (0,5,7),true,(294733/1000000)⟩, ⟨areaIndex (0,4,7),true,(72329/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 2,[137, 169, 10],⟨areaIndex (3,5,7),false,(61557/125000)⟩⟩, .regular ⟨.polynomial 31,[138, 7, 146],⟨areaIndex (0,3,8),false,(32909/62500)⟩⟩,
   .regular ⟨.polynomial 44,[19, 24, 32],⟨areaIndex (1,3,8),true,(86649/250000)⟩⟩, .regular ⟨.polynomial 42,[19, 153, 33],⟨areaIndex (2,3,8),true,(90627/250000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 34, 145],⟨areaIndex (3,4,7),true,(62681/200000)⟩⟩, .regular ⟨.polynomial 33,[182, 9, 179, 178, 26],⟨areaIndex (0,2,5),true,(192773/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[183, 9, 181, 41, 27],⟨areaIndex (1,2,4),true,(40341/250000)⟩⟩, .regular ⟨.polynomial 5,[184, 9, 181, 42, 28],⟨areaIndex (1,2,5),true,(80743/500000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 161, 168, 165, 140],⟨areaIndex (1,2,3),true,(95827/1000000)⟩⟩, .regular ⟨.polynomial 7,[182, 4, 178, 166, 147],⟨areaIndex (2,3,7),true,(160933/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 155, 30, 159, 147],⟨areaIndex (3,4,8),true,(111863/1000000)⟩⟩, .regular ⟨.polynomial 35,[186, 168, 16, 4, 147],⟨areaIndex (0,2,4),true,(213399/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(213399/1000000)⟩, ⟨areaIndex (3,4,8),true,(111863/1000000)⟩, ⟨areaIndex (2,3,7),true,(160933/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(95827/1000000)⟩, ⟨areaIndex (1,2,5),true,(80743/500000)⟩, ⟨areaIndex (1,2,4),true,(40341/250000)⟩,
   ⟨areaIndex (0,2,5),true,(192773/1000000)⟩, ⟨areaIndex (3,4,7),true,(62681/200000)⟩, ⟨areaIndex (2,3,8),true,(90627/250000)⟩,
   ⟨areaIndex (1,3,8),true,(86649/250000)⟩, ⟨areaIndex (0,3,8),false,(32909/62500)⟩, ⟨areaIndex (3,5,7),false,(61557/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 9,[169, 153, 41, 1, 12],⟨areaIndex (2,4,8),true,(184299/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 154, 163, 8, 28],⟨areaIndex (3,7,8),true,(116949/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 156, 1, 159, 28],⟨areaIndex (3,4,8),true,(56413/500000)⟩⟩, .regular ⟨.polynomial 11,[156, 188, 165, 20, 2, 184, 13],⟨areaIndex (2,4,7),true,(12613/62500)⟩⟩,
   .regular ⟨.polynomial 14,[27, 161, 157, 20, 40, 165, 15],⟨areaIndex (0,4,8),true,(54753/250000)⟩⟩, .regular ⟨.polynomial 38,[26, 162, 158, 19, 39, 166, 16],⟨areaIndex (1,4,8),true,(101911/500000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 159, 163, 29, 38, 26, 18],⟨areaIndex (0,5,8),true,(136549/500000)⟩⟩, .regular ⟨.polynomial 46,[21, 160, 164, 28, 16, 27, 19],⟨areaIndex (1,5,8),true,(265019/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 161, 165, 4, 16, 28, 20],⟨areaIndex (2,5,8),true,(15947/62500)⟩⟩, .regular ⟨.polynomial 18,[194, 162, 26, 171, 9, 7, 155],⟨areaIndex (0,7,8),true,(32797/250000)⟩⟩,
   .regular ⟨.polynomial 19,[171, 0, 189, 8, 26, 163, 160],⟨areaIndex (5,7,8),true,(54233/500000)⟩⟩, .regular ⟨.polynomial 20,[14, 164, 26, 173, 16, 9, 157],⟨areaIndex (1,7,8),true,(107353/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(107353/1000000)⟩, ⟨areaIndex (5,7,8),true,(54233/500000)⟩, ⟨areaIndex (0,7,8),true,(32797/250000)⟩,
   ⟨areaIndex (2,5,8),true,(15947/62500)⟩, ⟨areaIndex (1,5,8),true,(265019/1000000)⟩, ⟨areaIndex (0,5,8),true,(136549/500000)⟩,
   ⟨areaIndex (1,4,8),true,(101911/500000)⟩, ⟨areaIndex (0,4,8),true,(54753/250000)⟩, ⟨areaIndex (2,4,7),true,(12613/62500)⟩,
   ⟨areaIndex (3,4,8),true,(56413/500000)⟩, ⟨areaIndex (3,7,8),true,(116949/1000000)⟩, ⟨areaIndex (2,4,8),true,(184299/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[163, 29, 160],⟨areaIndex (0,1,3),false,(232627/500000)⟩⟩, .regular ⟨.polynomial 22,[194, 3, 11],⟨areaIndex (0,3,8),true,(341137/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[131, 5, 171],⟨areaIndex (2,3,8),false,(8732/15625)⟩⟩, .regular ⟨.polynomial 23,[17, 177, 13],⟨areaIndex (2,3,8),true,(185441/500000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 14, 169],⟨areaIndex (3,4,7),true,(12911/40000)⟩⟩, .regular ⟨.polynomial 25,[174, 15, 6],⟨areaIndex (3,5,7),true,(63683/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[168, 1, 41, 199, 168],⟨areaIndex (0,4,7),false,(693/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[169, 2, 42, 200, 207, 34],⟨areaIndex (1,3,7),true,(134691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[170, 3, 43, 201, 205, 189],⟨areaIndex (2,3,7),true,(163471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[171, 4, 44, 202, 21, 167],⟨areaIndex (2,4,7),false,(90633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, true⟩,[172, 5, 45, 203, 171, 183],⟨areaIndex (3,5,7),false,(236797/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[172, 180, 16, 9, 29, 140],⟨areaIndex (2,5,8),false,(439271/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(439271/1000000)⟩, ⟨areaIndex (3,5,7),false,(236797/500000)⟩, ⟨areaIndex (2,4,7),false,(90633/250000)⟩,
   ⟨areaIndex (2,3,7),true,(163471/1000000)⟩, ⟨areaIndex (1,3,7),true,(134691/1000000)⟩, ⟨areaIndex (0,4,7),false,(693/1600)⟩,
   ⟨areaIndex (3,5,7),true,(63683/200000)⟩, ⟨areaIndex (3,4,7),true,(12911/40000)⟩, ⟨areaIndex (2,3,8),true,(185441/500000)⟩,
   ⟨areaIndex (2,3,8),false,(8732/15625)⟩, ⟨areaIndex (0,3,8),true,(341137/1000000)⟩, ⟨areaIndex (0,1,3),false,(232627/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[173, 181, 17, 10, 41, 185],⟨areaIndex (3,4,8),true,(112997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 23, 187, 4, 214, 213, 44],⟨areaIndex (0,1,7),true,(5453/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[11, 24, 188, 5, 26, 43, 21],⟨areaIndex (0,4,7),true,(30073/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[12, 25, 189, 6, 33, 43, 20],⟨areaIndex (0,5,7),true,(307657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[13, 26, 190, 7, 33, 43, 22],⟨areaIndex (1,4,7),true,(264257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[14, 27, 191, 8, 33, 43, 21],⟨areaIndex (1,5,7),true,(28449/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[15, 28, 192, 9, 194, 191, 184],⟨areaIndex (4,5,7),true,(95649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[43, 184, 29, 6, 219, 218, 5],⟨areaIndex (0,1,8),true,(5777/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[44, 185, 30, 7, 48, 211, 4],⟨areaIndex (0,5,8),true,(68583/250000)⟩⟩, .regular ⟨.polynomial 27,[23, 186],⟨areaIndex (0,3,4),true,(365519/500000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 23],⟨areaIndex (0,3,5),true,(93313/125000)⟩⟩, .regular ⟨.polynomial 0,[185, 216, 8],⟨areaIndex (3,4,7),false,(45517/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(45517/100000)⟩, ⟨areaIndex (0,3,5),true,(93313/125000)⟩, ⟨areaIndex (0,3,4),true,(365519/500000)⟩,
   ⟨areaIndex (0,5,8),true,(68583/250000)⟩, ⟨areaIndex (0,1,8),true,(5777/50000)⟩, ⟨areaIndex (4,5,7),true,(95649/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(28449/100000)⟩, ⟨areaIndex (1,4,7),true,(264257/1000000)⟩, ⟨areaIndex (0,5,7),true,(307657/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(30073/100000)⟩, ⟨areaIndex (0,1,7),true,(5453/50000)⟩, ⟨areaIndex (3,4,8),true,(112997/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[185, 3, 193],⟨areaIndex (0,3,8),false,(512857/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 8, 20],⟨areaIndex (1,3,4),true,(721723/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[186, 9, 21],⟨areaIndex (1,3,7),false,(307309/1000000)⟩⟩, .regular ⟨.polynomial 48,[19, 9, 21],⟨areaIndex (1,3,5),true,(184399/250000)⟩⟩,
   .regular ⟨.polynomial 44,[20, 28, 38],⟨areaIndex (1,3,8),true,(358993/1000000)⟩⟩, .regular ⟨.polynomial 49,[25, 32, 198],⟨areaIndex (2,3,5),true,(359517/500000)⟩⟩,
   .regular ⟨.polynomial 42,[21, 204, 40],⟨areaIndex (2,3,8),true,(18671/50000)⟩⟩, .regular ⟨.polynomial 32,[18, 41, 196],⟨areaIndex (3,4,7),true,(161473/500000)⟩⟩,
   .regular ⟨.polynomial 4,[233, 6, 231, 47, 31],⟨areaIndex (1,2,4),true,(41507/250000)⟩⟩, .regular ⟨.polynomial 5,[234, 5, 231, 48, 32],⟨areaIndex (1,2,5),true,(166593/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 211, 218, 215, 190],⟨areaIndex (1,2,3),true,(96349/1000000)⟩⟩, .regular ⟨.polynomial 7,[232, 3, 228, 216, 197],⟨areaIndex (2,3,7),true,(81759/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(81759/500000)⟩, ⟨areaIndex (1,2,3),true,(96349/1000000)⟩, ⟨areaIndex (1,2,5),true,(166593/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(41507/250000)⟩, ⟨areaIndex (3,4,7),true,(161473/500000)⟩, ⟨areaIndex (2,3,8),true,(18671/50000)⟩,
   ⟨areaIndex (2,3,5),true,(359517/500000)⟩, ⟨areaIndex (1,3,8),true,(358993/1000000)⟩, ⟨areaIndex (1,3,5),true,(184399/250000)⟩,
   ⟨areaIndex (1,3,7),false,(307309/1000000)⟩, ⟨areaIndex (1,3,4),true,(721723/1000000)⟩, ⟨areaIndex (0,3,8),false,(512857/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 8,[14, 205, 34, 209, 197],⟨areaIndex (3,4,8),true,(22657/200000)⟩⟩, .regular ⟨.polynomial 35,[236, 218, 15, 4, 197],⟨areaIndex (0,2,4),true,(108851/500000)⟩⟩,
   .regular ⟨.polynomial 9,[219, 203, 46, 1, 14],⟨areaIndex (2,4,8),true,(24003/125000)⟩⟩, .regular ⟨.polynomial 50,[25, 7, 232, 22, 32],⟨areaIndex (1,3,7),true,(69029/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 205, 214, 8, 30],⟨areaIndex (3,7,8),true,(15599/125000)⟩⟩, .regular ⟨.polynomial 45,[10, 207, 2, 210, 29],⟨areaIndex (3,4,8),true,(3741/31250)⟩⟩,
   .regular ⟨.polynomial 11,[207, 239, 216, 20, 3, 235, 17],⟨areaIndex (2,4,7),true,(209087/1000000)⟩⟩, .regular ⟨.polynomial 14,[28, 212, 208, 20, 45, 216, 32],⟨areaIndex (0,4,8),true,(231407/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 213, 209, 16, 44, 217, 33],⟨areaIndex (1,4,8),true,(43563/200000)⟩⟩, .regular ⟨.polynomial 51,[246, 39, 11, 238, 243, 9, 18],⟨areaIndex (0,2,5),true,(196261/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 211, 215, 31, 44, 27, 22],⟨areaIndex (0,5,8),true,(35707/125000)⟩⟩, .regular ⟨.polynomial 46,[19, 212, 216, 30, 18, 28, 23],⟨areaIndex (1,5,8),true,(35017/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(35017/125000)⟩, ⟨areaIndex (0,5,8),true,(35707/125000)⟩, ⟨areaIndex (0,2,5),true,(196261/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(43563/200000)⟩, ⟨areaIndex (0,4,8),true,(231407/1000000)⟩, ⟨areaIndex (2,4,7),true,(209087/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(3741/31250)⟩, ⟨areaIndex (3,7,8),true,(15599/125000)⟩, ⟨areaIndex (1,3,7),true,(69029/500000)⟩,
   ⟨areaIndex (2,4,8),true,(24003/125000)⟩, ⟨areaIndex (0,2,4),true,(108851/500000)⟩, ⟨areaIndex (3,4,8),true,(22657/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 17,[18, 213, 217, 5, 17, 29, 24],⟨areaIndex (2,5,8),true,(268103/1000000)⟩⟩, .regular ⟨.polynomial 18,[246, 214, 27, 223, 11, 8, 207],⟨areaIndex (0,7,8),true,(134021/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[223, 0, 241, 9, 27, 215, 212],⟨areaIndex (5,7,8),true,(13767/125000)⟩⟩, .regular ⟨.polynomial 20,[16, 216, 25, 225, 18, 10, 209],⟨areaIndex (1,7,8),true,(55659/500000)⟩⟩,
   .regular ⟨.polynomial 21,[215, 30, 212],⟨areaIndex (0,1,3),false,(57817/125000)⟩⟩, .regular ⟨.polynomial 52,[215, 9, 11],⟨areaIndex (0,3,8),false,(497781/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[247, 4, 13],⟨areaIndex (0,3,8),true,(351813/1000000)⟩⟩, .regular ⟨.polynomial 53,[15, 38, 23],⟨areaIndex (1,3,4),true,(725261/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 38, 50],⟨areaIndex (1,3,5),true,(740963/1000000)⟩⟩, .regular ⟨.polynomial 55,[21, 14, 25],⟨areaIndex (2,3,4),true,(695551/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[187, 9, 227],⟨areaIndex (2,3,8),false,(545897/1000000)⟩⟩, .regular ⟨.polynomial 23,[23, 233, 18],⟨areaIndex (2,3,8),true,(38131/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(38131/100000)⟩, ⟨areaIndex (2,3,8),false,(545897/1000000)⟩, ⟨areaIndex (2,3,4),true,(695551/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(740963/1000000)⟩, ⟨areaIndex (1,3,4),true,(725261/1000000)⟩, ⟨areaIndex (0,3,8),true,(351813/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(497781/1000000)⟩, ⟨areaIndex (0,1,3),false,(57817/125000)⟩, ⟨areaIndex (1,7,8),true,(55659/500000)⟩,
   ⟨areaIndex (5,7,8),true,(13767/125000)⟩, ⟨areaIndex (0,7,8),true,(134021/1000000)⟩, ⟨areaIndex (2,5,8),true,(268103/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 24,[18, 19, 225],⟨areaIndex (3,4,7),true,(10547/31250)⟩⟩, .regular ⟨.polynomial 25,[230, 20, 10],⟨areaIndex (3,5,7),true,(40991/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[224, 1, 47, 255, 9, 225],⟨areaIndex (0,1,7),false,(16297/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[225, 2, 48, 256, 225],⟨areaIndex (0,4,7),false,(104599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[226, 3, 49, 257, 264, 8],⟨areaIndex (1,3,7),true,(17441/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[227, 4, 50, 258, 264, 225],⟨areaIndex (1,4,7),false,(79757/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[228, 5, 51, 259, 263, 8],⟨areaIndex (2,3,7),true,(167631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[229, 6, 52, 260, 29, 225],⟨areaIndex (2,4,7),false,(342031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, true⟩,[230, 7, 53, 261, 229, 241],⟨areaIndex (3,5,7),false,(461759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[231, 27, 25, 14, 231],⟨areaIndex (0,4,8),false,(3019/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[231, 239, 23, 15, 24, 199],⟨areaIndex (2,5,8),false,(213951/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[229, 10, 28, 4, 229],⟨areaIndex (2,3,7),false,(322981/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(322981/1000000)⟩, ⟨areaIndex (2,5,8),false,(213951/500000)⟩, ⟨areaIndex (0,4,8),false,(3019/8000)⟩,
   ⟨areaIndex (3,5,7),false,(461759/1000000)⟩, ⟨areaIndex (2,4,7),false,(342031/1000000)⟩, ⟨areaIndex (2,3,7),true,(167631/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(79757/200000)⟩, ⟨areaIndex (1,3,7),true,(17441/125000)⟩, ⟨areaIndex (0,4,7),false,(104599/250000)⟩,
   ⟨areaIndex (0,1,7),false,(16297/62500)⟩, ⟨areaIndex (3,5,7),true,(40991/125000)⟩, ⟨areaIndex (3,4,7),true,(10547/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 31, 246, 5, 273, 272, 52],⟨areaIndex (0,1,7),true,(109819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[14, 32, 247, 6, 35, 51, 29],⟨areaIndex (0,4,7),true,(309363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[15, 33, 248, 7, 41, 18, 29],⟨areaIndex (1,4,7),true,(138601/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[16, 34, 249, 8, 41, 18, 27],⟨areaIndex (1,5,7),true,(299309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[52, 241, 35, 34, 276, 275, 3],⟨areaIndex (0,1,8),true,(116037/1000000)⟩⟩, .regular ⟨.polynomial 28,[27, 26],⟨areaIndex (0,3,5),true,(751007/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[271, 4, 17],⟨areaIndex (0,3,4),true,(739867/1000000)⟩⟩, .regular ⟨.polynomial 0,[241, 272, 5],⟨areaIndex (3,4,7),false,(446537/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 5, 19],⟨areaIndex (1,3,4),true,(377117/500000)⟩⟩, .regular ⟨.polynomial 47,[241, 6, 20],⟨areaIndex (1,3,7),false,(55927/200000)⟩⟩,
   .regular ⟨.polynomial 48,[17, 6, 20],⟨areaIndex (1,3,5),true,(153353/200000)⟩⟩, .regular ⟨.polynomial 44,[18, 31, 42],⟨areaIndex (1,3,8),true,(187819/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(187819/500000)⟩, ⟨areaIndex (1,3,5),true,(153353/200000)⟩, ⟨areaIndex (1,3,7),false,(55927/200000)⟩,
   ⟨areaIndex (1,3,4),true,(377117/500000)⟩, ⟨areaIndex (3,4,7),false,(446537/1000000)⟩, ⟨areaIndex (0,3,4),true,(739867/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(751007/1000000)⟩, ⟨areaIndex (0,1,8),true,(116037/1000000)⟩, ⟨areaIndex (1,5,7),true,(299309/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(138601/500000)⟩, ⟨areaIndex (0,4,7),true,(309363/1000000)⟩, ⟨areaIndex (0,1,7),true,(109819/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 56,[17, 41, 23],⟨areaIndex (2,3,4),true,(357111/500000)⟩⟩, .regular ⟨.polynomial 49,[25, 36, 254],⟨areaIndex (2,3,5),true,(742413/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 260, 45],⟨areaIndex (2,3,8),true,(385423/1000000)⟩⟩, .regular ⟨.polynomial 4,[288, 6, 286, 52, 34],⟨areaIndex (1,2,4),true,(173659/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[289, 5, 286, 53, 35],⟨areaIndex (1,2,5),true,(86771/500000)⟩⟩, .regular ⟨.polynomial 34,[1, 266, 273, 4, 245],⟨areaIndex (1,2,3),true,(99469/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[287, 29, 283, 5, 252],⟨areaIndex (2,3,7),true,(169677/1000000)⟩⟩, .regular ⟨.polynomial 57,[282, 256, 17, 257, 21],⟨areaIndex (4,5,7),true,(49579/500000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 257, 49, 50, 12],⟨areaIndex (2,4,8),true,(51201/250000)⟩⟩, .regular ⟨.polynomial 50,[20, 32, 286, 18, 29],⟨areaIndex (1,3,7),true,(75101/500000)⟩⟩,
   .regular ⟨.polynomial 58,[28, 22, 0, 51, 33],⟨areaIndex (1,2,7),false,(144287/500000)⟩⟩, .regular ⟨.polynomial 36,[4, 260, 269, 34, 27],⟨areaIndex (3,7,8),true,(27581/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(27581/200000)⟩, ⟨areaIndex (1,2,7),false,(144287/500000)⟩, ⟨areaIndex (1,3,7),true,(75101/500000)⟩,
   ⟨areaIndex (2,4,8),true,(51201/250000)⟩, ⟨areaIndex (4,5,7),true,(49579/500000)⟩, ⟨areaIndex (2,3,7),true,(169677/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(99469/1000000)⟩, ⟨areaIndex (1,2,5),true,(86771/500000)⟩, ⟨areaIndex (1,2,4),true,(173659/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(385423/1000000)⟩, ⟨areaIndex (2,3,5),true,(742413/1000000)⟩, ⟨areaIndex (2,3,4),true,(357111/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[9, 262, 3, 265, 25],⟨areaIndex (3,4,8),true,(128279/1000000)⟩⟩, .regular ⟨.polynomial 11,[262, 294, 271, 18, 4, 290, 43],⟨areaIndex (2,4,7),true,(219457/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[24, 267, 263, 20, 48, 271, 29],⟨areaIndex (0,4,8),true,(120277/500000)⟩⟩, .regular ⟨.polynomial 38,[24, 268, 264, 16, 47, 272, 30],⟨areaIndex (1,4,8),true,(116339/500000)⟩⟩,
   .regular ⟨.polynomial 59,[301, 39, 12, 293, 299, 9, 18],⟨areaIndex (0,2,4),true,(3658/15625)⟩⟩, .regular ⟨.polynomial 51,[302, 39, 12, 294, 299, 10, 19],⟨areaIndex (0,2,5),true,(223207/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[303, 41, 12, 28, 302, 4, 36],⟨areaIndex (0,2,3),true,(9561/40000)⟩⟩, .regular ⟨.polynomial 16,[25, 268, 272, 29, 48, 11, 23],⟨areaIndex (0,5,8),true,(149483/500000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 269, 273, 29, 20, 12, 24],⟨areaIndex (1,5,8),true,(7521/25000)⟩⟩, .regular ⟨.polynomial 17,[19, 270, 274, 7, 18, 13, 25],⟨areaIndex (2,5,8),true,(57183/200000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 271, 27, 280, 5, 10, 264],⟨areaIndex (0,7,8),true,(141819/1000000)⟩⟩, .regular ⟨.polynomial 19,[280, 0, 298, 11, 29, 272, 269],⟨areaIndex (5,7,8),true,(2823/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(2823/25000)⟩, ⟨areaIndex (0,7,8),true,(141819/1000000)⟩, ⟨areaIndex (2,5,8),true,(57183/200000)⟩,
   ⟨areaIndex (1,5,8),true,(7521/25000)⟩, ⟨areaIndex (0,5,8),true,(149483/500000)⟩, ⟨areaIndex (0,2,3),true,(9561/40000)⟩,
   ⟨areaIndex (0,2,5),true,(223207/1000000)⟩, ⟨areaIndex (0,2,4),true,(3658/15625)⟩, ⟨areaIndex (1,4,8),true,(116339/500000)⟩,
   ⟨areaIndex (0,4,8),true,(120277/500000)⟩, ⟨areaIndex (2,4,7),true,(219457/1000000)⟩, ⟨areaIndex (3,4,8),true,(128279/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 61,[45, 301, 26],⟨areaIndex (0,1,3),false,(447387/1000000)⟩⟩, .regular ⟨.polynomial 22,[302, 2, 13],⟨areaIndex (0,3,8),true,(93181/250000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 44, 12],⟨areaIndex (1,2,4),false,(233951/500000)⟩⟩, .regular ⟨.polynomial 53,[17, 36, 50],⟨areaIndex (1,3,4),true,(191227/250000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 36, 50],⟨areaIndex (1,3,5),true,(777439/1000000)⟩⟩, .regular ⟨.polynomial 55,[22, 15, 52],⟨areaIndex (2,3,4),true,(363319/500000)⟩⟩,
   .regular ⟨.polynomial 43,[243, 8, 283],⟨areaIndex (2,3,8),false,(105617/200000)⟩⟩, .regular ⟨.polynomial 24,[18, 19, 280],⟨areaIndex (3,4,7),true,(22449/62500)⟩⟩,
   .regular ⟨.polynomial 25,[285, 20, 8],⟨areaIndex (3,5,7),true,(13753/40000)⟩⟩, .regular ⟨.polynomial 63,[3],⟨areaIndex (2,4,5),false,(136681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[280, 2, 44, 311, 280],⟨areaIndex (0,4,7),false,(99179/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[281, 3, 45, 312, 320, 29, 31],⟨areaIndex (1,2,7),true,(104193/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(104193/1000000)⟩, ⟨areaIndex (0,4,7),false,(99179/250000)⟩, ⟨areaIndex (2,4,5),false,(136681/500000)⟩,
   ⟨areaIndex (3,5,7),true,(13753/40000)⟩, ⟨areaIndex (3,4,7),true,(22449/62500)⟩, ⟨areaIndex (2,3,8),false,(105617/200000)⟩,
   ⟨areaIndex (2,3,4),true,(363319/500000)⟩, ⟨areaIndex (1,3,5),true,(777439/1000000)⟩, ⟨areaIndex (1,3,4),true,(191227/250000)⟩,
   ⟨areaIndex (1,2,4),false,(233951/500000)⟩, ⟨areaIndex (0,3,8),true,(93181/250000)⟩, ⟨areaIndex (0,1,3),false,(447387/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[282, 4, 46, 313, 319, 280],⟨areaIndex (1,4,7),false,(186623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[283, 5, 47, 314, 18, 7],⟨areaIndex (2,3,7),true,(180741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,5, false⟩,[284, 6, 48, 315, 20, 251, 4],⟨areaIndex (2,5,7),false,(359373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[285, 26, 24, 13, 285],⟨areaIndex (0,4,8),false,(347897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[285, 293, 20, 14, 285],⟨areaIndex (0,5,8),false,(82893/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[286, 294, 21, 15, 23, 254],⟨areaIndex (2,5,8),false,(201753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,4, false⟩,[286, 10, 51, 32, 38, 284],⟨areaIndex (2,4,7),false,(304549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[285, 11, 29, 5, 285],⟨areaIndex (2,3,7),false,(290931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 32, 302, 6, 329, 328, 51],⟨areaIndex (0,1,7),true,(27779/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[14, 33, 303, 7, 28, 50, 30],⟨areaIndex (0,4,7),true,(40673/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[15, 34, 304, 8, 28, 52, 26],⟨areaIndex (0,5,7),true,(68417/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[16, 35, 305, 9, 43, 19, 31],⟨areaIndex (1,4,7),true,(148991/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(148991/500000)⟩, ⟨areaIndex (0,5,7),true,(68417/200000)⟩, ⟨areaIndex (0,4,7),true,(40673/125000)⟩,
   ⟨areaIndex (0,1,7),true,(27779/250000)⟩, ⟨areaIndex (2,3,7),false,(290931/1000000)⟩, ⟨areaIndex (2,4,7),false,(304549/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(201753/500000)⟩, ⟨areaIndex (0,5,8),false,(82893/200000)⟩, ⟨areaIndex (0,4,8),false,(347897/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(359373/1000000)⟩, ⟨areaIndex (2,3,7),true,(180741/1000000)⟩, ⟨areaIndex (1,4,7),false,(186623/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[17, 36, 306, 10, 43, 19, 27],⟨areaIndex (1,5,7),true,(323461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[53, 298, 37, 36, 333, 332, 4],⟨areaIndex (0,1,8),true,(11669/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,7, true⟩,[54, 299, 38, 37, 327, 15],⟨areaIndex (0,7,8),false,(180757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,7, true⟩,[55, 300, 39, 38, 41, 14],⟨areaIndex (1,7,8),false,(39251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, true⟩,[56, 301, 40, 39, 294, 8],⟨areaIndex (2,3,8),false,(261119/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[57, 302, 41, 40, 23, 39],⟨areaIndex (2,4,8),true,(214381/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[331, 8, 22],⟨areaIndex (0,3,4),true,(24299/31250)⟩⟩, .regular ⟨.polynomial 0,[301, 332, 9],⟨areaIndex (3,4,7),false,(107629/250000)⟩⟩,
   .regular ⟨.polynomial 2,[333, 9, 23],⟨areaIndex (0,3,5),true,(77891/100000)⟩⟩, .regular ⟨.polynomial 47,[47, 9, 25],⟨areaIndex (1,3,4),true,(100921/125000)⟩⟩,
   .regular ⟨.polynomial 47,[302, 10, 26],⟨areaIndex (1,3,7),false,(9487/40000)⟩⟩, .regular ⟨.polynomial 48,[49, 10, 26],⟨areaIndex (1,3,5),true,(51093/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(51093/62500)⟩, ⟨areaIndex (1,3,7),false,(9487/40000)⟩, ⟨areaIndex (1,3,4),true,(100921/125000)⟩,
   ⟨areaIndex (0,3,5),true,(77891/100000)⟩, ⟨areaIndex (3,4,7),false,(107629/250000)⟩, ⟨areaIndex (0,3,4),true,(24299/31250)⟩,
   ⟨areaIndex (2,4,8),true,(214381/1000000)⟩, ⟨areaIndex (2,3,8),false,(261119/500000)⟩, ⟨areaIndex (1,7,8),false,(39251/250000)⟩,
   ⟨areaIndex (0,7,8),false,(180757/1000000)⟩, ⟨areaIndex (0,1,8),true,(11669/100000)⟩, ⟨areaIndex (1,5,7),true,(323461/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 56,[22, 46, 28],⟨areaIndex (2,3,4),true,(379691/500000)⟩⟩, .regular ⟨.polynomial 42,[23, 319, 49],⟨areaIndex (2,3,8),true,(205823/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 50, 311],⟨areaIndex (3,4,8),false,(199611/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 50, 312],⟨areaIndex (3,7,8),false,(209237/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[349, 6, 347, 58, 37],⟨areaIndex (0,1,3),true,(182933/1000000)⟩⟩, .regular ⟨.polynomial 4,[350, 7, 348, 59, 40],⟨areaIndex (1,2,4),true,(95661/500000)⟩⟩,
   .regular ⟨.polynomial 5,[351, 6, 348, 60, 41],⟨areaIndex (1,2,5),true,(190611/1000000)⟩⟩, .regular ⟨.polynomial 34,[1, 328, 335, 6, 307],⟨areaIndex (1,2,3),true,(26627/250000)⟩⟩,
   .regular ⟨.polynomial 64,[1, 326, 32, 46, 29],⟨areaIndex (1,2,8),true,(66111/500000)⟩⟩, .regular ⟨.polynomial 35,[352, 8, 14, 3, 313],⟨areaIndex (0,2,4),true,(32007/125000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 320, 345, 16, 30],⟨areaIndex (2,4,5),true,(125757/1000000)⟩⟩, .regular ⟨.polynomial 66,[16, 320, 25, 58, 15],⟨areaIndex (0,4,8),true,(264923/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(264923/1000000)⟩, ⟨areaIndex (2,4,5),true,(125757/1000000)⟩, ⟨areaIndex (0,2,4),true,(32007/125000)⟩,
   ⟨areaIndex (1,2,8),true,(66111/500000)⟩, ⟨areaIndex (1,2,3),true,(26627/250000)⟩, ⟨areaIndex (1,2,5),true,(190611/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(95661/500000)⟩, ⟨areaIndex (0,1,3),true,(182933/1000000)⟩, ⟨areaIndex (3,7,8),false,(209237/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(199611/1000000)⟩, ⟨areaIndex (2,3,8),true,(205823/500000)⟩, ⟨areaIndex (2,3,4),true,(379691/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 67,[27, 330, 49, 36, 20],⟨areaIndex (0,2,7),true,(79967/500000)⟩⟩, .regular ⟨.polynomial 50,[28, 41, 350, 25, 38],⟨areaIndex (1,3,7),true,(170457/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[1, 323, 28, 332, 31],⟨areaIndex (0,7,8),true,(148201/1000000)⟩⟩, .regular ⟨.polynomial 68,[2, 324, 29, 333, 24],⟨areaIndex (2,4,7),true,(249697/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[40, 44, 2, 0, 39],⟨areaIndex (2,3,7),true,(214301/1000000)⟩⟩, .regular ⟨.polynomial 69,[41, 326, 29, 335, 34],⟨areaIndex (1,7,8),true,(30703/250000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 327, 336, 46, 14],⟨areaIndex (2,4,7),true,(127449/500000)⟩⟩, .regular ⟨.polynomial 36,[2, 328, 337, 47, 36],⟨areaIndex (3,7,8),true,(43781/250000)⟩⟩,
   .regular ⟨.polynomial 70,[30, 338, 5, 11, 28],⟨areaIndex (0,2,8),true,(24241/125000)⟩⟩, .regular ⟨.polynomial 71,[0, 330, 9, 339, 30],⟨areaIndex (2,4,8),true,(2951/12500)⟩⟩,
   .regular ⟨.polynomial 72,[56, 332, 10, 335, 41],⟨areaIndex (3,4,8),true,(71539/500000)⟩⟩, .regular ⟨.polynomial 73,[57, 332, 8, 0, 19],⟨areaIndex (0,4,8),true,(133503/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(133503/500000)⟩, ⟨areaIndex (3,4,8),true,(71539/500000)⟩, ⟨areaIndex (2,4,8),true,(2951/12500)⟩,
   ⟨areaIndex (0,2,8),true,(24241/125000)⟩, ⟨areaIndex (3,7,8),true,(43781/250000)⟩, ⟨areaIndex (2,4,7),true,(127449/500000)⟩,
   ⟨areaIndex (1,7,8),true,(30703/250000)⟩, ⟨areaIndex (2,3,7),true,(214301/1000000)⟩, ⟨areaIndex (2,4,7),true,(249697/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(148201/1000000)⟩, ⟨areaIndex (1,3,7),true,(170457/1000000)⟩, ⟨areaIndex (0,2,7),true,(79967/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 45,[22, 334, 2, 337, 42],⟨areaIndex (3,4,8),true,(149287/1000000)⟩⟩, .regular ⟨.polynomial 74,[23, 334, 343, 0, 21],⟨areaIndex (2,4,8),true,(249319/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[339, 335, 6, 336, 23],⟨areaIndex (5,7,8),true,(3123/25000)⟩⟩, .regular ⟨.polynomial 76,[55, 372, 8, 22, 10, 370, 329],⟨areaIndex (0,1,7),true,(29519/250000)⟩⟩,
   .regular ⟨.polynomial 77,[18, 10, 2, 0, 4, 52, 51],⟨areaIndex (0,2,8),true,(237659/1000000)⟩⟩, .regular ⟨.polynomial 78,[34, 347, 57, 0, 366, 3, 36],⟨areaIndex (0,4,7),true,(86581/250000)⟩⟩,
   .regular ⟨.polynomial 59,[375, 58, 24, 367, 373, 13, 31],⟨areaIndex (0,2,4),true,(31133/100000)⟩⟩, .regular ⟨.polynomial 51,[376, 58, 24, 368, 373, 14, 32],⟨areaIndex (0,2,5),true,(293591/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[377, 60, 24, 2, 27, 13, 55],⟨areaIndex (0,2,3),true,(1253/4000)⟩⟩, .regular ⟨.polynomial 18,[335, 42, 0, 342, 2, 13, 351],⟨areaIndex (0,3,4),false,(790619/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[336, 43, 1, 343, 39, 352, 14],⟨areaIndex (0,2,4),false,(318261/1000000)⟩⟩, .regular ⟨.polynomial 79,[308, 44, 38, 353, 3, 15, 2],⟨areaIndex (5,7,8),false,(127991/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(127991/1000000)⟩, ⟨areaIndex (0,2,4),false,(318261/1000000)⟩, ⟨areaIndex (0,3,4),false,(790619/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(1253/4000)⟩, ⟨areaIndex (0,2,5),true,(293591/1000000)⟩, ⟨areaIndex (0,2,4),true,(31133/100000)⟩,
   ⟨areaIndex (0,4,7),true,(86581/250000)⟩, ⟨areaIndex (0,2,8),true,(237659/1000000)⟩, ⟨areaIndex (0,1,7),true,(29519/250000)⟩,
   ⟨areaIndex (5,7,8),true,(3123/25000)⟩, ⟨areaIndex (2,4,8),true,(249319/1000000)⟩, ⟨areaIndex (3,4,8),true,(149287/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 79,[3, 9, 39, 354, 4, 16, 309],⟨areaIndex (0,7,8),true,(11231/62500)⟩⟩, .regular ⟨.polynomial 79,[310, 46, 4, 10, 5, 17, 40],⟨areaIndex (2,7,8),false,(18847/200000)⟩⟩,
   .regular ⟨.polynomial 80,[27, 1, 6, 347, 3, 2, 0],⟨areaIndex (0,4,5),true,(48641/500000)⟩⟩, .regular ⟨.polynomial 19,[356, 2, 0, 19, 42, 348, 3],⟨areaIndex (0,3,4),true,(414821/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(414821/500000)⟩, ⟨areaIndex (0,4,5),true,(48641/500000)⟩, ⟨areaIndex (2,7,8),false,(18847/200000)⟩,
   ⟨areaIndex (0,7,8),true,(11231/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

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
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  exact false_of_endpoints (l := 0) (u := 6)
    (index := areaIndex (0,3,4)) (low := (414821/500000))
    (high := (790619/1000000)) hb29
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RpppStage0
