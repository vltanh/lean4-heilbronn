module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmpStage0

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(130330263809/157000000000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,5),false,(299233/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,4),false,(299233/1000000)⟩, ⟨areaIndex (0,1,3),false,(377188576001/500000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(94218092377/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (94218092377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 4 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 3 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 8 1 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 8 0 1 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 0 1 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,4,5)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,1,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,3,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,4,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 7 0 1 3 4

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 3 8 0 2 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 8 1 2 3 4

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 9 0 1 4 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 9 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,7,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .affine (0,1,3,4)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,1,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,8,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,3,4,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,3,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,4,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 25, 14],⟨areaIndex (1,3,8),false,(708341/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 23, 21],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 21, 16],⟨areaIndex (2,3,8),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 3,[48, 32, 47, 37, 10],⟨areaIndex (1,2,4),true,(12427/125000)⟩⟩,
   .regular ⟨.polynomial 4,[27, 22, 26, 23, 1],⟨areaIndex (2,4,7),true,(107071/1000000)⟩⟩, .regular ⟨.polynomial 5,[39, 20, 33, 28, 8],⟨areaIndex (2,3,7),true,(101179/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 22, 42, 35, 8],⟨areaIndex (0,3,4),true,(316309/1000000)⟩⟩, .regular ⟨.polynomial 6,[51, 23, 43, 36, 11],⟨areaIndex (1,4,5),true,(111497/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[49, 24, 44, 31, 12],⟨areaIndex (2,4,5),true,(137961/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 24, 38, 4, 10],⟨areaIndex (1,4,7),true,(118183/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[39, 18, 0, 24, 8],⟨areaIndex (1,4,8),true,(55709/500000)⟩⟩, .regular ⟨.polynomial 10,[34, 19, 6, 25, 9],⟨areaIndex (2,4,8),true,(21797/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(21797/200000)⟩, ⟨areaIndex (1,4,8),true,(55709/500000)⟩, ⟨areaIndex (1,4,7),true,(118183/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(137961/1000000)⟩, ⟨areaIndex (1,4,5),true,(111497/1000000)⟩, ⟨areaIndex (0,3,4),true,(316309/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(101179/1000000)⟩, ⟨areaIndex (2,4,7),true,(107071/1000000)⟩, ⟨areaIndex (1,2,4),true,(12427/125000)⟩,
   ⟨areaIndex (2,3,8),false,(170893/250000)⟩, ⟨areaIndex (3,4,7),false,(170893/250000)⟩, ⟨areaIndex (1,3,8),false,(708341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[20, 46, 30, 41, 0, 40, 11],⟨areaIndex (2,4,7),true,(29631/250000)⟩⟩, .regular ⟨.polynomial 12,[24, 54, 48, 36, 50, 0, 13],⟨areaIndex (0,3,7),true,(56069/500000)⟩⟩,
   .regular ⟨.polynomial 13,[43, 32, 29, 45, 42, 2, 11],⟨areaIndex (1,4,7),true,(37031/250000)⟩⟩, .regular ⟨.polynomial 14,[59, 28, 51, 42, 58, 29, 17],⟨areaIndex (0,3,8),true,(148453/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[45, 51, 9, 40, 60, 27, 23],⟨areaIndex (4,7,9),true,(138411/1000000)⟩⟩, .regular ⟨.polynomial 16,[59, 3, 45],⟨areaIndex (0,1,3),true,(149069/500000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 20, 34],⟨areaIndex (1,3,5),false,(457287/500000)⟩⟩, .regular ⟨.polynomial 18,[13, 37, 31],⟨areaIndex (2,3,8),true,(287179/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 37, 3],⟨areaIndex (2,4,9),true,(69987/200000)⟩⟩, .regular ⟨.polynomial 20,[37],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 21,[45],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 21,[14],⟨areaIndex (2,3,4),false,(862039/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(862039/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,4,9),true,(69987/200000)⟩, ⟨areaIndex (2,3,8),true,(287179/1000000)⟩, ⟨areaIndex (1,3,5),false,(457287/500000)⟩,
   ⟨areaIndex (0,1,3),true,(149069/500000)⟩, ⟨areaIndex (4,7,9),true,(138411/1000000)⟩, ⟨areaIndex (0,3,8),true,(148453/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(37031/250000)⟩, ⟨areaIndex (0,3,7),true,(56069/500000)⟩, ⟨areaIndex (2,4,7),true,(29631/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[31, 52, 10, 66, 62, 54, 45],⟨areaIndex (2,7,9),true,(11593/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[30, 0, 60, 64, 9, 5, 35],⟨areaIndex (3,7,8),true,(32071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[29, 41, 11, 54, 56, 47, 5],⟨areaIndex (2,7,9),true,(119717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[3, 42, 14, 21, 3],⟨areaIndex (3,4,7),false,(20073/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[4, 42, 16, 8, 73, 10, 72],⟨areaIndex (0,1,8),true,(7697/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[5, 43, 17, 9, 5],⟨areaIndex (2,3,8),false,(330027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 4, 48, 24, 75, 12, 1],⟨areaIndex (0,1,7),true,(5061/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 5, 49, 25, 27, 60, 20],⟨areaIndex (1,4,7),true,(2906/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[4, 40, 6, 46, 14, 76, 1],⟨areaIndex (0,1,8),true,(136547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[5, 41, 7, 47, 62, 1],⟨areaIndex (1,4,8),true,(128387/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 20, 62],⟨areaIndex (0,1,3),true,(331663/1000000)⟩⟩, .regular ⟨.polynomial 23,[38, 63, 3],⟨areaIndex (3,4,7),false,(615357/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(615357/1000000)⟩, ⟨areaIndex (0,1,3),true,(331663/1000000)⟩, ⟨areaIndex (1,4,8),true,(128387/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(136547/1000000)⟩, ⟨areaIndex (1,4,7),true,(2906/15625)⟩, ⟨areaIndex (0,1,7),true,(5061/40000)⟩,
   ⟨areaIndex (2,3,8),false,(330027/500000)⟩, ⟨areaIndex (0,1,8),true,(7697/62500)⟩, ⟨areaIndex (3,4,7),false,(20073/31250)⟩,
   ⟨areaIndex (2,7,9),true,(119717/1000000)⟩, ⟨areaIndex (3,7,8),true,(32071/250000)⟩, ⟨areaIndex (2,7,9),true,(11593/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 0,[39, 2, 50],⟨areaIndex (1,3,8),false,(336477/500000)⟩⟩, .regular ⟨.polynomial 24,[31, 55, 11],⟨areaIndex (2,3,8),true,(322463/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[52, 12, 46],⟨areaIndex (3,4,7),true,(78571/250000)⟩⟩, .regular ⟨.polynomial 26,[4, 31, 82, 68, 20],⟨areaIndex (0,1,4),true,(27923/250000)⟩⟩,
   .regular ⟨.polynomial 27,[74, 31, 73, 63, 18],⟨areaIndex (1,2,4),true,(6707/62500)⟩⟩, .regular ⟨.polynomial 28,[44, 19, 75, 57, 64],⟨areaIndex (1,3,5),false,(222937/250000)⟩⟩,
   .regular ⟨.polynomial 5,[76, 3, 70, 65, 45],⟨areaIndex (2,3,7),true,(6553/62500)⟩⟩, .regular ⟨.polynomial 6,[3, 59, 79, 72, 47],⟨areaIndex (1,4,5),true,(2837/25000)⟩⟩,
   .regular ⟨.polynomial 7,[85, 60, 80, 67, 21],⟨areaIndex (0,3,4),true,(382731/1000000)⟩⟩, .regular ⟨.polynomial 9,[74, 53, 13, 59, 9],⟨areaIndex (1,4,8),true,(2094/15625)⟩⟩,
   .regular ⟨.polynomial 10,[69, 54, 33, 60, 10],⟨areaIndex (2,4,8),true,(61399/500000)⟩⟩, .regular ⟨.polynomial 11,[55, 81, 65, 76, 0, 75, 10],⟨areaIndex (2,4,7),true,(63333/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(63333/500000)⟩, ⟨areaIndex (2,4,8),true,(61399/500000)⟩, ⟨areaIndex (1,4,8),true,(2094/15625)⟩,
   ⟨areaIndex (0,3,4),true,(382731/1000000)⟩, ⟨areaIndex (1,4,5),true,(2837/25000)⟩, ⟨areaIndex (2,3,7),true,(6553/62500)⟩,
   ⟨areaIndex (1,3,5),false,(222937/250000)⟩, ⟨areaIndex (1,2,4),true,(6707/62500)⟩, ⟨areaIndex (0,1,4),true,(27923/250000)⟩,
   ⟨areaIndex (3,4,7),true,(78571/250000)⟩, ⟨areaIndex (2,3,8),true,(322463/1000000)⟩, ⟨areaIndex (1,3,8),false,(336477/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 12,[59, 89, 83, 71, 85, 0, 48],⟨areaIndex (0,3,7),true,(2261/20000)⟩⟩, .regular ⟨.polynomial 29,[14, 1, 4, 81, 9, 6, 52],⟨areaIndex (0,2,7),true,(49933/500000)⟩⟩,
   .regular ⟨.polynomial 30,[91, 63, 86, 12, 90, 64, 27],⟨areaIndex (0,3,8),true,(183537/1000000)⟩⟩, .regular ⟨.polynomial 31,[85, 59, 80, 69, 10, 25, 27],⟨areaIndex (1,7,8),true,(25401/250000)⟩⟩,
   .regular ⟨.polynomial 15,[81, 87, 7, 76, 12, 63, 59],⟨areaIndex (4,7,9),true,(147343/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 88, 89, 77, 96, 0, 59],⟨areaIndex (5,7,9),true,(54983/500000)⟩⟩,
   .regular ⟨.polynomial 33,[77, 0, 70, 27, 45, 65, 32],⟨areaIndex (4,7,9),true,(169969/1000000)⟩⟩, .regular ⟨.polynomial 16,[24, 6, 83],⟨areaIndex (0,1,3),true,(13303/40000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 91, 29],⟨areaIndex (0,2,9),true,(312583/1000000)⟩⟩, .regular ⟨.polynomial 35,[33, 10, 71],⟨areaIndex (2,3,8),false,(646241/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 76, 32],⟨areaIndex (2,3,8),true,(81533/250000)⟩⟩, .regular ⟨.polynomial 19,[11, 32, 4],⟨areaIndex (2,4,9),true,(13011/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(13011/31250)⟩, ⟨areaIndex (2,3,8),true,(81533/250000)⟩, ⟨areaIndex (2,3,8),false,(646241/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(312583/1000000)⟩, ⟨areaIndex (0,1,3),true,(13303/40000)⟩, ⟨areaIndex (4,7,9),true,(169969/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(54983/500000)⟩, ⟨areaIndex (4,7,9),true,(147343/1000000)⟩, ⟨areaIndex (1,7,8),true,(25401/250000)⟩,
   ⟨areaIndex (0,3,8),true,(183537/1000000)⟩, ⟨areaIndex (0,2,7),true,(49933/500000)⟩, ⟨areaIndex (0,3,7),true,(2261/20000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[67, 88, 11, 29, 3, 90, 81],⟨areaIndex (2,7,9),true,(12007/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[66, 0, 96, 11, 10, 2, 71],⟨areaIndex (3,7,8),true,(2186/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[65, 23, 30, 90, 92, 83, 2],⟨areaIndex (2,7,9),true,(3957/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[39, 77, 16, 4, 97, 66],⟨areaIndex (1,3,8),false,(82553/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 2, 82, 21, 109, 8, 31],⟨areaIndex (0,1,7),true,(67271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[7, 3, 83, 22, 24, 94, 19],⟨areaIndex (1,4,7),true,(24631/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[30, 74, 4, 80, 10, 26, 1],⟨areaIndex (0,1,8),true,(148527/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 75],⟨areaIndex (1,3,4),true,(350727/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 19, 96],⟨areaIndex (0,1,3),true,(21287/62500)⟩⟩, .regular ⟨.polynomial 23,[72, 97, 3],⟨areaIndex (3,4,7),false,(604293/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[27, 88, 8],⟨areaIndex (2,3,8),true,(42219/125000)⟩⟩, .regular ⟨.polynomial 25,[85, 9, 79],⟨areaIndex (3,4,7),true,(20369/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(20369/62500)⟩, ⟨areaIndex (2,3,8),true,(42219/125000)⟩, ⟨areaIndex (3,4,7),false,(604293/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(21287/62500)⟩, ⟨areaIndex (1,3,4),true,(350727/500000)⟩, ⟨areaIndex (0,1,8),true,(148527/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(24631/125000)⟩, ⟨areaIndex (0,1,7),true,(67271/500000)⟩, ⟨areaIndex (1,3,8),false,(82553/125000)⟩,
   ⟨areaIndex (2,7,9),true,(3957/31250)⟩, ⟨areaIndex (3,7,8),true,(2186/15625)⟩, ⟨areaIndex (2,7,9),true,(12007/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[3, 28, 115, 4, 30],⟨areaIndex (0,1,4),true,(7281/62500)⟩⟩, .regular ⟨.polynomial 5,[107, 1, 101, 96, 76],⟨areaIndex (2,3,7),true,(13257/125000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 90, 110, 6, 78],⟨areaIndex (1,4,5),true,(57567/500000)⟩⟩, .regular ⟨.polynomial 9,[7, 83, 9, 89, 5],⟨areaIndex (1,4,8),true,(69139/500000)⟩⟩,
   .regular ⟨.polynomial 10,[99, 84, 28, 90, 6],⟨areaIndex (2,4,8),true,(126299/1000000)⟩⟩, .regular ⟨.polynomial 11,[85, 111, 95, 9, 0, 105, 13],⟨areaIndex (2,4,7),true,(129659/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[89, 119, 113, 101, 115, 0, 78],⟨areaIndex (0,3,7),true,(22677/200000)⟩⟩, .regular ⟨.polynomial 29,[10, 1, 34, 111, 6, 5, 82],⟨areaIndex (0,2,7),true,(102991/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[121, 93, 116, 9, 120, 94, 57],⟨areaIndex (0,3,8),true,(23523/125000)⟩⟩, .regular ⟨.polynomial 31,[115, 89, 13, 99, 40, 19, 57],⟨areaIndex (1,7,8),true,(25781/250000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 117, 118, 106, 125, 27, 88],⟨areaIndex (5,7,9),true,(14689/125000)⟩⟩, .regular ⟨.polynomial 33,[106, 0, 99, 20, 74, 94, 61],⟨areaIndex (4,7,9),true,(35981/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(35981/200000)⟩, ⟨areaIndex (5,7,9),true,(14689/125000)⟩, ⟨areaIndex (1,7,8),true,(25781/250000)⟩,
   ⟨areaIndex (0,3,8),true,(23523/125000)⟩, ⟨areaIndex (0,2,7),true,(102991/1000000)⟩, ⟨areaIndex (0,3,7),true,(22677/200000)⟩,
   ⟨areaIndex (2,4,7),true,(129659/1000000)⟩, ⟨areaIndex (2,4,8),true,(126299/1000000)⟩, ⟨areaIndex (1,4,8),true,(69139/500000)⟩,
   ⟨areaIndex (1,4,5),true,(57567/500000)⟩, ⟨areaIndex (2,3,7),true,(13257/125000)⟩, ⟨areaIndex (0,1,4),true,(7281/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[19, 5, 112],⟨areaIndex (0,1,3),true,(340927/1000000)⟩⟩, .regular ⟨.polynomial 35,[61, 8, 99],⟨areaIndex (2,3,8),false,(32137/50000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 104, 24],⟨areaIndex (2,3,8),true,(4237/12500)⟩⟩, .regular ⟨.polynomial 19,[9, 24, 3],⟨areaIndex (2,4,9),true,(109047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[93, 25, 123, 8, 7, 1, 98],⟨areaIndex (3,7,8),true,(71663/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[92, 17, 23, 117, 119, 110, 1],⟨areaIndex (2,7,9),true,(128687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[66, 104, 13, 3, 124, 93],⟨areaIndex (1,3,8),false,(82099/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 2, 109, 17, 136, 6, 24],⟨areaIndex (0,1,7),true,(27607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[6, 3, 110, 18, 51, 24, 16],⟨areaIndex (1,4,7),true,(198389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[23, 101, 4, 107, 8, 20, 1],⟨areaIndex (0,1,8),true,(3087/20000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 102],⟨areaIndex (1,3,4),true,(351487/500000)⟩⟩, .regular ⟨.polynomial 22,[3, 16, 123],⟨areaIndex (0,1,3),true,(17221/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(17221/50000)⟩, ⟨areaIndex (1,3,4),true,(351487/500000)⟩, ⟨areaIndex (0,1,8),true,(3087/20000)⟩,
   ⟨areaIndex (1,4,7),true,(198389/1000000)⟩, ⟨areaIndex (0,1,7),true,(27607/200000)⟩, ⟨areaIndex (1,3,8),false,(82099/125000)⟩,
   ⟨areaIndex (2,7,9),true,(128687/1000000)⟩, ⟨areaIndex (3,7,8),true,(71663/500000)⟩, ⟨areaIndex (2,4,9),true,(109047/250000)⟩,
   ⟨areaIndex (2,3,8),true,(4237/12500)⟩, ⟨areaIndex (2,3,8),false,(32137/50000)⟩, ⟨areaIndex (0,1,3),true,(340927/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[99, 124, 3],⟨areaIndex (3,4,7),false,(75369/125000)⟩⟩, .regular ⟨.polynomial 24,[23, 115, 8],⟨areaIndex (2,3,8),true,(171191/500000)⟩⟩,
   .regular ⟨.polynomial 25,[112, 9, 106],⟨areaIndex (3,4,7),true,(164663/500000)⟩⟩, .regular ⟨.polynomial 26,[3, 24, 142, 4, 57],⟨areaIndex (0,1,4),true,(117781/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[134, 1, 128, 123, 103],⟨areaIndex (2,3,7),true,(26603/250000)⟩⟩, .regular ⟨.polynomial 6,[1, 117, 137, 6, 105],⟨areaIndex (1,4,5),true,(115723/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 110, 9, 116, 5],⟨areaIndex (1,4,8),true,(139027/1000000)⟩⟩, .regular ⟨.polynomial 10,[126, 111, 25, 117, 6],⟨areaIndex (2,4,8),true,(63521/500000)⟩⟩,
   .regular ⟨.polynomial 11,[112, 138, 122, 9, 0, 132, 13],⟨areaIndex (2,4,7),true,(16337/125000)⟩⟩, .regular ⟨.polynomial 12,[116, 146, 140, 128, 142, 0, 105],⟨areaIndex (0,3,7),true,(113501/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 1, 61, 138, 6, 5, 109],⟨areaIndex (0,2,7),true,(20829/200000)⟩⟩, .regular ⟨.polynomial 30,[148, 120, 143, 9, 147, 121, 84],⟨areaIndex (0,3,8),true,(189591/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(189591/1000000)⟩, ⟨areaIndex (0,2,7),true,(20829/200000)⟩, ⟨areaIndex (0,3,7),true,(113501/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(16337/125000)⟩, ⟨areaIndex (2,4,8),true,(63521/500000)⟩, ⟨areaIndex (1,4,8),true,(139027/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(115723/1000000)⟩, ⟨areaIndex (2,3,7),true,(26603/250000)⟩, ⟨areaIndex (0,1,4),true,(117781/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(164663/500000)⟩, ⟨areaIndex (2,3,8),true,(171191/500000)⟩, ⟨areaIndex (3,4,7),false,(75369/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[142, 116, 13, 126, 67, 19, 84],⟨areaIndex (1,7,8),true,(51857/500000)⟩⟩, .regular ⟨.polynomial 32,[7, 144, 145, 133, 152, 25, 115],⟨areaIndex (5,7,9),true,(120783/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[133, 0, 126, 20, 101, 121, 88],⟨areaIndex (4,7,9),true,(45963/250000)⟩⟩, .regular ⟨.polynomial 16,[19, 5, 139],⟨areaIndex (0,1,3),true,(43067/125000)⟩⟩,
   .regular ⟨.polynomial 35,[88, 8, 126],⟨areaIndex (2,3,8),false,(641997/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 131, 24],⟨areaIndex (2,3,8),true,(171369/500000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 24, 3],⟨areaIndex (2,4,9),true,(88647/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[120, 25, 150, 8, 7, 1, 125],⟨areaIndex (3,7,8),true,(144377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[119, 17, 23, 144, 146, 137, 1],⟨areaIndex (2,7,9),true,(129419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[93, 131, 13, 3, 151, 120],⟨areaIndex (1,3,8),false,(656021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 2, 136, 17, 163, 6, 24],⟨areaIndex (0,1,7),true,(69803/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[6, 3, 137, 18, 78, 24, 16],⟨areaIndex (1,4,7),true,(24857/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(24857/125000)⟩, ⟨areaIndex (0,1,7),true,(69803/500000)⟩, ⟨areaIndex (1,3,8),false,(656021/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(129419/1000000)⟩, ⟨areaIndex (3,7,8),true,(144377/1000000)⟩, ⟨areaIndex (2,4,9),true,(88647/200000)⟩,
   ⟨areaIndex (2,3,8),true,(171369/500000)⟩, ⟨areaIndex (2,3,8),false,(641997/1000000)⟩, ⟨areaIndex (0,1,3),true,(43067/125000)⟩,
   ⟨areaIndex (4,7,9),true,(45963/250000)⟩, ⟨areaIndex (5,7,9),true,(120783/1000000)⟩, ⟨areaIndex (1,7,8),true,(51857/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[23, 128, 4, 134, 8, 20, 1],⟨areaIndex (0,1,8),true,(78061/500000)⟩⟩, .regular ⟨.polynomial 36,[12, 129],⟨areaIndex (1,3,4),true,(175891/250000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 16, 150],⟨areaIndex (0,1,3),true,(346107/1000000)⟩⟩, .regular ⟨.polynomial 23,[126, 151, 3],⟨areaIndex (3,4,7),false,(120497/200000)⟩⟩,
   .regular ⟨.polynomial 24,[23, 142, 8],⟨areaIndex (2,3,8),true,(343789/1000000)⟩⟩, .regular ⟨.polynomial 25,[139, 9, 133],⟨areaIndex (3,4,7),true,(330377/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 24, 169, 4, 84],⟨areaIndex (0,1,4),true,(118289/1000000)⟩⟩, .regular ⟨.polynomial 5,[161, 1, 155, 150, 130],⟨areaIndex (2,3,7),true,(53261/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 144, 164, 6, 132],⟨areaIndex (1,4,5),true,(57977/500000)⟩⟩, .regular ⟨.polynomial 9,[7, 137, 9, 143, 5],⟨areaIndex (1,4,8),true,(69649/500000)⟩⟩,
   .regular ⟨.polynomial 10,[153, 138, 25, 144, 6],⟨areaIndex (2,4,8),true,(1273/10000)⟩⟩, .regular ⟨.polynomial 11,[139, 165, 149, 9, 0, 159, 13],⟨areaIndex (2,4,7),true,(13097/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(13097/100000)⟩, ⟨areaIndex (2,4,8),true,(1273/10000)⟩, ⟨areaIndex (1,4,8),true,(69649/500000)⟩,
   ⟨areaIndex (1,4,5),true,(57977/500000)⟩, ⟨areaIndex (2,3,7),true,(53261/500000)⟩, ⟨areaIndex (0,1,4),true,(118289/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(330377/1000000)⟩, ⟨areaIndex (2,3,8),true,(343789/1000000)⟩, ⟨areaIndex (3,4,7),false,(120497/200000)⟩,
   ⟨areaIndex (0,1,3),true,(346107/1000000)⟩, ⟨areaIndex (1,3,4),true,(175891/250000)⟩, ⟨areaIndex (0,1,8),true,(78061/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 12,[143, 173, 167, 155, 169, 0, 132],⟨areaIndex (0,3,7),true,(28383/250000)⟩⟩, .regular ⟨.polynomial 29,[10, 1, 88, 165, 6, 5, 136],⟨areaIndex (0,2,7),true,(104573/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[175, 147, 170, 9, 174, 148, 111],⟨areaIndex (0,3,8),true,(190019/1000000)⟩⟩, .regular ⟨.polynomial 31,[169, 143, 13, 153, 94, 19, 111],⟨areaIndex (1,7,8),true,(103909/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 171, 172, 160, 179, 25, 142],⟨areaIndex (5,7,9),true,(122081/1000000)⟩⟩, .regular ⟨.polynomial 33,[160, 0, 153, 20, 128, 148, 115],⟨areaIndex (4,7,9),true,(23173/125000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 144, 141],⟨areaIndex (0,3,4),false,(847467/1000000)⟩⟩, .regular ⟨.polynomial 16,[20, 6, 167],⟨areaIndex (0,1,3),true,(173069/500000)⟩⟩,
   .regular ⟨.polynomial 35,[116, 9, 154],⟨areaIndex (2,3,8),false,(641739/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 159, 25],⟨areaIndex (2,3,8),true,(343899/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 25, 4],⟨areaIndex (2,4,9),true,(445773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[148, 26, 178, 9, 8, 1, 153],⟨areaIndex (3,7,8),true,(72357/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(72357/500000)⟩, ⟨areaIndex (2,4,9),true,(445773/1000000)⟩, ⟨areaIndex (2,3,8),true,(343899/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(641739/1000000)⟩, ⟨areaIndex (0,1,3),true,(173069/500000)⟩, ⟨areaIndex (0,3,4),false,(847467/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(23173/125000)⟩, ⟨areaIndex (5,7,9),true,(122081/1000000)⟩, ⟨areaIndex (1,7,8),true,(103909/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(190019/1000000)⟩, ⟨areaIndex (0,2,7),true,(104573/1000000)⟩, ⟨areaIndex (0,3,7),true,(28383/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[147, 18, 24, 172, 174, 165, 1],⟨areaIndex (2,7,9),true,(129683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[121, 159, 14, 3, 179, 148],⟨areaIndex (1,3,8),false,(655753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 2, 164, 18, 191, 6, 25],⟨areaIndex (0,1,7),true,(70081/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[6, 3, 165, 19, 106, 25, 17],⟨areaIndex (1,4,7),true,(199029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[24, 156, 4, 162, 8, 21, 1],⟨areaIndex (0,1,8),true,(39209/250000)⟩⟩, .regular ⟨.polynomial 36,[13, 157],⟨areaIndex (1,3,4),true,(703759/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 17, 178],⟨areaIndex (0,1,3),true,(173347/500000)⟩⟩, .regular ⟨.polynomial 23,[154, 179, 3],⟨areaIndex (3,4,7),false,(75289/125000)⟩⟩,
   .regular ⟨.polynomial 24,[24, 170, 8],⟨areaIndex (2,3,8),true,(86059/250000)⟩⟩, .regular ⟨.polynomial 25,[167, 9, 161],⟨areaIndex (3,4,7),true,(165357/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 25, 197, 4, 112],⟨areaIndex (0,1,4),true,(4739/40000)⟩⟩, .regular ⟨.polynomial 5,[189, 1, 183, 178, 158],⟨areaIndex (2,3,7),true,(106557/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(106557/1000000)⟩, ⟨areaIndex (0,1,4),true,(4739/40000)⟩, ⟨areaIndex (3,4,7),true,(165357/500000)⟩,
   ⟨areaIndex (2,3,8),true,(86059/250000)⟩, ⟨areaIndex (3,4,7),false,(75289/125000)⟩, ⟨areaIndex (0,1,3),true,(173347/500000)⟩,
   ⟨areaIndex (1,3,4),true,(703759/1000000)⟩, ⟨areaIndex (0,1,8),true,(39209/250000)⟩, ⟨areaIndex (1,4,7),true,(199029/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(70081/500000)⟩, ⟨areaIndex (1,3,8),false,(655753/1000000)⟩, ⟨areaIndex (2,7,9),true,(129683/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 6,[1, 172, 192, 6, 17],⟨areaIndex (1,4,5),true,(116233/1000000)⟩⟩, .regular ⟨.polynomial 7,[198, 173, 193, 180, 18],⟨areaIndex (2,4,5),true,(69097/500000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 166, 10, 172, 6],⟨areaIndex (1,4,8),true,(27879/200000)⟩⟩, .regular ⟨.polynomial 10,[182, 167, 27, 173, 7],⟨areaIndex (2,4,8),true,(127379/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[168, 194, 178, 10, 0, 188, 14],⟨areaIndex (2,4,7),true,(65531/500000)⟩⟩, .regular ⟨.polynomial 12,[172, 202, 196, 184, 198, 0, 161],⟨areaIndex (0,3,7),true,(56771/500000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 1, 117, 194, 7, 6, 165],⟨areaIndex (0,2,7),true,(104721/1000000)⟩⟩, .regular ⟨.polynomial 30,[204, 176, 199, 10, 203, 177, 140],⟨areaIndex (0,3,8),true,(38031/200000)⟩⟩,
   .regular ⟨.polynomial 31,[198, 172, 14, 182, 123, 20, 140],⟨areaIndex (1,7,8),true,(25993/250000)⟩⟩, .regular ⟨.polynomial 32,[8, 200, 201, 189, 208, 27, 171],⟨areaIndex (5,7,9),true,(30661/250000)⟩⟩,
   .regular ⟨.polynomial 33,[189, 0, 182, 21, 8, 177, 144],⟨areaIndex (4,7,9),true,(93029/500000)⟩⟩, .regular ⟨.polynomial 37,[16, 173, 170],⟨areaIndex (0,3,4),false,(5293/6250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(5293/6250)⟩, ⟨areaIndex (4,7,9),true,(93029/500000)⟩, ⟨areaIndex (5,7,9),true,(30661/250000)⟩,
   ⟨areaIndex (1,7,8),true,(25993/250000)⟩, ⟨areaIndex (0,3,8),true,(38031/200000)⟩, ⟨areaIndex (0,2,7),true,(104721/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(56771/500000)⟩, ⟨areaIndex (2,4,7),true,(65531/500000)⟩, ⟨areaIndex (2,4,8),true,(127379/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(27879/200000)⟩, ⟨areaIndex (2,4,5),true,(69097/500000)⟩, ⟨areaIndex (1,4,5),true,(116233/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 16,[21, 6, 196],⟨areaIndex (0,1,3),true,(21669/62500)⟩⟩, .regular ⟨.polynomial 18,[13, 187, 25],⟨areaIndex (2,3,8),true,(344271/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 25, 3],⟨areaIndex (2,4,9),true,(446803/1000000)⟩⟩, .regular ⟨.polynomial 21,[13],⟨areaIndex (2,3,4),false,(430903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[177, 27, 207, 9, 8, 2, 182],⟨areaIndex (3,7,8),true,(72413/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[176, 19, 25, 201, 203, 194, 2],⟨areaIndex (2,7,9),true,(12979/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[2, 188, 14, 4, 208, 177],⟨areaIndex (1,3,8),false,(655607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 189, 15, 5, 3],⟨areaIndex (2,3,8),false,(641427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 3, 194, 20, 221, 7, 27],⟨areaIndex (0,1,7),true,(140389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 4, 195, 21, 136, 27, 18],⟨areaIndex (1,4,7),true,(2489/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[26, 186, 5, 192, 9, 23, 1],⟨areaIndex (0,1,8),true,(78549/500000)⟩⟩, .regular ⟨.polynomial 36,[14, 187],⟨areaIndex (1,3,4),true,(351911/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(351911/500000)⟩, ⟨areaIndex (0,1,8),true,(78549/500000)⟩, ⟨areaIndex (1,4,7),true,(2489/12500)⟩,
   ⟨areaIndex (0,1,7),true,(140389/1000000)⟩, ⟨areaIndex (2,3,8),false,(641427/1000000)⟩, ⟨areaIndex (1,3,8),false,(655607/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(12979/100000)⟩, ⟨areaIndex (3,7,8),true,(72413/500000)⟩, ⟨areaIndex (2,3,4),false,(430903/500000)⟩,
   ⟨areaIndex (2,4,9),true,(446803/1000000)⟩, ⟨areaIndex (2,3,8),true,(344271/1000000)⟩, ⟨areaIndex (0,1,3),true,(21669/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 22,[3, 18, 208],⟨areaIndex (0,1,3),true,(346931/1000000)⟩⟩, .regular ⟨.polynomial 23,[184, 209, 3],⟨areaIndex (3,4,7),false,(602221/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[26, 200, 9],⟨areaIndex (2,3,8),true,(344383/1000000)⟩⟩, .regular ⟨.polynomial 25,[197, 10, 191],⟨areaIndex (3,4,7),true,(165413/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 27, 227, 4, 142],⟨areaIndex (0,1,4),true,(118621/1000000)⟩⟩, .regular ⟨.polynomial 27,[219, 27, 218, 208, 163],⟨areaIndex (1,2,4),true,(53671/500000)⟩⟩,
   .regular ⟨.polynomial 5,[220, 2, 214, 209, 189],⟨areaIndex (2,3,7),true,(13321/125000)⟩⟩, .regular ⟨.polynomial 6,[2, 203, 223, 7, 19],⟨areaIndex (1,4,5),true,(116369/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[229, 204, 224, 211, 20],⟨areaIndex (2,4,5),true,(13829/100000)⟩⟩, .regular ⟨.polynomial 9,[9, 197, 11, 203, 7],⟨areaIndex (1,4,8),true,(139439/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[213, 198, 29, 204, 8],⟨areaIndex (2,4,8),true,(31853/250000)⟩⟩, .regular ⟨.polynomial 11,[199, 225, 209, 11, 0, 219, 16],⟨areaIndex (2,4,7),true,(26221/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(26221/200000)⟩, ⟨areaIndex (2,4,8),true,(31853/250000)⟩, ⟨areaIndex (1,4,8),true,(139439/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(13829/100000)⟩, ⟨areaIndex (1,4,5),true,(116369/1000000)⟩, ⟨areaIndex (2,3,7),true,(13321/125000)⟩,
   ⟨areaIndex (1,2,4),true,(53671/500000)⟩, ⟨areaIndex (0,1,4),true,(118621/1000000)⟩, ⟨areaIndex (3,4,7),true,(165413/500000)⟩,
   ⟨areaIndex (2,3,8),true,(344383/1000000)⟩, ⟨areaIndex (3,4,7),false,(602221/1000000)⟩, ⟨areaIndex (0,1,3),true,(346931/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 12,[203, 233, 227, 215, 229, 0, 192],⟨areaIndex (0,3,7),true,(113547/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 1, 148, 225, 8, 6, 196],⟨areaIndex (0,2,7),true,(104791/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[235, 207, 230, 11, 234, 208, 171],⟨areaIndex (0,3,8),true,(190199/1000000)⟩⟩, .regular ⟨.polynomial 31,[229, 203, 15, 213, 9, 22, 23],⟨areaIndex (1,7,8),true,(52013/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 231, 232, 220, 239, 29, 202],⟨areaIndex (5,7,9),true,(7681/62500)⟩⟩, .regular ⟨.polynomial 33,[220, 0, 213, 23, 8, 208, 175],⟨areaIndex (4,7,9),true,(37271/200000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 204, 201],⟨areaIndex (0,3,4),false,(846643/1000000)⟩⟩, .regular ⟨.polynomial 16,[22, 6, 227],⟨areaIndex (0,1,3),true,(43367/125000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 218, 27],⟨areaIndex (2,3,8),true,(172197/500000)⟩⟩, .regular ⟨.polynomial 19,[9, 27, 3],⟨areaIndex (2,4,9),true,(1789/4000)⟩⟩,
   .regular ⟨.polynomial 21,[13],⟨areaIndex (2,3,4),false,(86171/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[208, 29, 238, 9, 8, 2, 213],⟨areaIndex (3,7,8),true,(72433/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(72433/500000)⟩, ⟨areaIndex (2,3,4),false,(86171/100000)⟩, ⟨areaIndex (2,4,9),true,(1789/4000)⟩,
   ⟨areaIndex (2,3,8),true,(172197/500000)⟩, ⟨areaIndex (0,1,3),true,(43367/125000)⟩, ⟨areaIndex (0,3,4),false,(846643/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(37271/200000)⟩, ⟨areaIndex (5,7,9),true,(7681/62500)⟩, ⟨areaIndex (1,7,8),true,(52013/500000)⟩,
   ⟨areaIndex (0,3,8),true,(190199/1000000)⟩, ⟨areaIndex (0,2,7),true,(104791/1000000)⟩, ⟨areaIndex (0,3,7),true,(113547/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[207, 20, 26, 232, 234, 225, 2],⟨areaIndex (2,7,9),true,(129837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[2, 219, 14, 4, 239, 208],⟨areaIndex (1,3,8),false,(327773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 220, 15, 5, 3],⟨areaIndex (2,3,8),false,(320649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 3, 225, 20, 252, 7, 28],⟨areaIndex (0,1,7),true,(35119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 4, 226, 21, 22, 28, 18],⟨areaIndex (1,4,7),true,(24897/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[27, 217, 5, 223, 9, 24, 1],⟨areaIndex (0,1,8),true,(78627/500000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 218],⟨areaIndex (1,3,4),true,(175969/250000)⟩⟩, .regular ⟨.polynomial 22,[3, 18, 239],⟨areaIndex (0,1,3),true,(347023/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[215, 240, 3],⟨areaIndex (3,4,7),false,(120433/200000)⟩⟩, .regular ⟨.polynomial 24,[26, 231, 9],⟨areaIndex (2,3,8),true,(172217/500000)⟩⟩,
   .regular ⟨.polynomial 25,[228, 10, 222],⟨areaIndex (3,4,7),true,(165433/500000)⟩⟩, .regular ⟨.polynomial 26,[3, 27, 258, 4, 173],⟨areaIndex (0,1,4),true,(118691/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(118691/1000000)⟩, ⟨areaIndex (3,4,7),true,(165433/500000)⟩, ⟨areaIndex (2,3,8),true,(172217/500000)⟩,
   ⟨areaIndex (3,4,7),false,(120433/200000)⟩, ⟨areaIndex (0,1,3),true,(347023/1000000)⟩, ⟨areaIndex (1,3,4),true,(175969/250000)⟩,
   ⟨areaIndex (0,1,8),true,(78627/500000)⟩, ⟨areaIndex (1,4,7),true,(24897/125000)⟩, ⟨areaIndex (0,1,7),true,(35119/250000)⟩,
   ⟨areaIndex (2,3,8),false,(320649/500000)⟩, ⟨areaIndex (1,3,8),false,(327773/500000)⟩, ⟨areaIndex (2,7,9),true,(129837/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[250, 27, 249, 239, 194],⟨areaIndex (1,2,4),true,(21471/200000)⟩⟩, .regular ⟨.polynomial 5,[251, 2, 245, 240, 220],⟨areaIndex (2,3,7),true,(26643/250000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 234, 254, 7, 19],⟨areaIndex (1,4,5),true,(11643/100000)⟩⟩, .regular ⟨.polynomial 7,[260, 235, 255, 242, 20],⟨areaIndex (2,4,5),true,(138329/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 228, 11, 234, 7],⟨areaIndex (1,4,8),true,(139469/1000000)⟩⟩, .regular ⟨.polynomial 10,[244, 229, 29, 235, 8],⟨areaIndex (2,4,8),true,(127431/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[230, 256, 240, 11, 0, 250, 16],⟨areaIndex (2,4,7),true,(16391/125000)⟩⟩, .regular ⟨.polynomial 12,[234, 264, 258, 246, 260, 0, 223],⟨areaIndex (0,3,7),true,(2271/20000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 1, 179, 256, 8, 6, 227],⟨areaIndex (0,2,7),true,(104823/1000000)⟩⟩, .regular ⟨.polynomial 30,[266, 238, 261, 11, 265, 239, 202],⟨areaIndex (0,3,8),true,(38043/200000)⟩⟩,
   .regular ⟨.polynomial 31,[260, 234, 15, 244, 9, 22, 23],⟨areaIndex (1,7,8),true,(2081/20000)⟩⟩, .regular ⟨.polynomial 32,[8, 262, 263, 251, 270, 29, 233],⟨areaIndex (5,7,9),true,(123007/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(123007/1000000)⟩, ⟨areaIndex (1,7,8),true,(2081/20000)⟩, ⟨areaIndex (0,3,8),true,(38043/200000)⟩,
   ⟨areaIndex (0,2,7),true,(104823/1000000)⟩, ⟨areaIndex (0,3,7),true,(2271/20000)⟩, ⟨areaIndex (2,4,7),true,(16391/125000)⟩,
   ⟨areaIndex (2,4,8),true,(127431/1000000)⟩, ⟨areaIndex (1,4,8),true,(139469/1000000)⟩, ⟨areaIndex (2,4,5),true,(138329/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(11643/100000)⟩, ⟨areaIndex (2,3,7),true,(26643/250000)⟩, ⟨areaIndex (1,2,4),true,(21471/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 33,[251, 0, 244, 23, 8, 239, 206],⟨areaIndex (4,7,9),true,(37297/200000)⟩⟩, .regular ⟨.polynomial 37,[17, 235, 232],⟨areaIndex (0,3,4),false,(846551/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 6, 258],⟨areaIndex (0,1,3),true,(173513/500000)⟩⟩, .regular ⟨.polynomial 18,[13, 249, 27],⟨areaIndex (2,3,8),true,(172219/500000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 27, 3],⟨areaIndex (2,4,9),true,(8949/20000)⟩⟩, .regular ⟨.polynomial 21,[13],⟨areaIndex (2,3,4),false,(861671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[239, 29, 269, 9, 8, 2, 244],⟨areaIndex (3,7,8),true,(144881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[238, 20, 26, 263, 265, 256, 2],⟨areaIndex (2,7,9),true,(64929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[2, 250, 14, 4, 270, 239],⟨areaIndex (1,3,8),false,(131103/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 251, 15, 5, 3],⟨areaIndex (2,3,8),false,(16031/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 3, 256, 20, 283, 7, 28],⟨areaIndex (0,1,7),true,(3513/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 4, 257, 21, 22, 28, 18],⟨areaIndex (1,4,7),true,(99603/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(99603/500000)⟩, ⟨areaIndex (0,1,7),true,(3513/25000)⟩, ⟨areaIndex (2,3,8),false,(16031/25000)⟩,
   ⟨areaIndex (1,3,8),false,(131103/200000)⟩, ⟨areaIndex (2,7,9),true,(64929/500000)⟩, ⟨areaIndex (3,7,8),true,(144881/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(861671/1000000)⟩, ⟨areaIndex (2,4,9),true,(8949/20000)⟩, ⟨areaIndex (2,3,8),true,(172219/500000)⟩,
   ⟨areaIndex (0,1,3),true,(173513/500000)⟩, ⟨areaIndex (0,3,4),false,(846551/1000000)⟩, ⟨areaIndex (4,7,9),true,(37297/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[27, 248, 5, 254, 9, 24, 1],⟨areaIndex (0,1,8),true,(157327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[28, 249, 6, 255, 264, 18],⟨areaIndex (2,4,8),true,(25487/200000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 250],⟨areaIndex (1,3,4),true,(7039/10000)⟩⟩, .regular ⟨.polynomial 22,[4, 19, 271],⟨areaIndex (0,1,3),true,(34707/100000)⟩⟩,
   .regular ⟨.polynomial 23,[247, 272, 4],⟨areaIndex (3,4,7),false,(120427/200000)⟩⟩, .regular ⟨.polynomial 24,[27, 263, 10],⟨areaIndex (2,3,8),true,(344453/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[260, 11, 254],⟨areaIndex (3,4,7),true,(330881/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 28, 290, 4, 205],⟨areaIndex (0,1,4),true,(29681/250000)⟩⟩,
   .regular ⟨.polynomial 27,[282, 28, 281, 271, 226],⟨areaIndex (1,2,4),true,(671/6250)⟩⟩, .regular ⟨.polynomial 5,[283, 2, 277, 272, 252],⟨areaIndex (2,3,7),true,(53287/500000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 266, 286, 7, 20],⟨areaIndex (1,4,5),true,(14557/125000)⟩⟩, .regular ⟨.polynomial 7,[292, 267, 287, 274, 21],⟨areaIndex (2,4,5),true,(17293/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(17293/125000)⟩, ⟨areaIndex (1,4,5),true,(14557/125000)⟩, ⟨areaIndex (2,3,7),true,(53287/500000)⟩,
   ⟨areaIndex (1,2,4),true,(671/6250)⟩, ⟨areaIndex (0,1,4),true,(29681/250000)⟩, ⟨areaIndex (3,4,7),true,(330881/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(344453/1000000)⟩, ⟨areaIndex (3,4,7),false,(120427/200000)⟩, ⟨areaIndex (0,1,3),true,(34707/100000)⟩,
   ⟨areaIndex (1,3,4),true,(7039/10000)⟩, ⟨areaIndex (2,4,8),true,(25487/200000)⟩, ⟨areaIndex (0,1,8),true,(157327/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[293, 261, 288, 10, 229],⟨areaIndex (0,4,8),true,(12/125)⟩⟩, .regular ⟨.polynomial 9,[10, 261, 13, 267, 8],⟨areaIndex (1,4,8),true,(27897/200000)⟩⟩,
   .regular ⟨.polynomial 10,[277, 262, 31, 268, 9],⟨areaIndex (2,4,8),true,(127441/1000000)⟩⟩, .regular ⟨.polynomial 11,[263, 289, 273, 12, 0, 283, 18],⟨areaIndex (2,4,7),true,(131139/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[267, 297, 291, 279, 293, 0, 256],⟨areaIndex (0,3,7),true,(113551/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 1, 212, 289, 9, 7, 260],⟨areaIndex (0,2,7),true,(52419/500000)⟩⟩,
   .regular ⟨.polynomial 30,[299, 271, 294, 12, 298, 272, 235],⟨areaIndex (0,3,8),true,(190221/1000000)⟩⟩, .regular ⟨.polynomial 31,[293, 267, 16, 277, 10, 24, 25],⟨areaIndex (1,7,8),true,(5203/50000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 295, 296, 284, 303, 31, 266],⟨areaIndex (5,7,9),true,(7691/62500)⟩⟩, .regular ⟨.polynomial 33,[284, 0, 277, 25, 9, 272, 239],⟨areaIndex (4,7,9),true,(93271/500000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 268, 265],⟨areaIndex (0,3,4),false,(105813/125000)⟩⟩, .regular ⟨.polynomial 16,[24, 6, 291],⟨areaIndex (0,1,3),true,(347071/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347071/1000000)⟩, ⟨areaIndex (0,3,4),false,(105813/125000)⟩, ⟨areaIndex (4,7,9),true,(93271/500000)⟩,
   ⟨areaIndex (5,7,9),true,(7691/62500)⟩, ⟨areaIndex (1,7,8),true,(5203/50000)⟩, ⟨areaIndex (0,3,8),true,(190221/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(52419/500000)⟩, ⟨areaIndex (0,3,7),true,(113551/1000000)⟩, ⟨areaIndex (2,4,7),true,(131139/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(127441/1000000)⟩, ⟨areaIndex (1,4,8),true,(27897/200000)⟩, ⟨areaIndex (0,4,8),true,(12/125)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 18,[14, 282, 29],⟨areaIndex (2,3,8),true,(68891/200000)⟩⟩, .regular ⟨.polynomial 19,[9, 29, 3],⟨areaIndex (2,4,9),true,(447539/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[14],⟨areaIndex (2,3,4),false,(107707/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[272, 31, 302, 9, 8, 2, 277],⟨areaIndex (3,7,8),true,(144887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[5, 282, 15, 9, 303, 279, 6],⟨areaIndex (7,8,9),true,(5701/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[272, 22, 29, 297, 299, 290, 3],⟨areaIndex (2,7,9),true,(129867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[3, 284, 15, 5, 304, 273],⟨areaIndex (1,3,8),false,(655501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 285, 16, 6, 4],⟨areaIndex (2,3,8),false,(128243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 4, 290, 22, 317, 8, 31],⟨areaIndex (0,1,7),true,(140541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 5, 291, 23, 24, 30, 19],⟨areaIndex (1,4,7),true,(199219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[29, 282, 6, 288, 308, 25, 306],⟨areaIndex (1,2,8),true,(19291/200000)⟩⟩, .regular ⟨.polynomial 36,[15, 283],⟨areaIndex (1,3,4),true,(70391/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(70391/100000)⟩, ⟨areaIndex (1,2,8),true,(19291/200000)⟩, ⟨areaIndex (1,4,7),true,(199219/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(140541/1000000)⟩, ⟨areaIndex (2,3,8),false,(128243/200000)⟩, ⟨areaIndex (1,3,8),false,(655501/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(129867/1000000)⟩, ⟨areaIndex (7,8,9),true,(5701/50000)⟩, ⟨areaIndex (3,7,8),true,(144887/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(107707/125000)⟩, ⟨areaIndex (2,4,9),true,(447539/1000000)⟩, ⟨areaIndex (2,3,8),true,(68891/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 22,[3, 19, 304],⟨areaIndex (0,1,3),true,(86773/250000)⟩⟩, .regular ⟨.polynomial 39,[4, 312, 301],⟨areaIndex (0,1,9),true,(326541/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[281, 306, 4],⟨areaIndex (3,4,7),false,(301061/500000)⟩⟩, .regular ⟨.polynomial 24,[29, 297, 11],⟨areaIndex (2,3,8),true,(344461/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[298, 10, 11],⟨areaIndex (2,8,9),true,(336887/1000000)⟩⟩, .regular ⟨.polynomial 25,[295, 13, 289],⟨areaIndex (3,4,7),true,(330887/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 31, 325, 6, 240],⟨areaIndex (0,1,4),true,(59369/500000)⟩⟩, .regular ⟨.polynomial 27,[317, 31, 316, 306, 261],⟨areaIndex (1,2,4),true,(107361/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[318, 2, 312, 307, 287],⟨areaIndex (2,3,7),true,(4263/40000)⟩⟩, .regular ⟨.polynomial 6,[2, 301, 321, 9, 22],⟨areaIndex (1,4,5),true,(116469/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[327, 302, 322, 309, 23],⟨areaIndex (2,4,5),true,(8647/62500)⟩⟩, .regular ⟨.polynomial 9,[11, 295, 13, 301, 8],⟨areaIndex (1,4,8),true,(139491/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(139491/1000000)⟩, ⟨areaIndex (2,4,5),true,(8647/62500)⟩, ⟨areaIndex (1,4,5),true,(116469/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(4263/40000)⟩, ⟨areaIndex (1,2,4),true,(107361/1000000)⟩, ⟨areaIndex (0,1,4),true,(59369/500000)⟩,
   ⟨areaIndex (3,4,7),true,(330887/1000000)⟩, ⟨areaIndex (2,8,9),true,(336887/1000000)⟩, ⟨areaIndex (2,3,8),true,(344461/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(301061/500000)⟩, ⟨areaIndex (0,1,9),true,(326541/1000000)⟩, ⟨areaIndex (0,1,3),true,(86773/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 10,[311, 296, 32, 302, 9],⟨areaIndex (2,4,8),true,(25489/200000)⟩⟩, .regular ⟨.polynomial 11,[297, 323, 307, 13, 0, 317, 18],⟨areaIndex (2,4,7),true,(131143/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 0, 245, 322, 7, 5, 293],⟨areaIndex (0,2,7),true,(26211/250000)⟩⟩, .regular ⟨.polynomial 30,[332, 304, 327, 11, 331, 305, 268],⟨areaIndex (0,3,8),true,(190223/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[326, 300, 16, 310, 8, 24, 25],⟨areaIndex (1,7,8),true,(1626/15625)⟩⟩, .regular ⟨.polynomial 32,[7, 328, 329, 317, 336, 31, 299],⟨areaIndex (5,7,9),true,(61539/500000)⟩⟩,
   .regular ⟨.polynomial 33,[317, 0, 310, 24, 7, 305, 272],⟨areaIndex (4,7,9),true,(23321/125000)⟩⟩, .regular ⟨.polynomial 41,[298, 323, 13],⟨areaIndex (1,4,7),false,(235227/500000)⟩⟩,
   .regular ⟨.polynomial 42,[324, 3, 28],⟨areaIndex (1,3,8),true,(341951/1000000)⟩⟩, .regular ⟨.polynomial 43,[23, 321, 2],⟨areaIndex (1,4,9),true,(478787/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 316, 30],⟨areaIndex (2,3,8),true,(172231/500000)⟩⟩, .regular ⟨.polynomial 19,[9, 29, 4],⟨areaIndex (2,4,9),true,(223789/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(223789/500000)⟩, ⟨areaIndex (2,3,8),true,(172231/500000)⟩, ⟨areaIndex (1,4,9),true,(478787/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(341951/1000000)⟩, ⟨areaIndex (1,4,7),false,(235227/500000)⟩, ⟨areaIndex (4,7,9),true,(23321/125000)⟩,
   ⟨areaIndex (5,7,9),true,(61539/500000)⟩, ⟨areaIndex (1,7,8),true,(1626/15625)⟩, ⟨areaIndex (0,3,8),true,(190223/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(26211/250000)⟩, ⟨areaIndex (2,4,7),true,(131143/1000000)⟩, ⟨areaIndex (2,4,8),true,(25489/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[305, 30, 335, 9, 8, 1, 310],⟨areaIndex (3,7,8),true,(14489/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[304, 315, 13, 4, 304],⟨areaIndex (1,4,8),false,(45939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[23, 310, 1, 316, 325, 12],⟨areaIndex (2,4,8),true,(63723/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(63723/500000)⟩, ⟨areaIndex (1,4,8),false,(45939/100000)⟩, ⟨areaIndex (3,7,8),true,(14489/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(326541/1000000)⟩, ⟨areaIndex (0,3,8),true,(190223/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(19291/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),false,(235227/500000)⟩, ⟨areaIndex (1,4,8),false,(45939/100000)⟩,
   ⟨areaIndex (1,4,9),true,(478787/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(131143/1000000)⟩, ⟨areaIndex (2,4,8),true,(63723/500000)⟩, ⟨areaIndex (2,4,9),true,(223789/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(336887/1000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(330887/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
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
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmpStage0
