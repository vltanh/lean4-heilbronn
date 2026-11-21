module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppppStage0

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
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(130330263809/157000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,3),false,(377188576001/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(94218092377/500000000000)⟩,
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (377188576001/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 5 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 3 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 8 1 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 1 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 7 2 3 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 1 2 3 4

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 2 3 4 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 0 1 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,4,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,4,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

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

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,3,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,4,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 3 5 2 4 7 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,1,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 7 0 1 3 4

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 9 0 1 3 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,4,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (0,1,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 32, 16],⟨areaIndex (1,3,8),false,(708341/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 28, 24],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 24, 18],⟨areaIndex (2,3,8),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 3,[4, 30, 24],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 40, 57, 44, 11],⟨areaIndex (1,2,4),true,(12427/125000)⟩⟩, .regular ⟨.polynomial 5,[34, 25, 32, 27, 2],⟨areaIndex (2,4,7),true,(107071/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 23, 40, 35, 9],⟨areaIndex (2,3,7),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 22, 33, 25, 8],⟨areaIndex (3,4,8),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 17, 2, 0, 6],⟨areaIndex (2,4,8),true,(1091/10000)⟩⟩, .regular ⟨.polynomial 9,[33, 42, 19, 49, 0, 44, 12],⟨areaIndex (2,5,8),true,(31823/250000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 50, 30, 46, 1, 44, 9],⟨areaIndex (2,4,7),true,(118539/1000000)⟩⟩, .regular ⟨.polynomial 11,[19, 51, 31, 46, 1, 45, 10],⟨areaIndex (2,5,7),true,(120039/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(120039/1000000)⟩, ⟨areaIndex (2,4,7),true,(118539/1000000)⟩, ⟨areaIndex (2,5,8),true,(31823/250000)⟩,
   ⟨areaIndex (2,4,8),true,(1091/10000)⟩, ⟨areaIndex (3,4,8),true,(93731/1000000)⟩, ⟨areaIndex (2,3,7),true,(101179/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(107071/1000000)⟩, ⟨areaIndex (1,2,4),true,(12427/125000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩,
   ⟨areaIndex (2,3,8),false,(170893/250000)⟩, ⟨areaIndex (3,4,7),false,(170893/250000)⟩, ⟨areaIndex (1,3,8),false,(708341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[25, 62, 53, 41, 56, 1, 12],⟨areaIndex (0,3,7),true,(5607/50000)⟩⟩, .regular ⟨.polynomial 13,[49, 33, 30, 51, 47, 4, 10],⟨areaIndex (1,4,7),true,(7407/50000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 29, 23, 49, 45, 32, 10],⟨areaIndex (1,4,8),true,(55791/500000)⟩⟩, .regular ⟨.polynomial 15,[43, 24, 30, 4, 41, 26, 13],⟨areaIndex (2,5,8),true,(148503/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 25, 52, 36, 11, 30, 18],⟨areaIndex (1,7,8),true,(3821/40000)⟩⟩, .regular ⟨.polynomial 17,[35, 37, 41, 31, 45, 26, 19],⟨areaIndex (5,7,8),true,(95469/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 59, 65, 48, 71, 31, 25],⟨areaIndex (4,7,9),true,(133811/1000000)⟩⟩, .regular ⟨.polynomial 19,[70, 6, 53],⟨areaIndex (0,1,3),true,(14907/50000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 40, 34],⟨areaIndex (2,3,8),true,(287179/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 40, 2],⟨areaIndex (2,4,9),true,(6907/20000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 36, 31],⟨areaIndex (3,4,7),true,(279731/1000000)⟩⟩, .regular ⟨.polynomial 23,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,4,7),true,(279731/1000000)⟩, ⟨areaIndex (2,4,9),true,(6907/20000)⟩,
   ⟨areaIndex (2,3,8),true,(287179/1000000)⟩, ⟨areaIndex (0,1,3),true,(14907/50000)⟩, ⟨areaIndex (4,7,9),true,(133811/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(95469/1000000)⟩, ⟨areaIndex (1,7,8),true,(3821/40000)⟩, ⟨areaIndex (2,5,8),true,(148503/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(55791/500000)⟩, ⟨areaIndex (1,4,7),true,(7407/50000)⟩, ⟨areaIndex (0,3,7),true,(5607/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[53],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[32, 59, 12, 76, 73, 62, 50],⟨areaIndex (2,7,9),true,(11593/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[32, 0, 67, 75, 71, 5, 38],⟨areaIndex (3,7,8),true,(119021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[32, 19, 69, 72, 68, 40, 8],⟨areaIndex (7,8,9),true,(9747/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[31, 5, 14, 62, 80, 74, 71],⟨areaIndex (0,5,7),true,(123809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[32, 6, 15, 63, 69, 58],⟨areaIndex (2,3,7),true,(20251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[33, 7, 16, 64, 67, 55, 8],⟨areaIndex (2,7,9),true,(119241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[33, 8, 20, 1, 33],⟨areaIndex (3,4,7),false,(324889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[34, 9, 21, 2, 8, 50],⟨areaIndex (3,5,7),false,(666917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 48, 17, 12, 87, 13, 85],⟨areaIndex (0,1,8),true,(126587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 49, 18, 13, 10],⟨areaIndex (2,3,8),false,(665497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[11, 50, 19, 14, 64, 53],⟨areaIndex (3,4,8),true,(50303/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(50303/500000)⟩, ⟨areaIndex (2,3,8),false,(665497/1000000)⟩, ⟨areaIndex (0,1,8),true,(126587/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(666917/1000000)⟩, ⟨areaIndex (3,4,7),false,(324889/500000)⟩, ⟨areaIndex (2,7,9),true,(119241/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(20251/200000)⟩, ⟨areaIndex (0,5,7),true,(123809/1000000)⟩, ⟨areaIndex (7,8,9),true,(9747/100000)⟩,
   ⟨areaIndex (3,7,8),true,(119021/1000000)⟩, ⟨areaIndex (2,7,9),true,(11593/100000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 9, 56, 6, 90, 16, 2],⟨areaIndex (0,1,7),true,(126777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[2, 10, 57, 7, 32, 73, 22],⟨areaIndex (1,4,7),true,(92651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 47, 11, 2, 84, 81, 9],⟨areaIndex (0,5,8),true,(124391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[7, 48, 12, 3, 75, 1],⟨areaIndex (1,4,8),true,(32247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[8, 49, 13, 4, 69, 29],⟨areaIndex (2,4,8),true,(58841/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[9, 50, 14, 5, 69, 65, 29],⟨areaIndex (2,5,8),true,(48023/250000)⟩⟩,
   .regular ⟨.polynomial 25,[25, 24],⟨areaIndex (1,3,5),true,(174461/250000)⟩⟩, .regular ⟨.polynomial 26,[63, 25],⟨areaIndex (2,3,5),true,(695319/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[89, 86, 8],⟨areaIndex (0,3,4),true,(143303/500000)⟩⟩, .regular ⟨.polynomial 28,[90, 6, 60],⟨areaIndex (0,3,5),true,(310391/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[49, 80, 8],⟨areaIndex (3,4,7),false,(616039/1000000)⟩⟩, .regular ⟨.polynomial 0,[50, 7, 11],⟨areaIndex (1,3,8),false,(664747/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(664747/1000000)⟩, ⟨areaIndex (3,4,7),false,(616039/1000000)⟩, ⟨areaIndex (0,3,5),true,(310391/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(143303/500000)⟩, ⟨areaIndex (2,3,5),true,(695319/1000000)⟩, ⟨areaIndex (1,3,5),true,(174461/250000)⟩,
   ⟨areaIndex (2,5,8),true,(48023/250000)⟩, ⟨areaIndex (2,4,8),true,(58841/500000)⟩, ⟨areaIndex (1,4,8),true,(32247/250000)⟩,
   ⟨areaIndex (0,5,8),true,(124391/1000000)⟩, ⟨areaIndex (1,4,7),true,(92651/500000)⟩, ⟨areaIndex (0,1,7),true,(126777/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[24, 6, 63],⟨areaIndex (2,3,8),false,(155477/250000)⟩⟩, .regular ⟨.polynomial 31,[19, 69, 22],⟨areaIndex (2,3,8),true,(78319/250000)⟩⟩,
   .regular ⟨.polynomial 32,[70, 19, 22],⟨areaIndex (2,8,9),true,(309711/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 24, 60],⟨areaIndex (3,4,7),true,(312627/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[81, 72, 22, 11, 3],⟨areaIndex (2,4,7),true,(6147/50000)⟩⟩, .regular ⟨.polynomial 6,[93, 1, 87, 82, 56],⟨areaIndex (2,3,7),true,(26169/250000)⟩⟩,
   .regular ⟨.polynomial 7,[83, 69, 4, 72, 30],⟨areaIndex (3,4,8),true,(103281/1000000)⟩⟩, .regular ⟨.polynomial 34,[105, 65, 98, 14, 30],⟨areaIndex (0,4,8),true,(18607/200000)⟩⟩,
   .regular ⟨.polynomial 35,[92, 65, 18, 1, 9],⟨areaIndex (1,4,8),true,(136857/1000000)⟩⟩, .regular ⟨.polynomial 8,[86, 66, 4, 2, 10],⟨areaIndex (2,4,8),true,(6269/50000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 98, 78, 94, 0, 92, 10],⟨areaIndex (2,4,7),true,(128591/1000000)⟩⟩, .regular ⟨.polynomial 11,[41, 99, 79, 16, 17, 93, 11],⟨areaIndex (2,5,7),true,(6893/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(6893/50000)⟩, ⟨areaIndex (2,4,7),true,(128591/1000000)⟩, ⟨areaIndex (2,4,8),true,(6269/50000)⟩,
   ⟨areaIndex (1,4,8),true,(136857/1000000)⟩, ⟨areaIndex (0,4,8),true,(18607/200000)⟩, ⟨areaIndex (3,4,8),true,(103281/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(26169/250000)⟩, ⟨areaIndex (2,4,7),true,(6147/50000)⟩, ⟨areaIndex (3,4,7),true,(312627/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(309711/1000000)⟩, ⟨areaIndex (2,3,8),true,(78319/250000)⟩, ⟨areaIndex (2,3,8),false,(155477/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[73, 110, 101, 89, 104, 1, 60],⟨areaIndex (0,3,7),true,(56633/500000)⟩⟩, .regular ⟨.polynomial 36,[2, 76, 70, 17, 81, 79, 28],⟨areaIndex (2,4,8),true,(6393/50000)⟩⟩,
   .regular ⟨.polynomial 16,[102, 71, 98, 82, 57, 35, 64],⟨areaIndex (1,7,8),true,(197/2000)⟩⟩, .regular ⟨.polynomial 17,[81, 83, 87, 36, 19, 72, 65],⟨areaIndex (5,7,8),true,(24693/250000)⟩⟩,
   .regular ⟨.polynomial 18,[100, 105, 19, 94, 117, 77, 71],⟨areaIndex (4,7,9),true,(134749/1000000)⟩⟩, .regular ⟨.polynomial 19,[28, 4, 99],⟨areaIndex (0,1,3),true,(333043/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[69, 9, 11],⟨areaIndex (1,3,8),false,(654203/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 87, 40],⟨areaIndex (2,3,8),true,(316697/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 41, 77],⟨areaIndex (3,4,7),true,(157651/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[75, 38, 110, 118, 114, 1, 81],⟨areaIndex (3,7,8),true,(3843/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[75, 15, 14, 115, 111, 83, 5],⟨areaIndex (7,8,9),true,(97573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[74, 2, 33, 105, 123, 25, 114],⟨areaIndex (0,5,7),true,(69021/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(69021/500000)⟩, ⟨areaIndex (7,8,9),true,(97573/1000000)⟩, ⟨areaIndex (3,7,8),true,(3843/31250)⟩,
   ⟨areaIndex (3,4,7),true,(157651/500000)⟩, ⟨areaIndex (2,3,8),true,(316697/1000000)⟩, ⟨areaIndex (1,3,8),false,(654203/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(333043/1000000)⟩, ⟨areaIndex (4,7,9),true,(134749/1000000)⟩, ⟨areaIndex (5,7,8),true,(24693/250000)⟩,
   ⟨areaIndex (1,7,8),true,(197/2000)⟩, ⟨areaIndex (2,4,8),true,(6393/50000)⟩, ⟨areaIndex (0,3,7),true,(56633/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[75, 3, 34, 106, 112, 101],⟨areaIndex (2,3,7),true,(52477/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 3, 10, 107, 110, 98, 22],⟨areaIndex (2,7,9),true,(123807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[76, 5, 15, 1, 50, 92],⟨areaIndex (3,5,7),false,(326089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[77, 20, 13, 7, 115, 78],⟨areaIndex (1,3,8),false,(645571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[52, 91, 34, 8, 130, 10, 128],⟨areaIndex (0,1,8),true,(71919/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[53, 92, 35, 9, 106, 95],⟨areaIndex (3,4,8),true,(6477/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[29, 8, 98, 5, 132, 12, 1],⟨areaIndex (0,1,7),true,(5499/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[30, 9, 99, 6, 74, 115, 22],⟨areaIndex (1,4,7),true,(9783/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[33, 89, 10, 2, 34, 123, 8],⟨areaIndex (0,5,8),true,(26679/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[34, 90, 11, 3, 37, 105, 21],⟨areaIndex (2,5,8),true,(200093/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 18],⟨areaIndex (1,3,5),true,(352061/500000)⟩⟩, .regular ⟨.polynomial 26,[103, 19],⟨areaIndex (2,3,5),true,(349311/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(349311/500000)⟩, ⟨areaIndex (1,3,5),true,(352061/500000)⟩, ⟨areaIndex (2,5,8),true,(200093/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(26679/200000)⟩, ⟨areaIndex (1,4,7),true,(9783/50000)⟩, ⟨areaIndex (0,1,7),true,(5499/40000)⟩,
   ⟨areaIndex (3,4,8),true,(6477/62500)⟩, ⟨areaIndex (0,1,8),true,(71919/500000)⟩, ⟨areaIndex (1,3,8),false,(645571/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(326089/500000)⟩, ⟨areaIndex (2,7,9),true,(123807/1000000)⟩, ⟨areaIndex (2,3,7),true,(52477/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 38,[5, 23, 118],⟨areaIndex (0,1,3),true,(343741/1000000)⟩⟩, .regular ⟨.polynomial 27,[130, 29, 7],⟨areaIndex (0,3,4),true,(289667/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[131, 5, 101],⟨areaIndex (0,3,5),true,(63879/200000)⟩⟩, .regular ⟨.polynomial 29,[90, 121, 7],⟨areaIndex (3,4,7),false,(605681/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[64, 6, 103],⟨areaIndex (2,3,8),false,(613907/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 109, 19],⟨areaIndex (2,3,8),true,(32093/100000)⟩⟩,
   .regular ⟨.polynomial 32,[110, 16, 19],⟨areaIndex (2,8,9),true,(15719/50000)⟩⟩, .regular ⟨.polynomial 33,[13, 21, 100],⟨areaIndex (3,4,7),true,(39951/125000)⟩⟩,
   .regular ⟨.polynomial 6,[132, 0, 126, 121, 95],⟨areaIndex (2,3,7),true,(52701/500000)⟩⟩, .regular ⟨.polynomial 7,[122, 108, 3, 111, 69],⟨areaIndex (3,4,8),true,(52033/500000)⟩⟩,
   .regular ⟨.polynomial 34,[144, 104, 137, 32, 69],⟨areaIndex (0,4,8),true,(96129/1000000)⟩⟩, .regular ⟨.polynomial 8,[124, 104, 36, 1, 7],⟨areaIndex (2,4,8),true,(25731/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(25731/200000)⟩, ⟨areaIndex (0,4,8),true,(96129/1000000)⟩, ⟨areaIndex (3,4,8),true,(52033/500000)⟩,
   ⟨areaIndex (2,3,7),true,(52701/500000)⟩, ⟨areaIndex (3,4,7),true,(39951/125000)⟩, ⟨areaIndex (2,8,9),true,(15719/50000)⟩,
   ⟨areaIndex (2,3,8),true,(32093/100000)⟩, ⟨areaIndex (2,3,8),false,(613907/1000000)⟩, ⟨areaIndex (3,4,7),false,(605681/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(63879/200000)⟩, ⟨areaIndex (0,3,4),true,(289667/1000000)⟩, ⟨areaIndex (0,1,3),true,(343741/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[105, 136, 116, 132, 0, 130, 20],⟨areaIndex (2,4,7),true,(66441/500000)⟩⟩, .regular ⟨.polynomial 11,[33, 137, 117, 14, 15, 131, 21],⟨areaIndex (2,5,7),true,(18061/125000)⟩⟩,
   .regular ⟨.polynomial 12,[111, 148, 139, 127, 142, 1, 98],⟨areaIndex (0,3,7),true,(56873/500000)⟩⟩, .regular ⟨.polynomial 39,[14, 2, 13, 138, 152, 6, 102],⟨areaIndex (0,2,7),true,(93647/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 115, 109, 17, 37, 118, 25],⟨areaIndex (1,4,8),true,(71177/500000)⟩⟩, .regular ⟨.polynomial 36,[4, 116, 110, 17, 121, 119, 26],⟨areaIndex (2,4,8),true,(131833/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[142, 111, 138, 122, 97, 32, 104],⟨areaIndex (1,7,8),true,(12369/125000)⟩⟩, .regular ⟨.polynomial 17,[121, 123, 127, 33, 19, 112, 105],⟨areaIndex (5,7,8),true,(19921/200000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 145, 17, 134, 156, 117, 111],⟨areaIndex (5,7,9),true,(34411/250000)⟩⟩, .regular ⟨.polynomial 19,[26, 6, 139],⟨areaIndex (0,1,3),true,(344221/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 126, 36],⟨areaIndex (2,3,8),true,(160689/500000)⟩⟩, .regular ⟨.polynomial 22,[13, 37, 116],⟨areaIndex (3,4,7),true,(160021/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(160021/500000)⟩, ⟨areaIndex (2,3,8),true,(160689/500000)⟩, ⟨areaIndex (0,1,3),true,(344221/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(34411/250000)⟩, ⟨areaIndex (5,7,8),true,(19921/200000)⟩, ⟨areaIndex (1,7,8),true,(12369/125000)⟩,
   ⟨areaIndex (2,4,8),true,(131833/1000000)⟩, ⟨areaIndex (1,4,8),true,(71177/500000)⟩, ⟨areaIndex (0,2,7),true,(93647/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(56873/500000)⟩, ⟨areaIndex (2,5,7),true,(18061/125000)⟩, ⟨areaIndex (2,4,7),true,(66441/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[114, 34, 149, 8, 153, 1, 120],⟨areaIndex (3,7,8),true,(123603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[113, 124, 28, 154, 150, 122, 4],⟨areaIndex (7,8,9),true,(97717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[113, 2, 30, 144, 162, 23, 153],⟨areaIndex (0,5,7),true,(142529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[114, 3, 31, 145, 151, 140],⟨areaIndex (2,3,7),true,(105447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[36, 3, 9, 146, 149, 137, 21],⟨areaIndex (2,7,9),true,(124891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[115, 5, 16, 1, 89, 131],⟨areaIndex (3,5,7),false,(20223/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[116, 20, 12, 7, 154, 117],⟨areaIndex (1,3,8),false,(640593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[91, 130, 33, 8, 169, 9, 167],⟨areaIndex (0,1,8),true,(148421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[92, 131, 34, 9, 145, 134],⟨areaIndex (3,4,8),true,(6507/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[28, 8, 137, 5, 171, 11, 1],⟨areaIndex (0,1,7),true,(4393/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[29, 9, 138, 6, 113, 154, 17],⟨areaIndex (1,4,7),true,(197889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[31, 128, 10, 2, 32, 162, 8],⟨areaIndex (0,5,8),true,(5451/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(5451/40000)⟩, ⟨areaIndex (1,4,7),true,(197889/1000000)⟩, ⟨areaIndex (0,1,7),true,(4393/31250)⟩,
   ⟨areaIndex (3,4,8),true,(6507/62500)⟩, ⟨areaIndex (0,1,8),true,(148421/1000000)⟩, ⟨areaIndex (1,3,8),false,(640593/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(20223/31250)⟩, ⟨areaIndex (2,7,9),true,(124891/1000000)⟩, ⟨areaIndex (2,3,7),true,(105447/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(142529/1000000)⟩, ⟨areaIndex (7,8,9),true,(97717/1000000)⟩, ⟨areaIndex (3,7,8),true,(123603/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[32, 129, 11, 3, 36, 144, 22],⟨areaIndex (2,5,8),true,(10169/50000)⟩⟩, .regular ⟨.polynomial 25,[18, 17],⟨areaIndex (1,3,5),true,(705407/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[142, 18],⟨areaIndex (2,3,5),true,(139891/200000)⟩⟩, .regular ⟨.polynomial 38,[5, 24, 157],⟨areaIndex (0,1,3),true,(173661/500000)⟩⟩,
   .regular ⟨.polynomial 27,[169, 29, 7],⟨areaIndex (0,3,4),true,(293241/1000000)⟩⟩, .regular ⟨.polynomial 28,[170, 5, 140],⟨areaIndex (0,3,5),true,(12891/40000)⟩⟩,
   .regular ⟨.polynomial 29,[129, 160, 7],⟨areaIndex (3,4,7),false,(150863/250000)⟩⟩, .regular ⟨.polynomial 30,[103, 6, 142],⟨areaIndex (2,3,8),false,(30531/50000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 148, 19],⟨areaIndex (2,3,8),true,(6441/20000)⟩⟩, .regular ⟨.polynomial 32,[149, 16, 19],⟨areaIndex (2,8,9),true,(39451/125000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 21, 139],⟨areaIndex (3,4,7),true,(64143/200000)⟩⟩, .regular ⟨.polynomial 6,[171, 0, 165, 160, 134],⟨areaIndex (2,3,7),true,(105517/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(105517/1000000)⟩, ⟨areaIndex (3,4,7),true,(64143/200000)⟩, ⟨areaIndex (2,8,9),true,(39451/125000)⟩,
   ⟨areaIndex (2,3,8),true,(6441/20000)⟩, ⟨areaIndex (2,3,8),false,(30531/50000)⟩, ⟨areaIndex (3,4,7),false,(150863/250000)⟩,
   ⟨areaIndex (0,3,5),true,(12891/40000)⟩, ⟨areaIndex (0,3,4),true,(293241/1000000)⟩, ⟨areaIndex (0,1,3),true,(173661/500000)⟩,
   ⟨areaIndex (2,3,5),true,(139891/200000)⟩, ⟨areaIndex (1,3,5),true,(705407/1000000)⟩, ⟨areaIndex (2,5,8),true,(10169/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 7,[161, 147, 3, 150, 108],⟨areaIndex (3,4,8),true,(104181/1000000)⟩⟩, .regular ⟨.polynomial 34,[183, 143, 176, 31, 108],⟨areaIndex (0,4,8),true,(12167/125000)⟩⟩,
   .regular ⟨.polynomial 10,[143, 174, 154, 170, 32, 168, 19],⟨areaIndex (2,4,7),true,(16797/125000)⟩⟩, .regular ⟨.polynomial 11,[31, 175, 155, 13, 14, 169, 20],⟨areaIndex (2,5,7),true,(36599/250000)⟩⟩,
   .regular ⟨.polynomial 12,[149, 186, 177, 165, 180, 1, 136],⟨areaIndex (0,3,7),true,(56957/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 2, 12, 176, 190, 5, 140],⟨areaIndex (0,2,7),true,(11893/125000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 153, 147, 16, 35, 156, 24],⟨areaIndex (1,4,8),true,(144033/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 154, 148, 16, 159, 157, 25],⟨areaIndex (2,4,8),true,(26639/200000)⟩⟩,
   .regular ⟨.polynomial 16,[180, 149, 176, 160, 135, 31, 142],⟨areaIndex (1,7,8),true,(6189/62500)⟩⟩, .regular ⟨.polynomial 17,[159, 161, 165, 32, 18, 150, 143],⟨areaIndex (5,7,8),true,(99771/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 183, 16, 172, 194, 155, 149],⟨areaIndex (5,7,9),true,(69079/500000)⟩⟩, .regular ⟨.polynomial 19,[25, 6, 177],⟨areaIndex (0,1,3),true,(34749/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(34749/100000)⟩, ⟨areaIndex (5,7,9),true,(69079/500000)⟩, ⟨areaIndex (5,7,8),true,(99771/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(6189/62500)⟩, ⟨areaIndex (2,4,8),true,(26639/200000)⟩, ⟨areaIndex (1,4,8),true,(144033/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(11893/125000)⟩, ⟨areaIndex (0,3,7),true,(56957/500000)⟩, ⟨areaIndex (2,5,7),true,(36599/250000)⟩,
   ⟨areaIndex (2,4,7),true,(16797/125000)⟩, ⟨areaIndex (0,4,8),true,(12167/125000)⟩, ⟨areaIndex (3,4,8),true,(104181/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[12, 164, 35],⟨areaIndex (2,3,8),true,(8053/25000)⟩⟩, .regular ⟨.polynomial 22,[12, 36, 154],⟨areaIndex (3,4,7),true,(20049/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[152, 33, 187, 8, 191, 1, 158],⟨areaIndex (3,7,8),true,(123703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[151, 162, 27, 192, 188, 160, 4],⟨areaIndex (7,8,9),true,(97771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[151, 2, 29, 182, 200, 22, 191],⟨areaIndex (0,5,7),true,(143731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[152, 3, 30, 183, 189, 178],⟨areaIndex (2,3,7),true,(26381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[35, 3, 9, 184, 187, 175, 20],⟨areaIndex (2,7,9),true,(125317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[153, 5, 16, 1, 127, 169],⟨areaIndex (3,5,7),false,(645489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[154, 19, 12, 7, 192, 155],⟨areaIndex (1,3,8),false,(319531/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[129, 168, 32, 8, 207, 9, 205],⟨areaIndex (0,1,8),true,(30013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[130, 169, 33, 9, 183, 172],⟨areaIndex (3,4,8),true,(26047/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[27, 8, 175, 5, 209, 11, 1],⟨areaIndex (0,1,7),true,(141621/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(141621/1000000)⟩, ⟨areaIndex (3,4,8),true,(26047/250000)⟩, ⟨areaIndex (0,1,8),true,(30013/200000)⟩,
   ⟨areaIndex (1,3,8),false,(319531/500000)⟩, ⟨areaIndex (3,5,7),false,(645489/1000000)⟩, ⟨areaIndex (2,7,9),true,(125317/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(26381/250000)⟩, ⟨areaIndex (0,5,7),true,(143731/1000000)⟩, ⟨areaIndex (7,8,9),true,(97771/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(123703/1000000)⟩, ⟨areaIndex (3,4,7),true,(20049/62500)⟩, ⟨areaIndex (2,3,8),true,(8053/25000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[28, 9, 176, 6, 151, 192, 17],⟨areaIndex (1,4,7),true,(99357/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[30, 166, 10, 2, 31, 200, 8],⟨areaIndex (0,5,8),true,(137093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[31, 167, 11, 3, 35, 182, 22],⟨areaIndex (2,5,8),true,(51051/250000)⟩⟩, .regular ⟨.polynomial 25,[18, 17],⟨areaIndex (1,3,5),true,(141129/200000)⟩⟩,
   .regular ⟨.polynomial 26,[180, 18],⟨areaIndex (2,3,5),true,(699621/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 24, 195],⟨areaIndex (0,1,3),true,(69707/200000)⟩⟩,
   .regular ⟨.polynomial 27,[207, 28, 7],⟨areaIndex (0,3,4),true,(73631/250000)⟩⟩, .regular ⟨.polynomial 28,[208, 5, 178],⟨areaIndex (0,3,5),true,(323093/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[167, 198, 7],⟨areaIndex (3,4,7),false,(602627/1000000)⟩⟩, .regular ⟨.polynomial 30,[141, 6, 180],⟨areaIndex (2,3,8),false,(152449/250000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 186, 19],⟨areaIndex (2,3,8),true,(322227/1000000)⟩⟩, .regular ⟨.polynomial 32,[187, 16, 19],⟨areaIndex (2,8,9),true,(39511/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(39511/125000)⟩, ⟨areaIndex (2,3,8),true,(322227/1000000)⟩, ⟨areaIndex (2,3,8),false,(152449/250000)⟩,
   ⟨areaIndex (3,4,7),false,(602627/1000000)⟩, ⟨areaIndex (0,3,5),true,(323093/1000000)⟩, ⟨areaIndex (0,3,4),true,(73631/250000)⟩,
   ⟨areaIndex (0,1,3),true,(69707/200000)⟩, ⟨areaIndex (2,3,5),true,(699621/1000000)⟩, ⟨areaIndex (1,3,5),true,(141129/200000)⟩,
   ⟨areaIndex (2,5,8),true,(51051/250000)⟩, ⟨areaIndex (0,5,8),true,(137093/1000000)⟩, ⟨areaIndex (1,4,7),true,(99357/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[13, 21, 177],⟨areaIndex (3,4,7),true,(320891/1000000)⟩⟩, .regular ⟨.polynomial 6,[209, 0, 203, 198, 172],⟨areaIndex (2,3,7),true,(21107/200000)⟩⟩,
   .regular ⟨.polynomial 7,[199, 185, 3, 188, 146],⟨areaIndex (3,4,8),true,(104199/1000000)⟩⟩, .regular ⟨.polynomial 34,[221, 181, 214, 31, 146],⟨areaIndex (0,4,8),true,(391/4000)⟩⟩,
   .regular ⟨.polynomial 10,[181, 212, 192, 208, 32, 206, 19],⟨areaIndex (2,4,7),true,(8431/62500)⟩⟩, .regular ⟨.polynomial 11,[31, 213, 193, 13, 14, 207, 20],⟨areaIndex (2,5,7),true,(5877/40000)⟩⟩,
   .regular ⟨.polynomial 12,[187, 224, 215, 203, 218, 1, 174],⟨areaIndex (0,3,7),true,(28493/250000)⟩⟩, .regular ⟨.polynomial 39,[13, 2, 12, 214, 228, 5, 178],⟨areaIndex (0,2,7),true,(19133/200000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 191, 185, 16, 35, 194, 24],⟨areaIndex (1,4,8),true,(36141/250000)⟩⟩, .regular ⟨.polynomial 36,[4, 192, 186, 16, 197, 195, 25],⟨areaIndex (2,4,8),true,(133633/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[218, 187, 214, 198, 173, 31, 180],⟨areaIndex (1,7,8),true,(19807/200000)⟩⟩, .regular ⟨.polynomial 17,[197, 199, 203, 32, 18, 188, 181],⟨areaIndex (5,7,8),true,(99801/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(99801/1000000)⟩, ⟨areaIndex (1,7,8),true,(19807/200000)⟩, ⟨areaIndex (2,4,8),true,(133633/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(36141/250000)⟩, ⟨areaIndex (0,2,7),true,(19133/200000)⟩, ⟨areaIndex (0,3,7),true,(28493/250000)⟩,
   ⟨areaIndex (2,5,7),true,(5877/40000)⟩, ⟨areaIndex (2,4,7),true,(8431/62500)⟩, ⟨areaIndex (0,4,8),true,(391/4000)⟩,
   ⟨areaIndex (3,4,8),true,(104199/1000000)⟩, ⟨areaIndex (2,3,7),true,(21107/200000)⟩, ⟨areaIndex (3,4,7),true,(320891/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[20, 221, 16, 210, 232, 193, 187],⟨areaIndex (5,7,9),true,(8643/62500)⟩⟩, .regular ⟨.polynomial 19,[25, 6, 215],⟨areaIndex (0,1,3),true,(348593/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 202, 35],⟨areaIndex (2,3,8),true,(161119/500000)⟩⟩, .regular ⟨.polynomial 22,[12, 36, 192],⟨areaIndex (3,4,7),true,(160451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[190, 33, 225, 8, 229, 1, 196],⟨areaIndex (3,7,8),true,(123719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[189, 200, 27, 230, 226, 198, 4],⟨areaIndex (7,8,9),true,(19557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[189, 2, 29, 220, 238, 22, 229],⟨areaIndex (0,5,7),true,(36031/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[190, 3, 30, 221, 227, 216],⟨areaIndex (2,3,7),true,(1649/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[35, 3, 9, 222, 225, 213, 20],⟨areaIndex (2,7,9),true,(25093/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[191, 5, 16, 1, 165, 207],⟨areaIndex (3,5,7),false,(644933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[192, 19, 12, 7, 230, 193],⟨areaIndex (1,3,8),false,(638591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[167, 206, 32, 8, 245, 9, 243],⟨areaIndex (0,1,8),true,(9409/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(9409/62500)⟩, ⟨areaIndex (1,3,8),false,(638591/1000000)⟩, ⟨areaIndex (3,5,7),false,(644933/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(25093/200000)⟩, ⟨areaIndex (2,3,7),true,(1649/15625)⟩, ⟨areaIndex (0,5,7),true,(36031/250000)⟩,
   ⟨areaIndex (7,8,9),true,(19557/200000)⟩, ⟨areaIndex (3,7,8),true,(123719/1000000)⟩, ⟨areaIndex (3,4,7),true,(160451/500000)⟩,
   ⟨areaIndex (2,3,8),true,(161119/500000)⟩, ⟨areaIndex (0,1,3),true,(348593/1000000)⟩, ⟨areaIndex (5,7,9),true,(8643/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[168, 207, 33, 9, 221, 210],⟨areaIndex (3,4,8),true,(521/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[27, 8, 213, 5, 247, 11, 1],⟨areaIndex (0,1,7),true,(141939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[28, 9, 214, 6, 189, 230, 17],⟨areaIndex (1,4,7),true,(198941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[30, 204, 10, 2, 31, 238, 8],⟨areaIndex (0,5,8),true,(34337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[31, 205, 11, 3, 236, 191, 235],⟨areaIndex (1,2,8),true,(94317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[32, 206, 12, 4, 36, 221, 23],⟨areaIndex (2,5,8),true,(204457/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 18],⟨areaIndex (1,3,5),true,(352843/500000)⟩⟩, .regular ⟨.polynomial 26,[219, 19],⟨areaIndex (2,3,5),true,(699651/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 25, 234],⟨areaIndex (0,1,3),true,(348911/1000000)⟩⟩, .regular ⟨.polynomial 27,[246, 29, 8],⟨areaIndex (0,3,4),true,(5899/20000)⟩⟩,
   .regular ⟨.polynomial 28,[247, 6, 217],⟨areaIndex (0,3,5),true,(80837/250000)⟩⟩, .regular ⟨.polynomial 29,[206, 237, 8],⟨areaIndex (3,4,7),false,(753/1250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(753/1250)⟩, ⟨areaIndex (0,3,5),true,(80837/250000)⟩, ⟨areaIndex (0,3,4),true,(5899/20000)⟩,
   ⟨areaIndex (0,1,3),true,(348911/1000000)⟩, ⟨areaIndex (2,3,5),true,(699651/1000000)⟩, ⟨areaIndex (1,3,5),true,(352843/500000)⟩,
   ⟨areaIndex (2,5,8),true,(204457/1000000)⟩, ⟨areaIndex (1,2,8),true,(94317/1000000)⟩, ⟨areaIndex (0,5,8),true,(34337/250000)⟩,
   ⟨areaIndex (1,4,7),true,(198941/1000000)⟩, ⟨areaIndex (0,1,7),true,(141939/1000000)⟩, ⟨areaIndex (3,4,8),true,(521/5000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[180, 6, 219],⟨areaIndex (2,3,8),false,(609543/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 225, 20],⟨areaIndex (2,3,8),true,(64451/200000)⟩⟩,
   .regular ⟨.polynomial 32,[226, 17, 20],⟨areaIndex (2,8,9),true,(253/800)⟩⟩, .regular ⟨.polynomial 33,[14, 22, 216],⟨areaIndex (3,4,7),true,(320919/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[248, 0, 242, 237, 211],⟨areaIndex (2,3,7),true,(52769/500000)⟩⟩, .regular ⟨.polynomial 7,[238, 224, 3, 227, 185],⟨areaIndex (3,4,8),true,(52101/500000)⟩⟩,
   .regular ⟨.polynomial 34,[260, 220, 253, 32, 185],⟨areaIndex (0,4,8),true,(97883/1000000)⟩⟩, .regular ⟨.polynomial 10,[220, 251, 231, 247, 33, 245, 20],⟨areaIndex (2,4,7),true,(6753/50000)⟩⟩,
   .regular ⟨.polynomial 11,[32, 252, 232, 13, 14, 246, 21],⟨areaIndex (2,5,7),true,(147081/1000000)⟩⟩, .regular ⟨.polynomial 12,[226, 263, 254, 242, 257, 1, 213],⟨areaIndex (0,3,7),true,(11399/100000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 2, 12, 253, 267, 5, 217],⟨areaIndex (0,2,7),true,(9583/100000)⟩⟩, .regular ⟨.polynomial 14,[20, 230, 224, 16, 36, 233, 25],⟨areaIndex (1,4,8),true,(144729/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(144729/1000000)⟩, ⟨areaIndex (0,2,7),true,(9583/100000)⟩, ⟨areaIndex (0,3,7),true,(11399/100000)⟩,
   ⟨areaIndex (2,5,7),true,(147081/1000000)⟩, ⟨areaIndex (2,4,7),true,(6753/50000)⟩, ⟨areaIndex (0,4,8),true,(97883/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(52101/500000)⟩, ⟨areaIndex (2,3,7),true,(52769/500000)⟩, ⟨areaIndex (3,4,7),true,(320919/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(253/800)⟩, ⟨areaIndex (2,3,8),true,(64451/200000)⟩, ⟨areaIndex (2,3,8),false,(609543/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[4, 231, 225, 16, 236, 234, 26],⟨areaIndex (2,4,8),true,(8361/62500)⟩⟩, .regular ⟨.polynomial 16,[257, 226, 253, 237, 212, 32, 219],⟨areaIndex (1,7,8),true,(99037/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[236, 238, 242, 33, 18, 227, 220],⟨areaIndex (5,7,8),true,(49903/500000)⟩⟩, .regular ⟨.polynomial 40,[20, 260, 16, 249, 271, 232, 226],⟨areaIndex (5,7,9),true,(34581/250000)⟩⟩,
   .regular ⟨.polynomial 19,[26, 6, 254],⟨areaIndex (0,1,3),true,(348929/1000000)⟩⟩, .regular ⟨.polynomial 41,[266, 10, 11],⟨areaIndex (0,3,4),true,(59017/200000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 242, 37],⟨areaIndex (2,3,8),true,(322257/1000000)⟩⟩, .regular ⟨.polynomial 22,[13, 38, 232],⟨areaIndex (3,4,7),true,(320921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[230, 35, 265, 9, 269, 1, 236],⟨areaIndex (3,7,8),true,(123721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[229, 240, 29, 270, 266, 238, 5],⟨areaIndex (7,8,9),true,(24447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[229, 2, 31, 260, 278, 23, 269],⟨areaIndex (0,5,7),true,(144239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[36, 2, 9, 261, 264, 252, 20],⟨areaIndex (2,7,9),true,(15689/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(15689/125000)⟩, ⟨areaIndex (0,5,7),true,(144239/1000000)⟩, ⟨areaIndex (7,8,9),true,(24447/250000)⟩,
   ⟨areaIndex (3,7,8),true,(123721/1000000)⟩, ⟨areaIndex (3,4,7),true,(320921/1000000)⟩, ⟨areaIndex (2,3,8),true,(322257/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(59017/200000)⟩, ⟨areaIndex (0,1,3),true,(348929/1000000)⟩, ⟨areaIndex (5,7,9),true,(34581/250000)⟩,
   ⟨areaIndex (5,7,8),true,(49903/500000)⟩, ⟨areaIndex (1,7,8),true,(99037/1000000)⟩, ⟨areaIndex (2,4,8),true,(8361/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[230, 4, 16, 19, 204, 246],⟨areaIndex (3,5,7),false,(644759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[231, 19, 12, 6, 269, 232],⟨areaIndex (1,3,8),false,(15961/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[206, 245, 32, 7, 284, 9, 282],⟨areaIndex (0,1,8),true,(150691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[26, 6, 251, 22, 285, 10, 0],⟨areaIndex (0,1,7),true,(35509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[27, 7, 252, 23, 227, 268, 16],⟨areaIndex (1,4,7),true,(199011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[29, 242, 8, 23, 30, 276, 6],⟨areaIndex (0,5,8),true,(8589/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[30, 243, 9, 24, 34, 258, 21],⟨areaIndex (2,5,8),true,(102263/500000)⟩⟩, .regular ⟨.polynomial 25,[17, 16],⟨areaIndex (1,3,5),true,(705693/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[256, 17],⟨areaIndex (2,3,5),true,(87457/125000)⟩⟩, .regular ⟨.polynomial 38,[5, 23, 271],⟨areaIndex (0,1,3),true,(174513/500000)⟩⟩,
   .regular ⟨.polynomial 28,[283, 4, 253],⟨areaIndex (0,3,5),true,(10107/31250)⟩⟩, .regular ⟨.polynomial 29,[242, 273, 6],⟨areaIndex (3,4,7),false,(60233/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(60233/100000)⟩, ⟨areaIndex (0,3,5),true,(10107/31250)⟩, ⟨areaIndex (0,1,3),true,(174513/500000)⟩,
   ⟨areaIndex (2,3,5),true,(87457/125000)⟩, ⟨areaIndex (1,3,5),true,(705693/1000000)⟩, ⟨areaIndex (2,5,8),true,(102263/500000)⟩,
   ⟨areaIndex (0,5,8),true,(8589/62500)⟩, ⟨areaIndex (1,4,7),true,(199011/1000000)⟩, ⟨areaIndex (0,1,7),true,(35509/250000)⟩,
   ⟨areaIndex (0,1,8),true,(150691/1000000)⟩, ⟨areaIndex (1,3,8),false,(15961/25000)⟩, ⟨areaIndex (3,5,7),false,(644759/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 30,[216, 5, 255],⟨areaIndex (2,3,8),false,(304737/500000)⟩⟩, .regular ⟨.polynomial 31,[32, 261, 16],⟨areaIndex (2,3,8),true,(322259/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[262, 14, 16],⟨areaIndex (2,8,9),true,(3163/10000)⟩⟩, .regular ⟨.polynomial 33,[33, 18, 252],⟨areaIndex (3,4,7),true,(320923/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[253, 284, 264, 280, 27, 278, 14],⟨areaIndex (2,4,7),true,(16889/125000)⟩⟩, .regular ⟨.polynomial 11,[26, 285, 265, 9, 10, 279, 15],⟨areaIndex (2,5,7),true,(147127/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[259, 296, 287, 275, 290, 1, 246],⟨areaIndex (0,3,7),true,(28499/250000)⟩⟩, .regular ⟨.polynomial 39,[9, 2, 25, 286, 300, 38, 250],⟨areaIndex (0,2,7),true,(47941/500000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 263, 257, 12, 30, 266, 19],⟨areaIndex (1,4,8),true,(144779/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 264, 258, 12, 269, 267, 20],⟨areaIndex (2,4,8),true,(133821/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 291, 11, 280, 302, 263, 257],⟨areaIndex (5,7,9),true,(27667/200000)⟩⟩, .regular ⟨.polynomial 19,[19, 4, 285],⟨areaIndex (0,1,3),true,(43629/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(43629/125000)⟩, ⟨areaIndex (5,7,9),true,(27667/200000)⟩, ⟨areaIndex (2,4,8),true,(133821/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(144779/1000000)⟩, ⟨areaIndex (0,2,7),true,(47941/500000)⟩, ⟨areaIndex (0,3,7),true,(28499/250000)⟩,
   ⟨areaIndex (2,5,7),true,(147127/1000000)⟩, ⟨areaIndex (2,4,7),true,(16889/125000)⟩, ⟨areaIndex (3,4,7),true,(320923/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(3163/10000)⟩, ⟨areaIndex (2,3,8),true,(322259/1000000)⟩, ⟨areaIndex (2,3,8),false,(304737/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[258, 24, 293, 4, 297, 10, 264],⟨areaIndex (3,7,8),true,(61861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[257, 268, 19, 298, 294, 266, 2],⟨areaIndex (7,8,9),true,(9779/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[257, 10, 21, 288, 306, 15, 297],⟨areaIndex (0,5,7),true,(72137/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[25, 2, 37, 289, 292, 280, 12],⟨areaIndex (2,7,9),true,(125527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[258, 12, 11, 47, 232, 274],⟨areaIndex (3,5,7),false,(128941/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[259, 47, 7, 15, 297, 260],⟨areaIndex (1,3,8),false,(319197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[234, 273, 23, 16, 312, 6, 310],⟨areaIndex (0,1,8),true,(75367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[18, 6, 279, 50, 313, 7, 0],⟨areaIndex (0,1,7),true,(28413/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[19, 7, 280, 51, 255, 296, 11],⟨areaIndex (1,4,7),true,(199031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[21, 270, 8, 51, 22, 304, 6],⟨areaIndex (0,5,8),true,(137447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[22, 271, 9, 52, 25, 286, 16],⟨areaIndex (2,5,8),true,(102273/500000)⟩⟩, .regular ⟨.polynomial 28,[308, 1, 278],⟨areaIndex (0,3,5),true,(323447/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(323447/1000000)⟩, ⟨areaIndex (2,5,8),true,(102273/500000)⟩, ⟨areaIndex (0,5,8),true,(137447/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(199031/1000000)⟩, ⟨areaIndex (0,1,7),true,(28413/200000)⟩, ⟨areaIndex (0,1,8),true,(75367/500000)⟩,
   ⟨areaIndex (1,3,8),false,(319197/500000)⟩, ⟨areaIndex (3,5,7),false,(128941/200000)⟩, ⟨areaIndex (2,7,9),true,(125527/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(72137/500000)⟩, ⟨areaIndex (7,8,9),true,(9779/100000)⟩, ⟨areaIndex (3,7,8),true,(61861/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[267, 298, 3],⟨areaIndex (3,4,7),false,(60231/100000)⟩⟩, .regular ⟨.polynomial 42,[299, 47, 12],⟨areaIndex (1,3,8),true,(315759/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[48, 296, 12],⟨areaIndex (1,8,9),true,(289827/1000000)⟩⟩, .regular ⟨.polynomial 30,[243, 4, 282],⟨areaIndex (2,3,8),false,(304727/500000)⟩⟩,
   .regular ⟨.polynomial 31,[59, 288, 15],⟨areaIndex (2,3,8),true,(16113/50000)⟩⟩, .regular ⟨.polynomial 32,[289, 13, 15],⟨areaIndex (2,8,9),true,(316317/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[60, 17, 279],⟨areaIndex (3,4,7),true,(80231/250000)⟩⟩, .regular ⟨.polynomial 6,[311, 0, 305, 300, 274],⟨areaIndex (2,3,7),true,(105539/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[301, 287, 3, 290, 248],⟨areaIndex (3,4,8),true,(104203/1000000)⟩⟩, .regular ⟨.polynomial 10,[282, 313, 293, 309, 23, 307, 15],⟨areaIndex (2,4,7),true,(135129/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[55, 314, 294, 38, 11, 308, 16],⟨areaIndex (2,5,7),true,(147141/1000000)⟩⟩, .regular ⟨.polynomial 12,[288, 325, 316, 304, 319, 1, 275],⟨areaIndex (0,3,7),true,(56999/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(56999/500000)⟩, ⟨areaIndex (2,5,7),true,(147141/1000000)⟩, ⟨areaIndex (2,4,7),true,(135129/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(104203/1000000)⟩, ⟨areaIndex (2,3,7),true,(105539/1000000)⟩, ⟨areaIndex (3,4,7),true,(80231/250000)⟩,
   ⟨areaIndex (2,8,9),true,(316317/1000000)⟩, ⟨areaIndex (2,3,8),true,(16113/50000)⟩, ⟨areaIndex (2,3,8),false,(304727/500000)⟩,
   ⟨areaIndex (1,8,9),true,(289827/1000000)⟩, ⟨areaIndex (1,3,8),true,(315759/1000000)⟩, ⟨areaIndex (3,4,7),false,(60231/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 14,[15, 291, 285, 40, 58, 294, 19],⟨areaIndex (1,4,8),true,(72397/500000)⟩⟩, .regular ⟨.polynomial 36,[3, 292, 286, 40, 297, 295, 20],⟨areaIndex (2,4,8),true,(66917/500000)⟩⟩,
   .regular ⟨.polynomial 17,[296, 298, 302, 25, 41, 287, 280],⟨areaIndex (5,7,8),true,(99807/1000000)⟩⟩, .regular ⟨.polynomial 19,[19, 3, 313],⟨areaIndex (0,1,3),true,(349063/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[283, 14, 7],⟨areaIndex (1,4,8),false,(474379/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 301, 28],⟨areaIndex (2,3,8),true,(322261/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 29, 291],⟨areaIndex (3,4,7),true,(12837/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[286, 0, 22, 317, 335, 19, 326],⟨areaIndex (0,5,7),true,(36071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[287, 1, 23, 318, 287],⟨areaIndex (1,4,7),false,(15013/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[27, 32, 67, 319, 322, 310, 15],⟨areaIndex (2,7,9),true,(31383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[288, 3, 12, 14, 262, 304],⟨areaIndex (3,5,7),false,(322343/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[289, 14, 9, 5, 327, 290],⟨areaIndex (1,3,8),false,(31919/50000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(31919/50000)⟩, ⟨areaIndex (3,5,7),false,(322343/500000)⟩, ⟨areaIndex (2,7,9),true,(31383/250000)⟩,
   ⟨areaIndex (1,4,7),false,(15013/31250)⟩, ⟨areaIndex (0,5,7),true,(36071/250000)⟩, ⟨areaIndex (3,4,7),true,(12837/40000)⟩,
   ⟨areaIndex (2,3,8),true,(322261/1000000)⟩, ⟨areaIndex (1,4,8),false,(474379/1000000)⟩, ⟨areaIndex (0,1,3),true,(349063/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(99807/1000000)⟩, ⟨areaIndex (2,4,8),true,(66917/500000)⟩, ⟨areaIndex (1,4,8),true,(72397/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[264, 303, 25, 6, 342, 8, 340],⟨areaIndex (0,1,8),true,(150747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[21, 36, 309, 17, 343, 9, 0],⟨areaIndex (0,1,7),true,(71037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[22, 37, 310, 18, 285, 326, 13],⟨areaIndex (1,4,7),true,(199037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[26, 300, 38, 18, 27, 334, 7],⟨areaIndex (0,5,8),true,(68727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[27, 301, 39, 19, 55, 316, 17],⟨areaIndex (2,5,8),true,(25569/125000)⟩⟩, .regular ⟨.polynomial 25,[75, 14],⟨areaIndex (1,3,5),true,(352847/500000)⟩⟩,
   .regular ⟨.polynomial 26,[314, 15],⟨areaIndex (2,3,5),true,(699657/1000000)⟩⟩, .regular ⟨.polynomial 28,[340, 3, 310],⟨areaIndex (0,3,5),true,(161727/500000)⟩⟩,
   .regular ⟨.polynomial 29,[299, 330, 5],⟨areaIndex (3,4,7),false,(9411/15625)⟩⟩, .regular ⟨.polynomial 30,[273, 4, 312],⟨areaIndex (2,3,8),false,(76181/125000)⟩⟩,
   .regular ⟨.polynomial 32,[318, 12, 44],⟨areaIndex (2,8,9),true,(158161/500000)⟩⟩, .regular ⟨.polynomial 34,[349, 309, 342, 21, 274],⟨areaIndex (0,4,8),true,(12243/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(12243/125000)⟩, ⟨areaIndex (2,8,9),true,(158161/500000)⟩, ⟨areaIndex (2,3,8),false,(76181/125000)⟩,
   ⟨areaIndex (3,4,7),false,(9411/15625)⟩, ⟨areaIndex (0,3,5),true,(161727/500000)⟩, ⟨areaIndex (2,3,5),true,(699657/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(352847/500000)⟩, ⟨areaIndex (2,5,8),true,(25569/125000)⟩, ⟨areaIndex (0,5,8),true,(68727/500000)⟩,
   ⟨areaIndex (1,4,7),true,(199037/1000000)⟩, ⟨areaIndex (0,1,7),true,(71037/500000)⟩, ⟨areaIndex (0,1,8),true,(150747/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 10,[309, 340, 320, 336, 22, 334, 12],⟨areaIndex (2,4,7),true,(67567/500000)⟩⟩, .regular ⟨.polynomial 12,[314, 351, 342, 330, 345, 0, 301],⟨areaIndex (0,3,7),true,(113999/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 317, 311, 7, 322, 320, 15],⟨areaIndex (2,4,8),true,(133839/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 1, 337],⟨areaIndex (0,1,3),true,(349073/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[349, 4, 31],⟨areaIndex (0,3,4),true,(295147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[308, 22, 14, 339, 357, 9, 348],⟨areaIndex (0,5,7),true,(144287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[18, 53, 88, 340, 343, 331, 7],⟨areaIndex (2,7,9),true,(125533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[309, 24, 6, 35, 283, 325],⟨areaIndex (3,5,7),false,(644681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[310, 35, 5, 26, 348, 311],⟨areaIndex (1,3,8),false,(319187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[285, 324, 16, 27, 363, 5, 361],⟨areaIndex (0,1,8),true,(150751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 57, 330, 38, 364, 6, 0],⟨areaIndex (0,1,7),true,(35519/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[14, 320, 58, 38, 15, 354, 5],⟨areaIndex (0,5,8),true,(8591/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(8591/62500)⟩, ⟨areaIndex (0,1,7),true,(35519/250000)⟩, ⟨areaIndex (0,1,8),true,(150751/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(319187/500000)⟩, ⟨areaIndex (3,5,7),false,(644681/1000000)⟩, ⟨areaIndex (2,7,9),true,(125533/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(144287/1000000)⟩, ⟨areaIndex (0,3,4),true,(295147/1000000)⟩, ⟨areaIndex (0,1,3),true,(349073/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(133839/1000000)⟩, ⟨areaIndex (0,3,7),true,(113999/1000000)⟩, ⟨areaIndex (2,4,7),true,(67567/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[1, 353, 342],⟨areaIndex (0,1,9),true,(82019/250000)⟩⟩, .regular ⟨.polynomial 28,[358, 1, 328],⟨areaIndex (0,3,5),true,(5054/15625)⟩⟩,
   .regular ⟨.polynomial 10,[323, 354, 334, 350, 11, 348, 5],⟨areaIndex (2,4,7),true,(4223/31250)⟩⟩, .regular ⟨.polynomial 36,[0, 330, 324, 20, 335, 333, 7],⟨areaIndex (2,4,8),true,(1673/12500)⟩⟩,
   .regular ⟨.polynomial 18,[352, 357, 11, 346, 369, 329, 323],⟨areaIndex (4,7,9),true,(67901/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 10, 0],⟨areaIndex (2,4,9),true,(396471/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(396471/1000000)⟩, ⟨areaIndex (4,7,9),true,(67901/500000)⟩, ⟨areaIndex (2,4,8),true,(1673/12500)⟩,
   ⟨areaIndex (2,4,7),true,(4223/31250)⟩, ⟨areaIndex (0,3,5),true,(5054/15625)⟩, ⟨areaIndex (0,1,9),true,(82019/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(82019/250000)⟩, ⟨areaIndex (0,3,5),true,(5054/15625)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(94317/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(352847/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(315759/1000000)⟩, ⟨areaIndex (1,4,7),false,(15013/31250)⟩,
   ⟨areaIndex (1,4,8),false,(474379/1000000)⟩, ⟨areaIndex (1,8,9),true,(289827/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(4223/31250)⟩, ⟨areaIndex (2,4,8),true,(1673/12500)⟩, ⟨areaIndex (2,4,9),true,(396471/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(12837/40000)⟩, ⟨areaIndex (3,4,8),true,(104203/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppppStage0
