module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RppmpmStage0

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
   Bracket.fact (3,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,9),false,(130330263809/157000000000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,1,4),false,(299233/1000000)⟩, ⟨areaIndex (0,1,3),false,(377188576001/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(19580844907/200000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(94218092377/500000000000)⟩, ⟨areaIndex (0,2,3),true,(28746513/125000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,4,9) false false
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 2 4 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 5 2 3 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 8 0 1 3 4

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 8 0 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 0 2 3 4

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 1 2 3 4

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,1,3,4)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,7,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (3,4,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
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

def relation28 : Relation := .fan (0,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,4,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,4,9) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (3,4,7,8)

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

def relation43 : Relation := .affine (0,3,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,4,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 7 1 2 3 4

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 7 2 3 4 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 7 0 1 3 4

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,4,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 34, 16],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩, .regular ⟨.polynomial 0,[6, 38, 17],⟨areaIndex (0,4,8),false,(4769/10000)⟩⟩,
   .regular ⟨.polynomial 1,[37, 35, 12],⟨areaIndex (0,4,9),true,(4436/15625)⟩⟩, .regular ⟨.polynomial 2,[5, 25, 19],⟨areaIndex (2,3,8),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 3,[52, 32, 50, 35, 11],⟨areaIndex (1,2,4),true,(12427/125000)⟩⟩, .regular ⟨.polynomial 4,[52, 22, 43, 33, 10],⟨areaIndex (1,3,7),true,(3951/31250)⟩⟩,
   .regular ⟨.polynomial 5,[49, 23, 44, 31, 11],⟨areaIndex (2,3,7),true,(37903/250000)⟩⟩, .regular ⟨.polynomial 6,[50, 22, 47, 30, 9],⟨areaIndex (0,3,9),true,(18501/125000)⟩⟩,
   .regular ⟨.polynomial 7,[39, 23, 36, 31, 10],⟨areaIndex (1,3,9),true,(20957/200000)⟩⟩, .regular ⟨.polynomial 8,[51, 27, 45, 34, 14],⟨areaIndex (2,4,5),true,(137961/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[50, 19, 7, 26, 10],⟨areaIndex (0,4,8),true,(32761/250000)⟩⟩, .regular ⟨.polynomial 10,[39, 20, 38, 27, 11],⟨areaIndex (1,4,8),true,(65647/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(65647/500000)⟩, ⟨areaIndex (0,4,8),true,(32761/250000)⟩, ⟨areaIndex (2,4,5),true,(137961/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(20957/200000)⟩, ⟨areaIndex (0,3,9),true,(18501/125000)⟩, ⟨areaIndex (2,3,7),true,(37903/250000)⟩,
   ⟨areaIndex (1,3,7),true,(3951/31250)⟩, ⟨areaIndex (1,2,4),true,(12427/125000)⟩, ⟨areaIndex (2,3,8),false,(170893/250000)⟩,
   ⟨areaIndex (0,4,9),true,(4436/15625)⟩, ⟨areaIndex (0,4,8),false,(4769/10000)⟩, ⟨areaIndex (0,3,8),false,(6629/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[37, 21, 33, 28, 12],⟨areaIndex (2,4,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 12,[50, 22, 45, 29, 11],⟨areaIndex (3,8,9),true,(21763/200000)⟩⟩,
   .regular ⟨.polynomial 13,[25, 57, 34, 54, 1, 52, 13],⟨areaIndex (2,4,7),true,(73959/500000)⟩⟩, .regular ⟨.polynomial 14,[32, 56, 0, 54, 8, 51, 17],⟨areaIndex (0,5,7),true,(11689/125000)⟩⟩,
   .regular ⟨.polynomial 15,[63, 3, 56, 46, 62, 40, 19],⟨areaIndex (0,2,8),true,(127157/1000000)⟩⟩, .regular ⟨.polynomial 16,[57, 37, 34, 0, 55, 4, 13],⟨areaIndex (0,4,7),true,(164057/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[61, 29, 58, 38, 60, 30, 20],⟨areaIndex (0,7,8),true,(118971/1000000)⟩⟩, .regular ⟨.polynomial 18,[50, 30, 47, 39, 14, 31, 21],⟨areaIndex (1,7,8),true,(3821/40000)⟩⟩,
   .regular ⟨.polynomial 19,[26, 60, 23],⟨areaIndex (0,1,3),false,(249787/500000)⟩⟩, .regular ⟨.polynomial 20,[26, 10, 37],⟨areaIndex (0,3,8),false,(78107/125000)⟩⟩,
   .regular ⟨.polynomial 21,[60, 6, 36],⟨areaIndex (0,3,5),true,(34939/125000)⟩⟩, .regular ⟨.polynomial 22,[26, 11, 39],⟨areaIndex (1,3,8),false,(670047/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(670047/1000000)⟩, ⟨areaIndex (0,3,5),true,(34939/125000)⟩, ⟨areaIndex (0,3,8),false,(78107/125000)⟩,
   ⟨areaIndex (0,1,3),false,(249787/500000)⟩, ⟨areaIndex (1,7,8),true,(3821/40000)⟩, ⟨areaIndex (0,7,8),true,(118971/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(164057/1000000)⟩, ⟨areaIndex (0,2,8),true,(127157/1000000)⟩, ⟨areaIndex (0,5,7),true,(11689/125000)⟩,
   ⟨areaIndex (2,4,7),true,(73959/500000)⟩, ⟨areaIndex (3,8,9),true,(21763/200000)⟩, ⟨areaIndex (2,4,8),true,(130387/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[4, 50, 32],⟨areaIndex (1,8,9),true,(11261/40000)⟩⟩, .regular ⟨.polynomial 24,[18, 45, 37],⟨areaIndex (2,3,8),true,(84403/250000)⟩⟩,
   .regular ⟨.polynomial 25,[42, 12, 35],⟨areaIndex (3,4,9),true,(58963/200000)⟩⟩, .regular ⟨.polynomial 26,[52],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 26,[18],⟨areaIndex (2,3,4),false,(862039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[34, 46, 11, 67, 71, 0],⟨areaIndex (2,4,7),false,(8447/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[8, 42, 11, 68, 74, 21, 5],⟨areaIndex (1,7,9),true,(61651/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 43, 11, 25, 60, 54, 50],⟨areaIndex (2,7,9),true,(4003/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[3, 48, 19, 6, 73, 9, 68],⟨areaIndex (0,5,8),true,(12121/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 49, 20, 7, 4],⟨areaIndex (2,3,8),false,(159663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[5, 50, 21, 8, 5],⟨areaIndex (2,4,8),false,(431427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[6, 51, 22, 9, 58, 8],⟨areaIndex (3,8,9),true,(25099/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(25099/200000)⟩, ⟨areaIndex (2,4,8),false,(431427/1000000)⟩, ⟨areaIndex (2,3,8),false,(159663/250000)⟩,
   ⟨areaIndex (0,5,8),true,(12121/100000)⟩, ⟨areaIndex (2,7,9),true,(4003/31250)⟩, ⟨areaIndex (1,7,9),true,(61651/500000)⟩,
   ⟨areaIndex (2,4,7),false,(8447/20000)⟩, ⟨areaIndex (2,3,4),false,(862039/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (3,4,9),true,(58963/200000)⟩, ⟨areaIndex (2,3,8),true,(84403/250000)⟩, ⟨areaIndex (1,8,9),true,(11261/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[2, 48, 56, 29, 78, 76, 25],⟨areaIndex (0,4,7),true,(110689/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 49, 57, 30, 78, 14, 4],⟨areaIndex (0,5,7),true,(15857/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[4, 50, 58, 31, 33, 66, 26],⟨areaIndex (1,4,7),true,(194551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,3, true⟩,[39, 48, 3, 55, 44, 31],⟨areaIndex (0,3,8),false,(37597/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[40, 49, 4, 56, 43, 31],⟨areaIndex (1,3,8),false,(320303/500000)⟩⟩, .regular ⟨.polynomial 27,[22, 52],⟨areaIndex (0,3,4),true,(718821/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[47, 80, 5],⟨areaIndex (3,4,7),false,(267261/500000)⟩⟩, .regular ⟨.polynomial 29,[81, 5, 57],⟨areaIndex (0,3,5),true,(39107/125000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 13, 54],⟨areaIndex (1,4,9),true,(410853/1000000)⟩⟩, .regular ⟨.polynomial 31,[65, 13, 53],⟨areaIndex (2,8,9),true,(19631/62500)⟩⟩,
   .regular ⟨.polynomial 32,[62, 10, 55],⟨areaIndex (3,4,9),true,(62299/200000)⟩⟩, .regular ⟨.polynomial 3,[95, 75, 93, 78, 26],⟨areaIndex (1,2,4),true,(150123/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(150123/1000000)⟩, ⟨areaIndex (3,4,9),true,(62299/200000)⟩, ⟨areaIndex (2,8,9),true,(19631/62500)⟩,
   ⟨areaIndex (1,4,9),true,(410853/1000000)⟩, ⟨areaIndex (0,3,5),true,(39107/125000)⟩, ⟨areaIndex (3,4,7),false,(267261/500000)⟩,
   ⟨areaIndex (0,3,4),true,(718821/1000000)⟩, ⟨areaIndex (1,3,8),false,(320303/500000)⟩, ⟨areaIndex (0,3,8),false,(37597/62500)⟩,
   ⟨areaIndex (1,4,7),true,(194551/1000000)⟩, ⟨areaIndex (0,5,7),true,(15857/125000)⟩, ⟨areaIndex (0,4,7),true,(110689/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[0, 71, 77, 73, 49],⟨areaIndex (1,2,3),true,(94567/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 2, 77, 72, 20],⟨areaIndex (1,3,9),true,(27443/250000)⟩⟩,
   .regular ⟨.polynomial 34,[96, 75, 8, 2, 53],⟨areaIndex (0,2,4),true,(4053/20000)⟩⟩, .regular ⟨.polynomial 8,[0, 69, 87, 76, 56],⟨areaIndex (2,4,5),true,(142633/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 63, 15, 68, 9],⟨areaIndex (0,4,8),true,(81791/500000)⟩⟩, .regular ⟨.polynomial 36,[81, 64, 14, 69, 10],⟨areaIndex (1,4,8),true,(155773/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[79, 65, 39, 70, 11],⟨areaIndex (2,4,8),true,(73241/500000)⟩⟩, .regular ⟨.polynomial 38,[48, 66, 75, 72, 25],⟨areaIndex (3,7,8),true,(94819/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[30, 65, 10, 72, 21],⟨areaIndex (3,8,9),true,(35121/250000)⟩⟩, .regular ⟨.polynomial 13,[68, 100, 77, 15, 2, 95, 17],⟨areaIndex (2,4,7),true,(169329/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[101, 69, 16, 78, 7, 2, 29],⟨areaIndex (0,7,8),true,(124649/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 70, 87, 79, 11, 3, 30],⟨areaIndex (1,7,8),true,(25579/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(25579/250000)⟩, ⟨areaIndex (0,7,8),true,(124649/1000000)⟩, ⟨areaIndex (2,4,7),true,(169329/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(35121/250000)⟩, ⟨areaIndex (3,7,8),true,(94819/1000000)⟩, ⟨areaIndex (2,4,8),true,(73241/500000)⟩,
   ⟨areaIndex (1,4,8),true,(155773/1000000)⟩, ⟨areaIndex (0,4,8),true,(81791/500000)⟩, ⟨areaIndex (2,4,5),true,(142633/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(4053/20000)⟩, ⟨areaIndex (1,3,9),true,(27443/250000)⟩, ⟨areaIndex (1,2,3),true,(94567/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 19,[66, 18, 63],⟨areaIndex (0,1,3),false,(474753/1000000)⟩⟩, .regular ⟨.polynomial 24,[54, 81, 5],⟨areaIndex (2,3,8),true,(339431/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[78, 6, 73],⟨areaIndex (3,4,7),true,(280819/1000000)⟩⟩, .regular ⟨.polynomial 25,[79, 6, 72],⟨areaIndex (3,4,9),true,(81621/250000)⟩⟩,
   .regular ⟨.polynomial 26,[12],⟨areaIndex (2,3,4),false,(857367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[70, 2, 28, 103, 112, 93],⟨areaIndex (1,3,7),true,(25351/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[71, 3, 29, 104, 110, 16, 21],⟨areaIndex (1,7,9),true,(26439/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[72, 4, 30, 105, 110, 92],⟨areaIndex (2,3,7),true,(30421/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[73, 5, 31, 106, 17, 3],⟨areaIndex (2,4,7),false,(412783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[72, 6, 30, 3, 114, 25, 105],⟨areaIndex (0,5,7),true,(70413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[29, 14, 10, 4, 99, 93, 24],⟨areaIndex (2,7,9),true,(136747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 87, 16, 9, 6],⟨areaIndex (2,3,8),false,(123577/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(123577/200000)⟩, ⟨areaIndex (2,7,9),true,(136747/1000000)⟩, ⟨areaIndex (0,5,7),true,(70413/500000)⟩,
   ⟨areaIndex (2,4,7),false,(412783/1000000)⟩, ⟨areaIndex (2,3,7),true,(30421/200000)⟩, ⟨areaIndex (1,7,9),true,(26439/200000)⟩,
   ⟨areaIndex (1,3,7),true,(25351/200000)⟩, ⟨areaIndex (2,3,4),false,(857367/1000000)⟩, ⟨areaIndex (3,4,9),true,(81621/250000)⟩,
   ⟨areaIndex (3,4,7),true,(280819/1000000)⟩, ⟨areaIndex (2,3,8),true,(339431/1000000)⟩, ⟨areaIndex (0,1,3),false,(474753/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[7, 88, 17, 10, 7],⟨areaIndex (2,4,8),false,(53117/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[1, 17, 93, 5, 22, 31, 20],⟨areaIndex (0,4,7),true,(63287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[2, 18, 94, 6, 26, 102, 20],⟨areaIndex (1,4,7),true,(234393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[32, 86, 19, 91, 33, 1],⟨areaIndex (0,4,8),true,(16911/100000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 87],⟨areaIndex (0,3,4),true,(724499/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 88],⟨areaIndex (1,3,4),true,(351083/500000)⟩⟩,
   .regular ⟨.polynomial 28,[83, 116, 4],⟨areaIndex (3,4,7),false,(15711/31250)⟩⟩, .regular ⟨.polynomial 0,[84, 3, 95],⟨areaIndex (0,3,8),false,(58679/100000)⟩⟩,
   .regular ⟨.polynomial 29,[118, 10, 94],⟨areaIndex (0,3,5),true,(163413/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 14, 91],⟨areaIndex (1,4,9),true,(114897/250000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 102, 26],⟨areaIndex (2,3,8),true,(84981/250000)⟩⟩, .regular ⟨.polynomial 31,[103, 12, 91],⟨areaIndex (2,8,9),true,(322747/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(322747/1000000)⟩, ⟨areaIndex (2,3,8),true,(84981/250000)⟩, ⟨areaIndex (1,4,9),true,(114897/250000)⟩,
   ⟨areaIndex (0,3,5),true,(163413/500000)⟩, ⟨areaIndex (0,3,8),false,(58679/100000)⟩, ⟨areaIndex (3,4,7),false,(15711/31250)⟩,
   ⟨areaIndex (1,3,4),true,(351083/500000)⟩, ⟨areaIndex (0,3,4),true,(724499/1000000)⟩, ⟨areaIndex (0,4,8),true,(16911/100000)⟩,
   ⟨areaIndex (1,4,7),true,(234393/1000000)⟩, ⟨areaIndex (0,4,7),true,(63287/250000)⟩, ⟨areaIndex (2,4,8),false,(53117/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[132, 6, 130, 35, 23],⟨areaIndex (1,2,4),true,(79297/500000)⟩⟩, .regular ⟨.polynomial 33,[0, 108, 114, 110, 86],⟨areaIndex (1,2,3),true,(23879/250000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 22, 8, 109, 21],⟨areaIndex (1,3,9),true,(112537/1000000)⟩⟩, .regular ⟨.polynomial 34,[133, 112, 10, 2, 90],⟨areaIndex (0,2,4),true,(105233/500000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 106, 124, 113, 93],⟨areaIndex (2,4,5),true,(72601/500000)⟩⟩, .regular ⟨.polynomial 35,[12, 100, 15, 105, 10],⟨areaIndex (0,4,8),true,(90423/500000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 101, 15, 106, 11],⟨areaIndex (1,4,8),true,(86623/500000)⟩⟩, .regular ⟨.polynomial 37,[116, 102, 33, 107, 12],⟨areaIndex (2,4,8),true,(1597/10000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 103, 112, 29, 23],⟨areaIndex (3,7,8),true,(97537/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 102, 9, 109, 20],⟨areaIndex (3,8,9),true,(145029/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[105, 137, 114, 17, 2, 132, 14],⟨areaIndex (2,4,7),true,(22073/125000)⟩⟩, .regular ⟨.polynomial 17,[138, 106, 18, 115, 7, 2, 30],⟨areaIndex (0,7,8),true,(31869/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(31869/250000)⟩, ⟨areaIndex (2,4,7),true,(22073/125000)⟩, ⟨areaIndex (3,8,9),true,(145029/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(97537/1000000)⟩, ⟨areaIndex (2,4,8),true,(1597/10000)⟩, ⟨areaIndex (1,4,8),true,(86623/500000)⟩,
   ⟨areaIndex (0,4,8),true,(90423/500000)⟩, ⟨areaIndex (2,4,5),true,(72601/500000)⟩, ⟨areaIndex (0,2,4),true,(105233/500000)⟩,
   ⟨areaIndex (1,3,9),true,(112537/1000000)⟩, ⟨areaIndex (1,2,3),true,(23879/250000)⟩, ⟨areaIndex (1,2,4),true,(79297/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[10, 107, 18, 116, 11, 3, 31],⟨areaIndex (1,7,8),true,(13071/125000)⟩⟩, .regular ⟨.polynomial 19,[103, 20, 100],⟨areaIndex (0,1,3),false,(18763/40000)⟩⟩,
   .regular ⟨.polynomial 43,[136, 2, 5],⟨areaIndex (0,3,8),true,(318013/1000000)⟩⟩, .regular ⟨.polynomial 22,[102, 8, 115],⟨areaIndex (1,3,8),false,(125619/200000)⟩⟩,
   .regular ⟨.polynomial 24,[32, 120, 7],⟨areaIndex (2,3,8),true,(171321/500000)⟩⟩, .regular ⟨.polynomial 40,[117, 8, 112],⟨areaIndex (3,4,7),true,(283537/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[118, 8, 111],⟨areaIndex (3,4,9),true,(331029/1000000)⟩⟩, .regular ⟨.polynomial 26,[14],⟨areaIndex (2,3,4),false,(427399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[109, 2, 30, 142, 151, 26],⟨areaIndex (1,3,7),true,(3981/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[110, 3, 31, 143, 149, 18, 23],⟨areaIndex (1,7,9),true,(138987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[111, 4, 32, 144, 149, 131],⟨areaIndex (2,3,7),true,(76421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[112, 5, 33, 145, 19, 3],⟨areaIndex (2,4,7),false,(405349/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(405349/1000000)⟩, ⟨areaIndex (2,3,7),true,(76421/500000)⟩, ⟨areaIndex (1,7,9),true,(138987/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(3981/31250)⟩, ⟨areaIndex (2,3,4),false,(427399/500000)⟩, ⟨areaIndex (3,4,9),true,(331029/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(283537/1000000)⟩, ⟨areaIndex (2,3,8),true,(171321/500000)⟩, ⟨areaIndex (1,3,8),false,(125619/200000)⟩,
   ⟨areaIndex (0,3,8),true,(318013/1000000)⟩, ⟨areaIndex (0,1,3),false,(18763/40000)⟩, ⟨areaIndex (1,7,8),true,(13071/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[113, 124, 18, 9, 20, 4],⟨areaIndex (2,4,8),false,(417873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[112, 7, 34, 4, 154, 28, 145],⟨areaIndex (0,5,7),true,(77141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[10, 17, 13, 5, 139, 133, 26],⟨areaIndex (2,7,9),true,(139597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 9, 16, 4, 159, 158, 157],⟨areaIndex (0,1,7),true,(21453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 128, 20, 11, 8],⟨areaIndex (2,3,8),false,(301049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[0, 20, 133, 6, 25, 36, 23],⟨areaIndex (0,4,7),true,(16851/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 21, 134, 7, 29, 36, 23],⟨areaIndex (1,4,7),true,(246273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[36, 126, 22, 131, 38, 1],⟨areaIndex (0,4,8),true,(183893/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 127],⟨areaIndex (0,3,4),true,(363663/500000)⟩⟩, .regular ⟨.polynomial 41,[20, 128],⟨areaIndex (1,3,4),true,(352209/500000)⟩⟩,
   .regular ⟨.polynomial 28,[123, 156, 4],⟨areaIndex (3,4,7),false,(121571/250000)⟩⟩, .regular ⟨.polynomial 0,[124, 3, 135],⟨areaIndex (0,3,8),false,(572007/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(572007/1000000)⟩, ⟨areaIndex (3,4,7),false,(121571/250000)⟩, ⟨areaIndex (1,3,4),true,(352209/500000)⟩,
   ⟨areaIndex (0,3,4),true,(363663/500000)⟩, ⟨areaIndex (0,4,8),true,(183893/1000000)⟩, ⟨areaIndex (1,4,7),true,(246273/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(16851/62500)⟩, ⟨areaIndex (2,3,8),false,(301049/500000)⟩, ⟨areaIndex (0,1,7),true,(21453/200000)⟩,
   ⟨areaIndex (2,7,9),true,(139597/1000000)⟩, ⟨areaIndex (0,5,7),true,(77141/500000)⟩, ⟨areaIndex (2,4,8),false,(417873/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[158, 10, 134],⟨areaIndex (0,3,5),true,(170141/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 15, 131],⟨areaIndex (1,4,9),true,(23913/50000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 142, 29],⟨areaIndex (2,3,8),true,(343379/1000000)⟩⟩, .regular ⟨.polynomial 44,[28, 12, 133],⟨areaIndex (2,4,9),true,(409181/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[144, 13, 132],⟨areaIndex (2,8,9),true,(325597/1000000)⟩⟩, .regular ⟨.polynomial 3,[173, 7, 171, 39, 27],⟨areaIndex (1,2,4),true,(80587/500000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 149, 155, 151, 127],⟨areaIndex (1,2,3),true,(19161/200000)⟩⟩, .regular ⟨.polynomial 7,[0, 24, 9, 150, 23],⟨areaIndex (1,3,9),true,(5687/50000)⟩⟩,
   .regular ⟨.polynomial 34,[174, 153, 11, 2, 131],⟨areaIndex (0,2,4),true,(42613/200000)⟩⟩, .regular ⟨.polynomial 8,[0, 147, 165, 154, 134],⟨areaIndex (2,4,5),true,(18257/125000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 141, 16, 146, 11],⟨areaIndex (0,4,8),true,(190661/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 142, 16, 147, 12],⟨areaIndex (1,4,8),true,(22727/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(22727/125000)⟩, ⟨areaIndex (0,4,8),true,(190661/1000000)⟩, ⟨areaIndex (2,4,5),true,(18257/125000)⟩,
   ⟨areaIndex (0,2,4),true,(42613/200000)⟩, ⟨areaIndex (1,3,9),true,(5687/50000)⟩, ⟨areaIndex (1,2,3),true,(19161/200000)⟩,
   ⟨areaIndex (1,2,4),true,(80587/500000)⟩, ⟨areaIndex (2,8,9),true,(325597/1000000)⟩, ⟨areaIndex (2,4,9),true,(409181/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(343379/1000000)⟩, ⟨areaIndex (1,4,9),true,(23913/50000)⟩, ⟨areaIndex (0,3,5),true,(170141/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 37,[157, 143, 37, 148, 13],⟨areaIndex (2,4,8),true,(33299/200000)⟩⟩, .regular ⟨.polynomial 38,[26, 144, 153, 31, 25],⟨areaIndex (3,7,8),true,(100119/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 143, 9, 150, 25],⟨areaIndex (3,8,9),true,(37221/250000)⟩⟩, .regular ⟨.polynomial 13,[146, 178, 155, 18, 2, 173, 15],⟨areaIndex (2,4,7),true,(22839/125000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 22, 161, 24, 10, 174, 139],⟨areaIndex (0,2,7),true,(64439/500000)⟩⟩, .regular ⟨.polynomial 46,[34, 0, 13, 175, 160, 23, 33],⟨areaIndex (0,7,9),true,(1547/12500)⟩⟩,
   .regular ⟨.polynomial 17,[181, 149, 21, 158, 9, 4, 34],⟨areaIndex (0,7,8),true,(129107/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 150, 21, 159, 13, 5, 35],⟨areaIndex (1,7,8),true,(5297/50000)⟩⟩,
   .regular ⟨.polynomial 19,[146, 23, 143],⟨areaIndex (0,1,3),false,(58281/125000)⟩⟩, .regular ⟨.polynomial 43,[179, 2, 7],⟨areaIndex (0,3,8),true,(161113/500000)⟩⟩,
   .regular ⟨.polynomial 22,[145, 10, 158],⟨areaIndex (1,3,8),false,(24781/40000)⟩⟩, .regular ⟨.polynomial 24,[36, 163, 9],⟨areaIndex (2,3,8),true,(345961/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(345961/1000000)⟩, ⟨areaIndex (1,3,8),false,(24781/40000)⟩, ⟨areaIndex (0,3,8),true,(161113/500000)⟩,
   ⟨areaIndex (0,1,3),false,(58281/125000)⟩, ⟨areaIndex (1,7,8),true,(5297/50000)⟩, ⟨areaIndex (0,7,8),true,(129107/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(1547/12500)⟩, ⟨areaIndex (0,2,7),true,(64439/500000)⟩, ⟨areaIndex (2,4,7),true,(22839/125000)⟩,
   ⟨areaIndex (3,8,9),true,(37221/250000)⟩, ⟨areaIndex (3,7,8),true,(100119/1000000)⟩, ⟨areaIndex (2,4,8),true,(33299/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[160, 10, 155],⟨areaIndex (3,4,7),true,(286119/1000000)⟩⟩, .regular ⟨.polynomial 25,[161, 10, 154],⟨areaIndex (3,4,9),true,(83721/250000)⟩⟩,
   .regular ⟨.polynomial 26,[16],⟨areaIndex (2,3,4),false,(106743/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[152, 2, 33, 185, 194, 29],⟨areaIndex (1,3,7),true,(128099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[153, 3, 34, 186, 192, 20, 26],⟨areaIndex (1,7,9),true,(141793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[154, 4, 35, 187, 192, 174],⟨areaIndex (2,3,7),true,(153541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[155, 5, 36, 188, 21, 3],⟨areaIndex (2,4,7),false,(10019/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[156, 167, 20, 9, 22, 4],⟨areaIndex (2,4,8),false,(412909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[156, 162, 14, 38, 200, 26, 181],⟨areaIndex (1,2,7),true,(20517/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[156, 8, 38, 5, 198, 32, 189],⟨areaIndex (0,5,7),true,(161093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[11, 20, 14, 6, 183, 177, 29],⟨areaIndex (2,7,9),true,(70547/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 171, 22, 11, 28, 158],⟨areaIndex (1,3,8),false,(612137/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(612137/1000000)⟩, ⟨areaIndex (2,7,9),true,(70547/500000)⟩, ⟨areaIndex (0,5,7),true,(161093/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(20517/200000)⟩, ⟨areaIndex (2,4,8),false,(412909/1000000)⟩, ⟨areaIndex (2,4,7),false,(10019/25000)⟩,
   ⟨areaIndex (2,3,7),true,(153541/1000000)⟩, ⟨areaIndex (1,7,9),true,(141793/1000000)⟩, ⟨areaIndex (1,3,7),true,(128099/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(106743/125000)⟩, ⟨areaIndex (3,4,9),true,(83721/250000)⟩, ⟨areaIndex (3,4,7),true,(286119/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 172, 23, 12, 9],⟨areaIndex (2,3,8),false,(594449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[0, 23, 177, 7, 28, 40, 26],⟨areaIndex (0,4,7),true,(139197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 24, 178, 8, 32, 40, 26],⟨areaIndex (1,4,7),true,(125747/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[40, 170, 25, 175, 42, 1],⟨areaIndex (0,4,8),true,(9617/50000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 171],⟨areaIndex (0,3,4),true,(728957/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 172],⟨areaIndex (1,3,4),true,(70579/100000)⟩⟩,
   .regular ⟨.polynomial 28,[167, 200, 4],⟨areaIndex (3,4,7),false,(238753/500000)⟩⟩, .regular ⟨.polynomial 0,[168, 3, 179],⟨areaIndex (0,3,8),false,(14089/25000)⟩⟩,
   .regular ⟨.polynomial 29,[202, 10, 178],⟨areaIndex (0,3,5),true,(347093/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 16, 175],⟨areaIndex (1,4,9),true,(486287/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 186, 32],⟨areaIndex (2,3,8),true,(17333/50000)⟩⟩, .regular ⟨.polynomial 31,[187, 12, 175],⟨areaIndex (2,8,9),true,(163547/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(163547/500000)⟩, ⟨areaIndex (2,3,8),true,(17333/50000)⟩, ⟨areaIndex (1,4,9),true,(486287/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(347093/1000000)⟩, ⟨areaIndex (0,3,8),false,(14089/25000)⟩, ⟨areaIndex (3,4,7),false,(238753/500000)⟩,
   ⟨areaIndex (1,3,4),true,(70579/100000)⟩, ⟨areaIndex (0,3,4),true,(728957/1000000)⟩, ⟨areaIndex (0,4,8),true,(9617/50000)⟩,
   ⟨areaIndex (1,4,7),true,(125747/500000)⟩, ⟨areaIndex (0,4,7),true,(139197/500000)⟩, ⟨areaIndex (2,3,8),false,(594449/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 3,[216, 6, 214, 41, 27],⟨areaIndex (1,2,4),true,(162491/1000000)⟩⟩, .regular ⟨.polynomial 33,[0, 192, 198, 194, 170],⟨areaIndex (1,2,3),true,(95953/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 24, 8, 193, 23],⟨areaIndex (1,3,9),true,(57247/500000)⟩⟩, .regular ⟨.polynomial 34,[217, 196, 10, 2, 174],⟨areaIndex (0,2,4),true,(214433/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 190, 208, 197, 177],⟨areaIndex (2,4,5),true,(29301/200000)⟩⟩, .regular ⟨.polynomial 35,[12, 184, 15, 189, 10],⟨areaIndex (0,4,8),true,(196193/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 185, 15, 190, 11],⟨areaIndex (1,4,8),true,(93221/500000)⟩⟩, .regular ⟨.polynomial 37,[200, 186, 39, 191, 12],⟨areaIndex (2,4,8),true,(683/4000)⟩⟩,
   .regular ⟨.polynomial 38,[26, 187, 196, 31, 25],⟨areaIndex (3,7,8),true,(102027/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 186, 9, 193, 25],⟨areaIndex (3,8,9),true,(607/4000)⟩⟩,
   .regular ⟨.polynomial 13,[189, 221, 198, 17, 2, 216, 14],⟨areaIndex (2,4,7),true,(93211/500000)⟩⟩, .regular ⟨.polynomial 47,[226, 0, 18, 26, 225, 29, 182],⟨areaIndex (0,2,7),true,(533/4000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(533/4000)⟩, ⟨areaIndex (2,4,7),true,(93211/500000)⟩, ⟨areaIndex (3,8,9),true,(607/4000)⟩,
   ⟨areaIndex (3,7,8),true,(102027/1000000)⟩, ⟨areaIndex (2,4,8),true,(683/4000)⟩, ⟨areaIndex (1,4,8),true,(93221/500000)⟩,
   ⟨areaIndex (0,4,8),true,(196193/1000000)⟩, ⟨areaIndex (2,4,5),true,(29301/200000)⟩, ⟨areaIndex (0,2,4),true,(214433/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(57247/500000)⟩, ⟨areaIndex (1,2,3),true,(95953/1000000)⟩, ⟨areaIndex (1,2,4),true,(162491/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[223, 191, 19, 200, 8, 3, 33],⟨areaIndex (0,7,8),true,(130053/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 192, 19, 201, 12, 4, 34],⟨areaIndex (1,7,8),true,(13341/125000)⟩⟩,
   .regular ⟨.polynomial 19,[188, 21, 185],⟨areaIndex (0,1,3),false,(464617/1000000)⟩⟩, .regular ⟨.polynomial 43,[221, 2, 6],⟨areaIndex (0,3,8),true,(8127/25000)⟩⟩,
   .regular ⟨.polynomial 24,[34, 204, 7],⟨areaIndex (2,3,8),true,(43571/125000)⟩⟩, .regular ⟨.polynomial 40,[201, 8, 196],⟨areaIndex (3,4,7),true,(288027/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[202, 8, 195],⟨areaIndex (3,4,9),true,(1351/4000)⟩⟩, .regular ⟨.polynomial 26,[14],⟨areaIndex (2,3,4),false,(170699/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[193, 2, 30, 226, 235, 26],⟨areaIndex (1,3,7),true,(128589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[194, 3, 31, 227, 233, 18, 23],⟨areaIndex (1,7,9),true,(71567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[195, 4, 32, 228, 233, 215],⟨areaIndex (2,3,7),true,(77029/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[196, 5, 33, 229, 19, 3],⟨areaIndex (2,4,7),false,(7953/20000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(7953/20000)⟩, ⟨areaIndex (2,3,7),true,(77029/500000)⟩, ⟨areaIndex (1,7,9),true,(71567/500000)⟩,
   ⟨areaIndex (1,3,7),true,(128589/1000000)⟩, ⟨areaIndex (2,3,4),false,(170699/200000)⟩, ⟨areaIndex (3,4,9),true,(1351/4000)⟩,
   ⟨areaIndex (3,4,7),true,(288027/1000000)⟩, ⟨areaIndex (2,3,8),true,(43571/125000)⟩, ⟨areaIndex (0,3,8),true,(8127/25000)⟩,
   ⟨areaIndex (0,1,3),false,(464617/1000000)⟩, ⟨areaIndex (1,7,8),true,(13341/125000)⟩, ⟨areaIndex (0,7,8),true,(130053/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[197, 208, 18, 8, 20, 4],⟨areaIndex (2,4,8),false,(409661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[196, 7, 34, 4, 238, 28, 229],⟨areaIndex (0,5,7),true,(41113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[38, 17, 12, 5, 223, 217, 26],⟨areaIndex (2,7,9),true,(5687/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 211, 19, 10, 25, 198],⟨areaIndex (1,3,8),false,(303757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 212, 20, 11, 8],⟨areaIndex (2,3,8),false,(117949/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[0, 20, 217, 6, 25, 36, 23],⟨areaIndex (0,4,7),true,(141681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 21, 218, 7, 29, 36, 23],⟨areaIndex (1,4,7),true,(254423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[36, 210, 22, 215, 38, 1],⟨areaIndex (0,4,8),true,(197161/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 211],⟨areaIndex (0,3,4),true,(729903/1000000)⟩⟩, .regular ⟨.polynomial 41,[19, 212],⟨areaIndex (1,3,4),true,(353289/500000)⟩⟩,
   .regular ⟨.polynomial 28,[207, 240, 4],⟨areaIndex (3,4,7),false,(236269/500000)⟩⟩, .regular ⟨.polynomial 0,[208, 3, 219],⟨areaIndex (0,3,8),false,(558739/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(558739/1000000)⟩, ⟨areaIndex (3,4,7),false,(236269/500000)⟩, ⟨areaIndex (1,3,4),true,(353289/500000)⟩,
   ⟨areaIndex (0,3,4),true,(729903/1000000)⟩, ⟨areaIndex (0,4,8),true,(197161/1000000)⟩, ⟨areaIndex (1,4,7),true,(254423/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(141681/500000)⟩, ⟨areaIndex (2,3,8),false,(117949/200000)⟩, ⟨areaIndex (1,3,8),false,(303757/500000)⟩,
   ⟨areaIndex (2,7,9),true,(5687/40000)⟩, ⟨areaIndex (0,5,7),true,(41113/250000)⟩, ⟨areaIndex (2,4,8),false,(409661/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[242, 10, 218],⟨areaIndex (0,3,5),true,(87613/250000)⟩⟩, .regular ⟨.polynomial 30,[6, 15, 215],⟨areaIndex (1,4,9),true,(490557/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 226, 29],⟨areaIndex (2,3,8),true,(69817/200000)⟩⟩, .regular ⟨.polynomial 44,[28, 12, 217],⟨areaIndex (2,4,9),true,(421597/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[228, 13, 216],⟨areaIndex (2,8,9),true,(13127/40000)⟩⟩, .regular ⟨.polynomial 3,[257, 7, 255, 39, 26],⟨areaIndex (1,2,4),true,(40813/250000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 233, 239, 235, 211],⟨areaIndex (1,2,3),true,(48019/500000)⟩⟩, .regular ⟨.polynomial 7,[0, 24, 9, 234, 23],⟨areaIndex (1,3,9),true,(28749/250000)⟩⟩,
   .regular ⟨.polynomial 34,[258, 237, 11, 2, 215],⟨areaIndex (0,2,4),true,(107613/500000)⟩⟩, .regular ⟨.polynomial 8,[0, 231, 249, 238, 218],⟨areaIndex (2,4,5),true,(73383/500000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 225, 16, 230, 11],⟨areaIndex (0,4,8),true,(9971/50000)⟩⟩, .regular ⟨.polynomial 36,[13, 226, 16, 231, 12],⟨areaIndex (1,4,8),true,(94567/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(94567/500000)⟩, ⟨areaIndex (0,4,8),true,(9971/50000)⟩, ⟨areaIndex (2,4,5),true,(73383/500000)⟩,
   ⟨areaIndex (0,2,4),true,(107613/500000)⟩, ⟨areaIndex (1,3,9),true,(28749/250000)⟩, ⟨areaIndex (1,2,3),true,(48019/500000)⟩,
   ⟨areaIndex (1,2,4),true,(40813/250000)⟩, ⟨areaIndex (2,8,9),true,(13127/40000)⟩, ⟨areaIndex (2,4,9),true,(421597/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(69817/200000)⟩, ⟨areaIndex (1,4,9),true,(490557/1000000)⟩, ⟨areaIndex (0,3,5),true,(87613/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 37,[241, 227, 37, 232, 13],⟨areaIndex (2,4,8),true,(6931/40000)⟩⟩, .regular ⟨.polynomial 38,[26, 228, 237, 31, 25],⟨areaIndex (3,7,8),true,(3231/31250)⟩⟩,
   .regular ⟨.polynomial 39,[11, 227, 9, 234, 25],⟨areaIndex (3,8,9),true,(153749/1000000)⟩⟩, .regular ⟨.polynomial 13,[230, 262, 239, 18, 2, 257, 15],⟨areaIndex (2,4,7),true,(2947/15625)⟩⟩,
   .regular ⟨.polynomial 46,[33, 40, 12, 258, 243, 22, 32],⟨areaIndex (0,7,9),true,(25909/200000)⟩⟩, .regular ⟨.polynomial 17,[264, 232, 20, 241, 8, 3, 33],⟨areaIndex (0,7,8),true,(130663/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 233, 20, 242, 12, 4, 34],⟨areaIndex (1,7,8),true,(3351/31250)⟩⟩, .regular ⟨.polynomial 19,[229, 22, 226],⟨areaIndex (0,1,3),false,(463671/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[262, 2, 6],⟨areaIndex (0,3,8),true,(65411/200000)⟩⟩, .regular ⟨.polynomial 24,[34, 245, 7],⟨areaIndex (2,3,8),true,(7009/20000)⟩⟩,
   .regular ⟨.polynomial 40,[242, 8, 237],⟨areaIndex (3,4,7),true,(18087/62500)⟩⟩, .regular ⟨.polynomial 25,[243, 8, 236],⟨areaIndex (3,4,9),true,(339749/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(339749/1000000)⟩, ⟨areaIndex (3,4,7),true,(18087/62500)⟩, ⟨areaIndex (2,3,8),true,(7009/20000)⟩,
   ⟨areaIndex (0,3,8),true,(65411/200000)⟩, ⟨areaIndex (0,1,3),false,(463671/1000000)⟩, ⟨areaIndex (1,7,8),true,(3351/31250)⟩,
   ⟨areaIndex (0,7,8),true,(130663/1000000)⟩, ⟨areaIndex (0,7,9),true,(25909/200000)⟩, ⟨areaIndex (2,4,7),true,(2947/15625)⟩,
   ⟨areaIndex (3,8,9),true,(153749/1000000)⟩, ⟨areaIndex (3,7,8),true,(3231/31250)⟩, ⟨areaIndex (2,4,8),true,(6931/40000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 26,[14],⟨areaIndex (2,3,4),false,(426617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[234, 2, 31, 267, 276, 27],⟨areaIndex (1,3,7),true,(64459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[235, 3, 32, 268, 274, 18, 24],⟨areaIndex (1,7,9),true,(17987/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[236, 4, 33, 269, 274, 256],⟨areaIndex (2,3,7),true,(38607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[237, 5, 34, 270, 19, 3],⟨areaIndex (2,4,7),false,(395519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[238, 249, 18, 8, 20, 4],⟨areaIndex (2,4,8),false,(12733/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[238, 244, 13, 36, 282, 24, 263],⟨areaIndex (1,2,7),true,(103339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[238, 8, 36, 5, 280, 30, 271],⟨areaIndex (0,5,7),true,(1039/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[40, 18, 13, 6, 265, 259, 27],⟨areaIndex (2,7,9),true,(28581/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 253, 20, 11, 26, 240],⟨areaIndex (1,3,8),false,(60477/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 254, 21, 12, 9],⟨areaIndex (2,3,8),false,(586959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[0, 21, 259, 7, 26, 38, 24],⟨areaIndex (0,4,7),true,(57251/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(57251/200000)⟩, ⟨areaIndex (2,3,8),false,(586959/1000000)⟩, ⟨areaIndex (1,3,8),false,(60477/100000)⟩,
   ⟨areaIndex (2,7,9),true,(28581/200000)⟩, ⟨areaIndex (0,5,7),true,(1039/6250)⟩, ⟨areaIndex (1,2,7),true,(103339/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(12733/31250)⟩, ⟨areaIndex (2,4,7),false,(395519/1000000)⟩, ⟨areaIndex (2,3,7),true,(38607/250000)⟩,
   ⟨areaIndex (1,7,9),true,(17987/125000)⟩, ⟨areaIndex (1,3,7),true,(64459/500000)⟩, ⟨areaIndex (2,3,4),false,(426617/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 22, 260, 8, 30, 38, 24],⟨areaIndex (1,4,7),true,(64037/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[38, 252, 23, 257, 40, 1],⟨areaIndex (0,4,8),true,(199989/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 253],⟨areaIndex (0,3,4),true,(730513/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 254],⟨areaIndex (1,3,4),true,(353541/500000)⟩⟩,
   .regular ⟨.polynomial 28,[249, 282, 4],⟨areaIndex (3,4,7),false,(93929/200000)⟩⟩, .regular ⟨.polynomial 0,[250, 3, 261],⟨areaIndex (0,3,8),false,(555911/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[284, 10, 260],⟨areaIndex (0,3,5),true,(4403/12500)⟩⟩, .regular ⟨.polynomial 30,[6, 16, 257],⟨areaIndex (1,4,9),true,(123261/250000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 268, 30],⟨areaIndex (2,3,8),true,(17541/50000)⟩⟩, .regular ⟨.polynomial 31,[269, 12, 257],⟨areaIndex (2,8,9),true,(65781/200000)⟩⟩,
   .regular ⟨.polynomial 3,[298, 6, 296, 39, 26],⟨areaIndex (1,2,4),true,(81853/500000)⟩⟩, .regular ⟨.polynomial 33,[0, 274, 280, 276, 252],⟨areaIndex (1,2,3),true,(96089/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(96089/1000000)⟩, ⟨areaIndex (1,2,4),true,(81853/500000)⟩, ⟨areaIndex (2,8,9),true,(65781/200000)⟩,
   ⟨areaIndex (2,3,8),true,(17541/50000)⟩, ⟨areaIndex (1,4,9),true,(123261/250000)⟩, ⟨areaIndex (0,3,5),true,(4403/12500)⟩,
   ⟨areaIndex (0,3,8),false,(555911/1000000)⟩, ⟨areaIndex (3,4,7),false,(93929/200000)⟩, ⟨areaIndex (1,3,4),true,(353541/500000)⟩,
   ⟨areaIndex (0,3,4),true,(730513/1000000)⟩, ⟨areaIndex (0,4,8),true,(199989/1000000)⟩, ⟨areaIndex (1,4,7),true,(64037/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 7,[0, 24, 8, 275, 23],⟨areaIndex (1,3,9),true,(115331/1000000)⟩⟩, .regular ⟨.polynomial 34,[299, 278, 10, 2, 256],⟨areaIndex (0,2,4),true,(53927/250000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 272, 290, 279, 259],⟨areaIndex (2,4,5),true,(36731/250000)⟩⟩, .regular ⟨.polynomial 35,[12, 266, 15, 271, 10],⟨areaIndex (0,4,8),true,(100671/500000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 267, 15, 272, 11],⟨areaIndex (1,4,8),true,(9537/50000)⟩⟩, .regular ⟨.polynomial 37,[282, 268, 37, 273, 12],⟨areaIndex (2,4,8),true,(6991/40000)⟩⟩,
   .regular ⟨.polynomial 38,[26, 269, 278, 31, 25],⟨areaIndex (3,7,8),true,(104357/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 268, 9, 275, 25],⟨areaIndex (3,8,9),true,(19393/125000)⟩⟩,
   .regular ⟨.polynomial 13,[271, 303, 280, 17, 2, 298, 14],⟨areaIndex (2,4,7),true,(189921/1000000)⟩⟩, .regular ⟨.polynomial 47,[308, 0, 18, 26, 307, 29, 264],⟨areaIndex (0,2,7),true,(6737/50000)⟩⟩,
   .regular ⟨.polynomial 17,[305, 273, 19, 282, 8, 3, 33],⟨areaIndex (0,7,8),true,(2048/15625)⟩⟩, .regular ⟨.polynomial 18,[11, 274, 19, 283, 12, 4, 34],⟨areaIndex (1,7,8),true,(21513/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(21513/200000)⟩, ⟨areaIndex (0,7,8),true,(2048/15625)⟩, ⟨areaIndex (0,2,7),true,(6737/50000)⟩,
   ⟨areaIndex (2,4,7),true,(189921/1000000)⟩, ⟨areaIndex (3,8,9),true,(19393/125000)⟩, ⟨areaIndex (3,7,8),true,(104357/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(6991/40000)⟩, ⟨areaIndex (1,4,8),true,(9537/50000)⟩, ⟨areaIndex (0,4,8),true,(100671/500000)⟩,
   ⟨areaIndex (2,4,5),true,(36731/250000)⟩, ⟨areaIndex (0,2,4),true,(53927/250000)⟩, ⟨areaIndex (1,3,9),true,(115331/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 19,[270, 21, 267],⟨areaIndex (0,1,3),false,(463061/1000000)⟩⟩, .regular ⟨.polynomial 43,[303, 2, 6],⟨areaIndex (0,3,8),true,(328429/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[34, 286, 7],⟨areaIndex (2,3,8),true,(70357/200000)⟩⟩, .regular ⟨.polynomial 40,[283, 8, 278],⟨areaIndex (3,4,7),true,(290357/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[284, 8, 277],⟨areaIndex (3,4,9),true,(42643/125000)⟩⟩, .regular ⟨.polynomial 26,[14],⟨areaIndex (2,3,4),false,(213269/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[275, 2, 30, 308, 317, 26],⟨areaIndex (1,3,7),true,(25829/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[276, 3, 31, 309, 315, 18, 23],⟨areaIndex (1,7,9),true,(36089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[277, 4, 32, 310, 315, 297],⟨areaIndex (2,3,7),true,(154689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[278, 5, 33, 311, 19, 3],⟨areaIndex (2,4,7),false,(394053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[279, 290, 18, 8, 20, 4],⟨areaIndex (2,4,8),false,(405943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[278, 7, 34, 4, 320, 28, 311],⟨areaIndex (0,5,7),true,(10453/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(10453/62500)⟩, ⟨areaIndex (2,4,8),false,(405943/1000000)⟩, ⟨areaIndex (2,4,7),false,(394053/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(154689/1000000)⟩, ⟨areaIndex (1,7,9),true,(36089/250000)⟩, ⟨areaIndex (1,3,7),true,(25829/200000)⟩,
   ⟨areaIndex (2,3,4),false,(213269/250000)⟩, ⟨areaIndex (3,4,9),true,(42643/125000)⟩, ⟨areaIndex (3,4,7),true,(290357/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(70357/200000)⟩, ⟨areaIndex (0,3,8),true,(328429/1000000)⟩, ⟨areaIndex (0,1,3),false,(463061/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[38, 17, 12, 5, 305, 299, 26],⟨areaIndex (2,7,9),true,(8961/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 293, 19, 10, 25, 280],⟨areaIndex (1,3,8),false,(301569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 294, 20, 11, 8],⟨areaIndex (2,3,8),false,(585301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[0, 20, 299, 6, 25, 36, 23],⟨areaIndex (0,4,7),true,(17999/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 21, 300, 7, 29, 36, 23],⟨areaIndex (1,4,7),true,(257189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[36, 292, 22, 297, 38, 1],⟨areaIndex (0,4,8),true,(50421/250000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 293],⟨areaIndex (0,3,4),true,(365461/500000)⟩⟩, .regular ⟨.polynomial 41,[19, 294],⟨areaIndex (1,3,4),true,(141483/200000)⟩⟩,
   .regular ⟨.polynomial 28,[289, 322, 4],⟨areaIndex (3,4,7),false,(116979/250000)⟩⟩, .regular ⟨.polynomial 0,[290, 3, 301],⟨areaIndex (0,3,8),false,(69277/125000)⟩⟩,
   .regular ⟨.polynomial 29,[324, 10, 300],⟨areaIndex (0,3,5),true,(11039/31250)⟩⟩, .regular ⟨.polynomial 30,[6, 15, 297],⟨areaIndex (1,4,9),true,(98909/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(98909/200000)⟩, ⟨areaIndex (0,3,5),true,(11039/31250)⟩, ⟨areaIndex (0,3,8),false,(69277/125000)⟩,
   ⟨areaIndex (3,4,7),false,(116979/250000)⟩, ⟨areaIndex (1,3,4),true,(141483/200000)⟩, ⟨areaIndex (0,3,4),true,(365461/500000)⟩,
   ⟨areaIndex (0,4,8),true,(50421/250000)⟩, ⟨areaIndex (1,4,7),true,(257189/1000000)⟩, ⟨areaIndex (0,4,7),true,(17999/62500)⟩,
   ⟨areaIndex (2,3,8),false,(585301/1000000)⟩, ⟨areaIndex (1,3,8),false,(301569/500000)⟩, ⟨areaIndex (2,7,9),true,(8961/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 42,[15, 308, 29],⟨areaIndex (2,3,8),true,(176023/500000)⟩⟩, .regular ⟨.polynomial 44,[28, 12, 299],⟨areaIndex (2,4,9),true,(426297/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[310, 13, 298],⟨areaIndex (2,8,9),true,(10293/31250)⟩⟩, .regular ⟨.polynomial 3,[339, 7, 337, 39, 26],⟨areaIndex (1,2,4),true,(41/250)⟩⟩,
   .regular ⟨.polynomial 33,[0, 315, 321, 317, 293],⟨areaIndex (1,2,3),true,(48061/500000)⟩⟩, .regular ⟨.polynomial 7,[0, 24, 9, 316, 23],⟨areaIndex (1,3,9),true,(115559/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[340, 319, 11, 2, 297],⟨areaIndex (0,2,4),true,(216023/1000000)⟩⟩, .regular ⟨.polynomial 8,[0, 313, 331, 320, 300],⟨areaIndex (2,4,5),true,(36757/250000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 307, 16, 312, 11],⟨areaIndex (0,4,8),true,(202511/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 308, 16, 313, 12],⟨areaIndex (1,4,8),true,(95859/500000)⟩⟩,
   .regular ⟨.polynomial 37,[323, 309, 37, 314, 13],⟨areaIndex (2,4,8),true,(87841/500000)⟩⟩, .regular ⟨.polynomial 38,[26, 310, 319, 31, 25],⟨areaIndex (3,7,8),true,(52517/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(52517/500000)⟩, ⟨areaIndex (2,4,8),true,(87841/500000)⟩, ⟨areaIndex (1,4,8),true,(95859/500000)⟩,
   ⟨areaIndex (0,4,8),true,(202511/1000000)⟩, ⟨areaIndex (2,4,5),true,(36757/250000)⟩, ⟨areaIndex (0,2,4),true,(216023/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(115559/1000000)⟩, ⟨areaIndex (1,2,3),true,(48061/500000)⟩, ⟨areaIndex (1,2,4),true,(41/250)⟩,
   ⟨areaIndex (2,8,9),true,(10293/31250)⟩, ⟨areaIndex (2,4,9),true,(426297/1000000)⟩, ⟨areaIndex (2,3,8),true,(176023/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 39,[11, 309, 9, 316, 25],⟨areaIndex (3,8,9),true,(156111/1000000)⟩⟩, .regular ⟨.polynomial 13,[312, 344, 321, 18, 2, 339, 15],⟨areaIndex (2,4,7),true,(95361/500000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 40, 12, 340, 325, 22, 32],⟨areaIndex (0,7,9),true,(131751/1000000)⟩⟩, .regular ⟨.polynomial 17,[346, 314, 20, 323, 8, 3, 33],⟨areaIndex (0,7,8),true,(131351/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 315, 20, 324, 12, 4, 34],⟨areaIndex (1,7,8),true,(107791/1000000)⟩⟩, .regular ⟨.polynomial 19,[311, 22, 308],⟨areaIndex (0,1,3),false,(115663/250000)⟩⟩,
   .regular ⟨.polynomial 43,[344, 2, 6],⟨areaIndex (0,3,8),true,(65877/200000)⟩⟩, .regular ⟨.polynomial 24,[34, 327, 7],⟨areaIndex (2,3,8),true,(352723/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[324, 8, 319],⟨areaIndex (3,4,7),true,(145517/500000)⟩⟩, .regular ⟨.polynomial 25,[325, 8, 318],⟨areaIndex (3,4,9),true,(342111/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14],⟨areaIndex (2,3,4),false,(213243/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[316, 2, 31, 349, 358, 27],⟨areaIndex (1,3,7),true,(64651/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(64651/500000)⟩, ⟨areaIndex (2,3,4),false,(213243/250000)⟩, ⟨areaIndex (3,4,9),true,(342111/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(145517/500000)⟩, ⟨areaIndex (2,3,8),true,(352723/1000000)⟩, ⟨areaIndex (0,3,8),true,(65877/200000)⟩,
   ⟨areaIndex (0,1,3),false,(115663/250000)⟩, ⟨areaIndex (1,7,8),true,(107791/1000000)⟩, ⟨areaIndex (0,7,8),true,(131351/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(131751/1000000)⟩, ⟨areaIndex (2,4,7),true,(95361/500000)⟩, ⟨areaIndex (3,8,9),true,(156111/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[317, 3, 32, 350, 356, 18, 24],⟨areaIndex (1,7,9),true,(144643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[318, 4, 33, 351, 356, 338],⟨areaIndex (2,3,7),true,(154873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[319, 5, 34, 352, 19, 3],⟨areaIndex (2,4,7),false,(98259/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[320, 331, 18, 8, 20, 4],⟨areaIndex (2,4,8),false,(80979/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[320, 326, 13, 36, 364, 24, 345],⟨areaIndex (1,2,7),true,(103627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[320, 8, 36, 5, 362, 30, 353],⟨areaIndex (0,5,7),true,(1049/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[40, 18, 13, 6, 347, 341, 27],⟨areaIndex (2,7,9),true,(71837/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 335, 20, 11, 26, 322],⟨areaIndex (1,3,8),false,(150537/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 336, 21, 12, 9],⟨areaIndex (2,3,8),false,(58429/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[0, 21, 341, 7, 26, 38, 24],⟨areaIndex (0,4,7),true,(57809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 22, 342, 8, 30, 38, 24],⟨areaIndex (1,4,7),true,(257841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[38, 334, 23, 339, 40, 1],⟨areaIndex (0,4,8),true,(101361/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(101361/500000)⟩, ⟨areaIndex (1,4,7),true,(257841/1000000)⟩, ⟨areaIndex (0,4,7),true,(57809/200000)⟩,
   ⟨areaIndex (2,3,8),false,(58429/100000)⟩, ⟨areaIndex (1,3,8),false,(150537/250000)⟩, ⟨areaIndex (2,7,9),true,(71837/500000)⟩,
   ⟨areaIndex (0,5,7),true,(1049/6250)⟩, ⟨areaIndex (1,2,7),true,(103627/1000000)⟩, ⟨areaIndex (2,4,8),false,(80979/200000)⟩,
   ⟨areaIndex (2,4,7),false,(98259/250000)⟩, ⟨areaIndex (2,3,7),true,(154873/1000000)⟩, ⟨areaIndex (1,7,9),true,(144643/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 27,[20, 335],⟨areaIndex (0,3,4),true,(731201/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 336],⟨areaIndex (1,3,4),true,(707641/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[331, 364, 4],⟨areaIndex (3,4,7),false,(93371/200000)⟩⟩, .regular ⟨.polynomial 0,[332, 3, 343],⟨areaIndex (0,3,8),false,(276589/500000)⟩⟩,
   .regular ⟨.polynomial 29,[366, 10, 342],⟨areaIndex (0,3,5),true,(4423/12500)⟩⟩, .regular ⟨.polynomial 30,[6, 16, 339],⟨areaIndex (1,4,9),true,(123871/250000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 350, 30],⟨areaIndex (2,3,8),true,(352907/1000000)⟩⟩, .regular ⟨.polynomial 31,[351, 12, 339],⟨areaIndex (2,8,9),true,(164837/500000)⟩⟩,
   .regular ⟨.polynomial 3,[380, 6, 378, 39, 26],⟨areaIndex (1,2,4),true,(82099/500000)⟩⟩, .regular ⟨.polynomial 33,[0, 356, 362, 358, 334],⟨areaIndex (1,2,3),true,(6009/62500)⟩⟩,
   .regular ⟨.polynomial 7,[0, 24, 8, 357, 23],⟨areaIndex (1,3,9),true,(28929/250000)⟩⟩, .regular ⟨.polynomial 34,[381, 360, 10, 2, 338],⟨areaIndex (0,2,4),true,(54059/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(54059/250000)⟩, ⟨areaIndex (1,3,9),true,(28929/250000)⟩, ⟨areaIndex (1,2,3),true,(6009/62500)⟩,
   ⟨areaIndex (1,2,4),true,(82099/500000)⟩, ⟨areaIndex (2,8,9),true,(164837/500000)⟩, ⟨areaIndex (2,3,8),true,(352907/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(123871/250000)⟩, ⟨areaIndex (0,3,5),true,(4423/12500)⟩, ⟨areaIndex (0,3,8),false,(276589/500000)⟩,
   ⟨areaIndex (3,4,7),false,(93371/200000)⟩, ⟨areaIndex (1,3,4),true,(707641/1000000)⟩, ⟨areaIndex (0,3,4),true,(731201/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 8,[0, 354, 372, 361, 341],⟨areaIndex (2,4,5),true,(73549/500000)⟩⟩, .regular ⟨.polynomial 35,[12, 348, 15, 353, 10],⟨areaIndex (0,4,8),true,(101619/500000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 349, 15, 354, 11],⟨areaIndex (1,4,8),true,(192329/1000000)⟩⟩, .regular ⟨.polynomial 37,[364, 350, 37, 355, 12],⟨areaIndex (2,4,8),true,(176241/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[26, 351, 360, 31, 25],⟨areaIndex (3,7,8),true,(10551/100000)⟩⟩, .regular ⟨.polynomial 39,[10, 350, 9, 357, 25],⟨areaIndex (3,8,9),true,(156781/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[353, 385, 362, 17, 2, 380, 14],⟨areaIndex (2,4,7),true,(191221/1000000)⟩⟩, .regular ⟨.polynomial 47,[390, 0, 18, 26, 389, 29, 346],⟨areaIndex (0,2,7),true,(4229/31250)⟩⟩,
   .regular ⟨.polynomial 17,[387, 355, 19, 364, 8, 3, 33],⟨areaIndex (0,7,8),true,(16443/125000)⟩⟩, .regular ⟨.polynomial 18,[11, 356, 19, 365, 12, 4, 34],⟨areaIndex (1,7,8),true,(107947/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[352, 21, 349],⟨areaIndex (0,1,3),false,(462373/1000000)⟩⟩, .regular ⟨.polynomial 43,[385, 2, 6],⟨areaIndex (0,3,8),true,(165027/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(165027/500000)⟩, ⟨areaIndex (0,1,3),false,(462373/1000000)⟩, ⟨areaIndex (1,7,8),true,(107947/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(16443/125000)⟩, ⟨areaIndex (0,2,7),true,(4229/31250)⟩, ⟨areaIndex (2,4,7),true,(191221/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(156781/1000000)⟩, ⟨areaIndex (3,7,8),true,(10551/100000)⟩, ⟨areaIndex (2,4,8),true,(176241/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(192329/1000000)⟩, ⟨areaIndex (0,4,8),true,(101619/500000)⟩, ⟨areaIndex (2,4,5),true,(73549/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 24,[34, 368, 7],⟨areaIndex (2,3,8),true,(353383/1000000)⟩⟩, .regular ⟨.polynomial 40,[365, 8, 360],⟨areaIndex (3,4,7),true,(29151/100000)⟩⟩,
   .regular ⟨.polynomial 25,[366, 8, 359],⟨areaIndex (3,4,9),true,(342781/1000000)⟩⟩, .regular ⟨.polynomial 26,[14],⟨areaIndex (2,3,4),false,(426451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[357, 2, 30, 390, 399, 26],⟨areaIndex (1,3,7),true,(129411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[358, 3, 31, 391, 397, 18, 23],⟨areaIndex (1,7,9),true,(36207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[359, 4, 32, 392, 397, 379],⟨areaIndex (2,3,7),true,(155001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[360, 5, 33, 393, 19, 3],⟨areaIndex (2,4,7),false,(15693/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[361, 372, 18, 8, 20, 4],⟨areaIndex (2,4,8),false,(80833/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[360, 7, 34, 4, 402, 28, 393],⟨areaIndex (0,5,7),true,(841/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[38, 17, 12, 5, 387, 381, 26],⟨areaIndex (2,7,9),true,(17983/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 375, 19, 10, 7],⟨areaIndex (2,3,8),false,(583661/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(583661/1000000)⟩, ⟨areaIndex (2,7,9),true,(17983/125000)⟩, ⟨areaIndex (0,5,7),true,(841/5000)⟩,
   ⟨areaIndex (2,4,8),false,(80833/200000)⟩, ⟨areaIndex (2,4,7),false,(15693/40000)⟩, ⟨areaIndex (2,3,7),true,(155001/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(36207/250000)⟩, ⟨areaIndex (1,3,7),true,(129411/1000000)⟩, ⟨areaIndex (2,3,4),false,(426451/500000)⟩,
   ⟨areaIndex (3,4,9),true,(342781/1000000)⟩, ⟨areaIndex (3,4,7),true,(29151/100000)⟩, ⟨areaIndex (2,3,8),true,(353383/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[0, 19, 380, 5, 24, 35, 22],⟨areaIndex (0,4,7),true,(18107/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 20, 381, 6, 28, 35, 22],⟨areaIndex (1,4,7),true,(12913/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[35, 373, 21, 378, 37, 1],⟨areaIndex (0,4,8),true,(203371/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 374],⟨areaIndex (0,3,4),true,(365697/500000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 375],⟨areaIndex (1,3,4),true,(707797/1000000)⟩⟩, .regular ⟨.polynomial 28,[370, 403, 4],⟨areaIndex (3,4,7),false,(116547/250000)⟩⟩,
   .regular ⟨.polynomial 0,[371, 3, 382],⟨areaIndex (0,3,8),false,(552529/1000000)⟩⟩, .regular ⟨.polynomial 29,[405, 9, 381],⟨areaIndex (0,3,5),true,(1771/5000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 14, 378],⟨areaIndex (1,4,9),true,(62011/125000)⟩⟩, .regular ⟨.polynomial 42,[14, 389, 28],⟨areaIndex (2,3,8),true,(353511/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[27, 11, 380],⟨areaIndex (2,4,9),true,(85617/200000)⟩⟩, .regular ⟨.polynomial 31,[391, 12, 379],⟨areaIndex (2,8,9),true,(41233/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(41233/125000)⟩, ⟨areaIndex (2,4,9),true,(85617/200000)⟩, ⟨areaIndex (2,3,8),true,(353511/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(62011/125000)⟩, ⟨areaIndex (0,3,5),true,(1771/5000)⟩, ⟨areaIndex (0,3,8),false,(552529/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(116547/250000)⟩, ⟨areaIndex (1,3,4),true,(707797/1000000)⟩, ⟨areaIndex (0,3,4),true,(365697/500000)⟩,
   ⟨areaIndex (0,4,8),true,(203371/1000000)⟩, ⟨areaIndex (1,4,7),true,(12913/50000)⟩, ⟨areaIndex (0,4,7),true,(18107/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 3,[420, 7, 418, 38, 25],⟨areaIndex (1,2,4),true,(164333/1000000)⟩⟩, .regular ⟨.polynomial 33,[0, 396, 402, 398, 374],⟨areaIndex (1,2,3),true,(96159/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[417, 23, 10, 397, 22],⟨areaIndex (0,3,9),true,(10761/62500)⟩⟩, .regular ⟨.polynomial 34,[421, 400, 11, 2, 378],⟨areaIndex (0,2,4),true,(108191/500000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 387, 15, 392, 10],⟨areaIndex (0,4,8),true,(2037/10000)⟩⟩, .regular ⟨.polynomial 37,[402, 388, 34, 393, 11],⟨areaIndex (2,4,8),true,(176593/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 389, 398, 28, 22],⟨areaIndex (3,7,8),true,(26461/250000)⟩⟩, .regular ⟨.polynomial 39,[9, 388, 7, 395, 22],⟨areaIndex (3,8,9),true,(157247/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[391, 423, 400, 16, 2, 418, 13],⟨areaIndex (2,4,7),true,(191537/1000000)⟩⟩, .regular ⟨.polynomial 46,[30, 37, 10, 419, 404, 20, 29],⟨areaIndex (0,7,9),true,(8291/62500)⟩⟩,
   .regular ⟨.polynomial 17,[425, 393, 18, 402, 6, 3, 30],⟨areaIndex (0,7,8),true,(131679/1000000)⟩⟩, .regular ⟨.polynomial 19,[389, 19, 386],⟨areaIndex (0,1,3),false,(23109/50000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(23109/50000)⟩, ⟨areaIndex (0,7,8),true,(131679/1000000)⟩, ⟨areaIndex (0,7,9),true,(8291/62500)⟩,
   ⟨areaIndex (2,4,7),true,(191537/1000000)⟩, ⟨areaIndex (3,8,9),true,(157247/1000000)⟩, ⟨areaIndex (3,7,8),true,(26461/250000)⟩,
   ⟨areaIndex (2,4,8),true,(176593/1000000)⟩, ⟨areaIndex (0,4,8),true,(2037/10000)⟩, ⟨areaIndex (0,2,4),true,(108191/500000)⟩,
   ⟨areaIndex (0,3,9),true,(10761/62500)⟩, ⟨areaIndex (1,2,3),true,(96159/1000000)⟩, ⟨areaIndex (1,2,4),true,(164333/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 43,[422, 1, 5],⟨areaIndex (0,3,8),true,(330523/1000000)⟩⟩, .regular ⟨.polynomial 48,[24, 3, 395],⟨areaIndex (0,4,9),true,(64421/125000)⟩⟩,
   .regular ⟨.polynomial 24,[31, 406, 7],⟨areaIndex (2,3,8),true,(70769/200000)⟩⟩, .regular ⟨.polynomial 49,[6, 28, 397],⟨areaIndex (2,4,9),true,(428401/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[404, 9, 399],⟨areaIndex (3,4,7),true,(72961/250000)⟩⟩, .regular ⟨.polynomial 25,[405, 9, 398],⟨areaIndex (3,4,9),true,(343247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[395, 1, 29, 428, 395],⟨areaIndex (0,4,7),false,(58007/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[396, 2, 30, 429, 437, 394],⟨areaIndex (1,4,7),false,(113143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[397, 408, 15, 7, 397],⟨areaIndex (0,4,8),false,(425377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[398, 409, 16, 8, 441, 19, 20],⟨areaIndex (1,2,8),true,(121531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[399, 410, 17, 9, 440, 397],⟨areaIndex (1,4,8),false,(109143/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[399, 405, 13, 34, 443, 22, 424],⟨areaIndex (1,2,7),true,(83/800)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(83/800)⟩, ⟨areaIndex (1,4,8),false,(109143/250000)⟩, ⟨areaIndex (1,2,8),true,(121531/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(425377/1000000)⟩, ⟨areaIndex (1,4,7),false,(113143/250000)⟩, ⟨areaIndex (0,4,7),false,(58007/125000)⟩,
   ⟨areaIndex (3,4,9),true,(343247/1000000)⟩, ⟨areaIndex (3,4,7),true,(72961/250000)⟩, ⟨areaIndex (2,4,9),true,(428401/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(70769/200000)⟩, ⟨areaIndex (0,4,9),true,(64421/125000)⟩, ⟨areaIndex (0,3,8),true,(330523/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[30, 407, 17, 412, 421, 15],⟨areaIndex (2,4,8),true,(11041/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(11041/62500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(23109/50000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(365697/500000)⟩, ⟨areaIndex (0,3,5),true,(1771/5000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(330523/1000000)⟩, ⟨areaIndex (0,3,9),true,(10761/62500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),false,(58007/125000)⟩, ⟨areaIndex (0,4,8),false,(425377/1000000)⟩, ⟨areaIndex (0,4,9),true,(64421/125000)⟩,
   ⟨areaIndex (0,7,8),true,(131679/1000000)⟩, ⟨areaIndex (1,2,7),true,(83/800)⟩, ⟨areaIndex (1,2,8),true,(121531/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),false,(113143/250000)⟩, ⟨areaIndex (1,4,8),false,(109143/250000)⟩,
   ⟨areaIndex (1,4,9),true,(62011/125000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(70769/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,4,7),true,(191537/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(11041/62500)⟩, ⟨areaIndex (2,4,9),true,(428401/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(41233/125000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(72961/250000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(343247/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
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
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RppmpmStage0
