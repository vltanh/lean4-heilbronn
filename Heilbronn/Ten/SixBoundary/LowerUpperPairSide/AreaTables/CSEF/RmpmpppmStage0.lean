module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(33361/50000)), ((105659/1000000),(147501/500000)), ((206633/500000),(881867/1000000)), ((606037/1000000),(907/1000)), ((105659/1000000),(147501/500000)), ((24549/40000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35631/100000),(107493/125000)), ((119811/1000000),(618927/1000000)), ((68421/250000),(93181/125000)), ((345877/1000000),(216919/250000)), ((308151/500000),(1)), ((119813/1000000),(46781/62500))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(411435457/500000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,9),false,(51061038067/62500000000)⟩,
   ⟨areaIndex (2,3,9),false,(230934688629/500000000000)⟩, ⟨areaIndex (2,3,8),false,(163530787477/250000000000)⟩, ⟨areaIndex (2,3,5),false,(480783131/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,9),false,(2269486653/3906250000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,4),false,(414407423533/500000000000)⟩, ⟨areaIndex (0,2,3),false,(43933703463/50000000000)⟩,
   ⟨areaIndex (0,1,3),false,(18448889489/25000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(3213/10000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,5),true,(38216064039/62500000000)⟩,
   ⟨areaIndex (1,3,4),true,(352499/500000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(10401222873/50000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(85592576467/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (411435457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (51061038067/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (230934688629/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (163530787477/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480783131/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865733549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (2269486653/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (414407423533/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (43933703463/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (18448889489/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (3213/10000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (38216064039/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (352499/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (10401222873/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (85592576467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(2,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 4 2 3 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 7 2 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 3 1 4 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 5 2 4 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 9 2 3 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 9 2 3 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 1 2 3 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 1 2 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 8 9 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,4,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (3,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (2,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (3,4,9) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,1,3,7,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 1 7 2 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 7 3 4 8 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 8 1 2 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,2,7,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def terms44 : SignedPoly := [((1),[(2,3,8),(1,2,3)]), ((-1023/1000),[(2,3,8)]), ((1023/1000),[(1,3,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation45 : Relation := .fan (1,2,3) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (3,5,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 3 4 5 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 1 3 4 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 7 3 5 8 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 5 2 4 7 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,3,5,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (3,5,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,3,4) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,3,4,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,3,5) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 24],⟨areaIndex (4,7,8),false,(66471/250000)⟩⟩, .regular ⟨.polynomial 1,[7, 29, 21],⟨areaIndex (2,4,8),false,(246867/500000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 37, 46, 41, 14],⟨areaIndex (1,2,5),true,(56109/500000)⟩⟩, .regular ⟨.polynomial 3,[49, 34, 46, 42, 14],⟨areaIndex (1,2,4),true,(69753/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 31, 41, 35, 13],⟨areaIndex (2,4,9),true,(148847/500000)⟩⟩, .regular ⟨.polynomial 5,[35, 30, 33, 31, 11],⟨areaIndex (2,5,8),true,(54301/500000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 30, 35, 31, 10],⟨areaIndex (2,4,7),true,(111891/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 31, 36, 1, 11],⟨areaIndex (2,5,7),true,(114109/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 26, 36, 29, 13],⟨areaIndex (3,4,8),true,(18821/200000)⟩⟩, .regular ⟨.polynomial 9,[45, 22, 42, 0, 10],⟨areaIndex (1,4,8),true,(138041/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 23, 32, 1, 8],⟨areaIndex (3,8,9),true,(105729/1000000)⟩⟩, .regular ⟨.polynomial 11,[40, 1, 28, 7, 35, 47, 15],⟨areaIndex (1,4,7),true,(139693/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(139693/1000000)⟩, ⟨areaIndex (3,8,9),true,(105729/1000000)⟩, ⟨areaIndex (1,4,8),true,(138041/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(18821/200000)⟩, ⟨areaIndex (2,5,7),true,(114109/1000000)⟩, ⟨areaIndex (2,4,7),true,(111891/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(54301/500000)⟩, ⟨areaIndex (2,4,9),true,(148847/500000)⟩, ⟨areaIndex (1,2,4),true,(69753/500000)⟩,
   ⟨areaIndex (1,2,5),true,(56109/500000)⟩, ⟨areaIndex (2,4,8),false,(246867/500000)⟩, ⟨areaIndex (4,7,8),false,(66471/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 44, 31, 50, 39, 0, 14],⟨areaIndex (1,3,7),true,(63331/500000)⟩⟩, .regular ⟨.polynomial 13,[1, 40, 45, 44, 46, 42, 22],⟨areaIndex (4,7,9),true,(6191/40000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 44, 36, 35, 9, 32, 14],⟨areaIndex (2,4,8),true,(35903/250000)⟩⟩, .regular ⟨.polynomial 15,[45, 28, 33, 10, 43, 29, 16],⟨areaIndex (2,5,8),true,(4257/25000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 29, 40, 35, 44, 2, 18],⟨areaIndex (3,7,8),true,(47601/500000)⟩⟩, .regular ⟨.polynomial 17,[48, 49, 53, 40, 13, 33, 26],⟨areaIndex (4,7,9),true,(25771/125000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 50, 53, 41, 15, 34, 27],⟨areaIndex (5,7,9),true,(23747/125000)⟩⟩, .regular ⟨.polynomial 19,[40, 41, 45, 8, 49, 32, 25],⟨areaIndex (5,8,9),true,(58713/500000)⟩⟩,
   .regular ⟨.polynomial 20,[58, 7, 49],⟨areaIndex (1,2,3),true,(156331/500000)⟩⟩, .regular ⟨.polynomial 21,[27, 6, 12],⟨areaIndex (2,3,8),false,(628017/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[51, 46, 5],⟨areaIndex (2,3,8),true,(140601/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 46, 5],⟨areaIndex (2,4,9),true,(411059/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(411059/1000000)⟩, ⟨areaIndex (2,3,8),true,(140601/500000)⟩, ⟨areaIndex (2,3,8),false,(628017/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(156331/500000)⟩, ⟨areaIndex (5,8,9),true,(58713/500000)⟩, ⟨areaIndex (5,7,9),true,(23747/125000)⟩,
   ⟨areaIndex (4,7,9),true,(25771/125000)⟩, ⟨areaIndex (3,7,8),true,(47601/500000)⟩, ⟨areaIndex (2,5,8),true,(4257/25000)⟩,
   ⟨areaIndex (2,4,8),true,(35903/250000)⟩, ⟨areaIndex (4,7,9),true,(6191/40000)⟩, ⟨areaIndex (1,3,7),true,(63331/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[16, 47, 5],⟨areaIndex (2,5,9),true,(79417/200000)⟩⟩, .regular ⟨.polynomial 25,[16, 14, 38],⟨areaIndex (3,4,9),true,(146417/500000)⟩⟩,
   .regular ⟨.polynomial 26,[44, 15, 6],⟨areaIndex (3,5,9),true,(63231/200000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (1,2,5),true,(156331/500000)⟩⟩,
   .regular ⟨.polynomial 28,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[39, 20, 70, 71, 74, 65],⟨areaIndex (1,3,8),true,(98543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[40, 21, 71, 72, 70, 46, 12],⟨areaIndex (7,8,9),true,(52849/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[39, 54, 63, 69, 67, 62, 5],⟨areaIndex (3,4,7),true,(16921/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[40, 55, 64, 70, 67, 62, 5],⟨areaIndex (3,5,7),true,(211953/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[41, 56, 65, 71, 3, 10, 22],⟨areaIndex (3,7,8),true,(128931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[42, 57, 66, 72, 68, 60, 48],⟨areaIndex (4,5,7),true,(24263/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[43, 58, 67, 73, 25, 20, 48],⟨areaIndex (4,7,8),true,(108311/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(108311/1000000)⟩, ⟨areaIndex (4,5,7),true,(24263/250000)⟩, ⟨areaIndex (3,7,8),true,(128931/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(211953/500000)⟩, ⟨areaIndex (3,4,7),true,(16921/40000)⟩, ⟨areaIndex (7,8,9),true,(52849/500000)⟩,
   ⟨areaIndex (1,3,8),true,(98543/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(156331/500000)⟩,
   ⟨areaIndex (3,5,9),true,(63231/200000)⟩, ⟨areaIndex (3,4,9),true,(146417/500000)⟩, ⟨areaIndex (2,5,9),true,(79417/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[42, 4, 29, 65, 42],⟨areaIndex (2,4,7),false,(349709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[43, 28, 22, 14, 9, 72, 71],⟨areaIndex (1,5,8),true,(6627/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[9, 56, 22, 15, 69, 59],⟨areaIndex (3,4,8),true,(99993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[10, 57, 23, 16, 66, 12],⟨areaIndex (3,8,9),true,(21511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[18, 6, 64, 69, 12, 75, 2],⟨areaIndex (1,5,7),true,(14593/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[19, 7, 65, 70, 72, 26],⟨areaIndex (2,4,7),true,(124037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,4, true⟩,[43, 55, 2, 3, 73, 18],⟨areaIndex (2,4,8),true,(76113/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[44, 56, 3, 4, 73, 69, 18],⟨areaIndex (2,5,8),true,(226489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[45, 57, 4, 5, 11, 9, 25],⟨areaIndex (5,7,8),true,(154241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[45, 25, 5, 63, 24, 17, 82],⟨areaIndex (1,2,8),true,(288203/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[70, 10],⟨areaIndex (2,3,4),true,(708161/1000000)⟩⟩, .regular ⟨.polynomial 29,[71, 2],⟨areaIndex (2,3,5),true,(754091/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(754091/1000000)⟩, ⟨areaIndex (2,3,4),true,(708161/1000000)⟩, ⟨areaIndex (1,2,8),true,(288203/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(154241/1000000)⟩, ⟨areaIndex (2,5,8),true,(226489/1000000)⟩, ⟨areaIndex (2,4,8),true,(76113/500000)⟩,
   ⟨areaIndex (2,4,7),true,(124037/1000000)⟩, ⟨areaIndex (1,5,7),true,(14593/50000)⟩, ⟨areaIndex (3,8,9),true,(21511/200000)⟩,
   ⟨areaIndex (3,4,8),true,(99993/1000000)⟩, ⟨areaIndex (1,5,8),true,(6627/31250)⟩, ⟨areaIndex (2,4,7),false,(349709/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[19, 4, 66],⟨areaIndex (2,3,8),false,(587511/1000000)⟩⟩, .regular ⟨.polynomial 31,[78, 73, 15],⟨areaIndex (2,3,8),true,(314931/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 73, 32],⟨areaIndex (2,4,9),true,(84641/200000)⟩⟩, .regular ⟨.polynomial 33,[75, 74, 20],⟨areaIndex (2,8,9),true,(145849/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 12, 65],⟨areaIndex (3,4,9),true,(75137/250000)⟩⟩, .regular ⟨.polynomial 35,[32, 79, 25, 6, 24],⟨areaIndex (1,2,4),true,(14027/50000)⟩⟩,
   .regular ⟨.polynomial 36,[33, 78, 8, 83, 5],⟨areaIndex (1,2,7),true,(95113/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 79, 84, 12, 6],⟨areaIndex (2,4,7),true,(68097/500000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 80, 85, 12, 7],⟨areaIndex (2,5,7),true,(7761/50000)⟩⟩, .regular ⟨.polynomial 8,[10, 75, 7, 78, 28],⟨areaIndex (3,4,8),true,(104903/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 79, 92, 11, 65],⟨areaIndex (2,4,5),true,(22567/200000)⟩⟩, .regular ⟨.polynomial 38,[24, 72, 74, 41, 58],⟨areaIndex (4,5,9),true,(106059/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(106059/1000000)⟩, ⟨areaIndex (2,4,5),true,(22567/200000)⟩, ⟨areaIndex (3,4,8),true,(104903/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(7761/50000)⟩, ⟨areaIndex (2,4,7),true,(68097/500000)⟩, ⟨areaIndex (1,2,7),true,(95113/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(14027/50000)⟩, ⟨areaIndex (3,4,9),true,(75137/250000)⟩, ⟨areaIndex (2,8,9),true,(145849/500000)⟩,
   ⟨areaIndex (2,4,9),true,(84641/200000)⟩, ⟨areaIndex (2,3,8),true,(314931/1000000)⟩, ⟨areaIndex (2,3,8),false,(587511/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[89, 24, 84, 28, 23],⟨areaIndex (3,7,8),true,(141301/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 20, 82, 6, 2, 48, 32],⟨areaIndex (1,4,7),true,(126693/500000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 94, 9, 7, 89, 0, 64],⟨areaIndex (1,3,7),true,(144447/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 86, 76, 92, 10, 87, 26],⟨areaIndex (3,8,9),true,(26511/200000)⟩⟩,
   .regular ⟨.polynomial 14,[77, 16, 12, 85, 13, 82, 64],⟨areaIndex (2,4,8),true,(20753/125000)⟩⟩, .regular ⟨.polynomial 42,[44, 80, 100, 0, 37, 7, 36],⟨areaIndex (1,4,8),true,(90073/500000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 98, 102, 89, 12, 82, 75],⟨areaIndex (4,7,9),true,(45393/200000)⟩⟩, .regular ⟨.polynomial 18,[19, 99, 102, 90, 39, 83, 76],⟨areaIndex (5,7,9),true,(224889/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[89, 16, 9, 4, 20, 81, 74],⟨areaIndex (5,8,9),true,(64809/500000)⟩⟩, .regular ⟨.polynomial 20,[14, 6, 98],⟨areaIndex (1,2,3),true,(4157/12500)⟩⟩,
   .regular ⟨.polynomial 43,[15, 102, 93],⟨areaIndex (1,2,9),true,(281113/1000000)⟩⟩, .regular ⟨.polynomial 22,[100, 95, 10],⟨areaIndex (2,3,8),true,(327301/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(327301/1000000)⟩, ⟨areaIndex (1,2,9),true,(281113/1000000)⟩, ⟨areaIndex (1,2,3),true,(4157/12500)⟩,
   ⟨areaIndex (5,8,9),true,(64809/500000)⟩, ⟨areaIndex (5,7,9),true,(224889/1000000)⟩, ⟨areaIndex (4,7,9),true,(45393/200000)⟩,
   ⟨areaIndex (1,4,8),true,(90073/500000)⟩, ⟨areaIndex (2,4,8),true,(20753/125000)⟩, ⟨areaIndex (3,8,9),true,(26511/200000)⟩,
   ⟨areaIndex (1,3,7),true,(144447/1000000)⟩, ⟨areaIndex (1,4,7),true,(126693/500000)⟩, ⟨areaIndex (3,7,8),true,(141301/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[15, 95, 4],⟨areaIndex (2,5,9),true,(473109/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 74, 86],⟨areaIndex (3,8,9),false,(496097/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 10, 87],⟨areaIndex (3,4,9),true,(165229/500000)⟩⟩, .regular ⟨.polynomial 26,[93, 11, 6],⟨areaIndex (3,5,9),true,(355173/1000000)⟩⟩,
   .support 44 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [4, 85] ⟨areaIndex (1,3,8),true,(105261/1000000)⟩, .regular ⟨.polynomial 27,[7],⟨areaIndex (1,2,5),true,(4157/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[86, 101, 110, 23, 114, 31, 3],⟨areaIndex (3,4,7),true,(450871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[87, 102, 111, 24, 114, 31, 3],⟨areaIndex (3,5,7),true,(115013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[88, 103, 112, 25, 3, 8, 16],⟨areaIndex (3,7,8),true,(145271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[89, 104, 113, 26, 115, 22, 21],⟨areaIndex (4,5,7),true,(106873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[90, 105, 114, 27, 16, 17, 95],⟨areaIndex (4,7,8),true,(59319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[89, 4, 27, 112, 54, 104],⟨areaIndex (3,5,7),false,(656891/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(656891/1000000)⟩, ⟨areaIndex (4,7,8),true,(59319/500000)⟩, ⟨areaIndex (4,5,7),true,(106873/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(145271/1000000)⟩, ⟨areaIndex (3,5,7),true,(115013/250000)⟩, ⟨areaIndex (3,4,7),true,(450871/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(4157/12500)⟩, ⟨areaIndex (1,3,8),true,(105261/1000000)⟩, ⟨areaIndex (3,5,9),true,(355173/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(165229/500000)⟩, ⟨areaIndex (3,8,9),false,(496097/1000000)⟩, ⟨areaIndex (2,5,9),true,(473109/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[55, 4, 27, 113, 55],⟨areaIndex (2,5,7),false,(88487/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[56, 103, 41, 13, 91, 26],⟨areaIndex (2,4,8),false,(211919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[57, 104, 42, 14, 39, 107],⟨areaIndex (3,4,8),true,(106171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[58, 105, 43, 15, 114, 11],⟨areaIndex (3,8,9),true,(137703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[39, 7, 112, 117, 18, 42],⟨areaIndex (1,2,7),true,(98263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[40, 8, 113, 118, 35, 125, 23],⟨areaIndex (1,4,7),true,(288051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[41, 9, 114, 119, 43, 25],⟨areaIndex (2,4,7),true,(138379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[42, 10, 115, 120, 94, 17],⟨areaIndex (3,7,9),false,(81821/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[93, 105, 4, 5, 44, 33, 19],⟨areaIndex (2,5,8),true,(253883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[94, 106, 5, 6, 13, 11, 25],⟨areaIndex (5,7,8),true,(34451/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[94, 25, 6, 112, 24, 16, 23],⟨areaIndex (1,2,8),true,(148913/500000)⟩⟩, .regular ⟨.polynomial 0,[119, 12],⟨areaIndex (2,3,4),true,(89811/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(89811/125000)⟩, ⟨areaIndex (1,2,8),true,(148913/500000)⟩, ⟨areaIndex (5,7,8),true,(34451/200000)⟩,
   ⟨areaIndex (2,5,8),true,(253883/1000000)⟩, ⟨areaIndex (3,7,9),false,(81821/200000)⟩, ⟨areaIndex (2,4,7),true,(138379/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(288051/1000000)⟩, ⟨areaIndex (1,2,7),true,(98263/1000000)⟩, ⟨areaIndex (3,8,9),true,(137703/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(106171/1000000)⟩, ⟨areaIndex (2,4,8),false,(211919/500000)⟩, ⟨areaIndex (2,5,7),false,(88487/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[120, 2],⟨areaIndex (2,3,5),true,(154421/200000)⟩⟩, .regular ⟨.polynomial 45,[8, 34, 126],⟨areaIndex (1,2,3),true,(33571/100000)⟩⟩,
   .regular ⟨.polynomial 30,[69, 5, 116],⟨areaIndex (2,3,8),false,(560117/1000000)⟩⟩, .regular ⟨.polynomial 31,[128, 123, 18],⟨areaIndex (2,3,8),true,(331271/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 123, 33],⟨areaIndex (2,4,9),true,(57293/125000)⟩⟩, .regular ⟨.polynomial 34,[14, 13, 114],⟨areaIndex (3,4,9),true,(168437/500000)⟩⟩,
   .regular ⟨.polynomial 46,[120, 14, 33],⟨areaIndex (3,5,9),true,(360321/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 44, 25, 7, 74],⟨areaIndex (1,2,4),true,(76301/250000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 128, 9, 133, 5],⟨areaIndex (1,2,7),true,(10519/100000)⟩⟩, .regular ⟨.polynomial 6,[9, 129, 134, 40, 6],⟨areaIndex (2,4,7),true,(146861/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 130, 135, 13, 7],⟨areaIndex (2,5,7),true,(170351/1000000)⟩⟩, .regular ⟨.polynomial 8,[11, 125, 7, 128, 78],⟨areaIndex (3,4,8),true,(107637/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(107637/1000000)⟩, ⟨areaIndex (2,5,7),true,(170351/1000000)⟩, ⟨areaIndex (2,4,7),true,(146861/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(10519/100000)⟩, ⟨areaIndex (1,2,4),true,(76301/250000)⟩, ⟨areaIndex (3,5,9),true,(360321/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(168437/500000)⟩, ⟨areaIndex (2,4,9),true,(57293/125000)⟩, ⟨areaIndex (2,3,8),true,(331271/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(560117/1000000)⟩, ⟨areaIndex (1,2,3),true,(33571/100000)⟩, ⟨areaIndex (2,3,5),true,(154421/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[4, 129, 142, 12, 115],⟨areaIndex (2,4,5),true,(5831/50000)⟩⟩, .regular ⟨.polynomial 47,[0, 122, 8, 124, 23],⟨areaIndex (4,5,9),true,(1577/12500)⟩⟩,
   .regular ⟨.polynomial 48,[139, 16, 134, 30, 25],⟨areaIndex (3,7,8),true,(83069/500000)⟩⟩, .regular ⟨.polynomial 12,[15, 143, 9, 6, 138, 21, 113],⟨areaIndex (1,3,7),true,(2468/15625)⟩⟩,
   .regular ⟨.polynomial 49,[127, 139, 125, 15, 2, 12, 118],⟨areaIndex (5,8,9),true,(141207/1000000)⟩⟩, .regular ⟨.polynomial 50,[149, 6, 34, 35, 1, 4, 84],⟨areaIndex (1,4,7),true,(79509/250000)⟩⟩,
   .regular ⟨.polynomial 51,[132, 137, 1, 143, 11, 138, 29],⟨areaIndex (3,8,9),true,(39053/250000)⟩⟩, .regular ⟨.polynomial 52,[9, 133, 32, 18, 139, 136, 31],⟨areaIndex (2,4,8),true,(43351/250000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 131, 151, 0, 38, 8, 87],⟨areaIndex (1,4,8),true,(190789/1000000)⟩⟩, .regular ⟨.polynomial 17,[21, 149, 153, 140, 13, 133, 126],⟨areaIndex (4,7,9),true,(115827/500000)⟩⟩,
   .regular ⟨.polynomial 18,[21, 150, 153, 141, 40, 134, 127],⟨areaIndex (5,7,9),true,(22997/100000)⟩⟩, .regular ⟨.polynomial 20,[14, 7, 148],⟨areaIndex (1,2,3),true,(178071/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(178071/500000)⟩, ⟨areaIndex (5,7,9),true,(22997/100000)⟩, ⟨areaIndex (4,7,9),true,(115827/500000)⟩,
   ⟨areaIndex (1,4,8),true,(190789/1000000)⟩, ⟨areaIndex (2,4,8),true,(43351/250000)⟩, ⟨areaIndex (3,8,9),true,(39053/250000)⟩,
   ⟨areaIndex (1,4,7),true,(79509/250000)⟩, ⟨areaIndex (5,8,9),true,(141207/1000000)⟩, ⟨areaIndex (1,3,7),true,(2468/15625)⟩,
   ⟨areaIndex (3,7,8),true,(83069/500000)⟩, ⟨areaIndex (4,5,9),true,(1577/12500)⟩, ⟨areaIndex (2,4,5),true,(5831/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 43,[15, 152, 143],⟨areaIndex (1,2,9),true,(29119/100000)⟩⟩, .regular ⟨.polynomial 53,[92, 150, 14],⟨areaIndex (3,5,7),false,(643649/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[151, 146, 11],⟨areaIndex (2,3,8),true,(176069/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 146, 4],⟨areaIndex (2,5,9),true,(493321/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 125, 137],⟨areaIndex (3,8,9),false,(493363/1000000)⟩⟩, .regular ⟨.polynomial 54,[3, 33, 6],⟨areaIndex (3,5,9),false,(12856/15625)⟩⟩,
   .regular ⟨.polynomial 26,[144, 11, 13],⟨areaIndex (3,5,9),true,(390419/1000000)⟩⟩, .regular ⟨.polynomial 27,[7],⟨areaIndex (1,2,5),true,(178071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[136, 151, 160, 23, 163, 31, 1],⟨areaIndex (3,5,7),true,(243449/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[137, 152, 161, 24, 163, 20, 19],⟨areaIndex (4,5,7),true,(889/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[138, 153, 162, 25, 13, 14, 143],⟨areaIndex (4,7,8),true,(121523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[102, 2, 24, 160, 102],⟨areaIndex (2,5,7),false,(163551/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(163551/500000)⟩, ⟨areaIndex (4,7,8),true,(121523/1000000)⟩, ⟨areaIndex (4,5,7),true,(889/8000)⟩,
   ⟨areaIndex (3,5,7),true,(243449/500000)⟩, ⟨areaIndex (1,2,5),true,(178071/500000)⟩, ⟨areaIndex (3,5,9),true,(390419/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(12856/15625)⟩, ⟨areaIndex (3,8,9),false,(493363/1000000)⟩, ⟨areaIndex (2,5,9),true,(493321/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(176069/500000)⟩, ⟨areaIndex (3,5,7),false,(643649/1000000)⟩, ⟨areaIndex (1,2,9),true,(29119/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[103, 150, 39, 9, 138, 23],⟨areaIndex (2,4,8),false,(98893/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[104, 151, 40, 10, 37, 154],⟨areaIndex (3,4,8),true,(109777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[105, 152, 41, 11, 161, 7],⟨areaIndex (3,8,9),true,(161113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[36, 24, 159, 164, 15, 40],⟨areaIndex (1,2,7),true,(54291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[37, 25, 160, 165, 40, 20],⟨areaIndex (2,4,7),true,(74043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[38, 26, 161, 166, 140, 12],⟨areaIndex (3,7,9),false,(201053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[139, 151, 3, 4, 41, 29, 14],⟨areaIndex (2,5,8),true,(52809/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[140, 152, 4, 5, 10, 9, 20],⟨areaIndex (5,7,8),true,(180279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[14, 27, 5, 158, 20, 12, 19],⟨areaIndex (1,2,8),true,(63011/200000)⟩⟩, .regular ⟨.polynomial 0,[165, 10],⟨areaIndex (2,3,4),true,(721373/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[166, 2],⟨areaIndex (2,3,5),true,(780129/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 31, 172],⟨areaIndex (1,2,3),true,(179767/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(179767/500000)⟩, ⟨areaIndex (2,3,5),true,(780129/1000000)⟩, ⟨areaIndex (2,3,4),true,(721373/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(63011/200000)⟩, ⟨areaIndex (5,7,8),true,(180279/1000000)⟩, ⟨areaIndex (2,5,8),true,(52809/200000)⟩,
   ⟨areaIndex (3,7,9),false,(201053/500000)⟩, ⟨areaIndex (2,4,7),true,(74043/500000)⟩, ⟨areaIndex (1,2,7),true,(54291/500000)⟩,
   ⟨areaIndex (3,8,9),true,(161113/1000000)⟩, ⟨areaIndex (3,4,8),true,(109777/1000000)⟩, ⟨areaIndex (2,4,8),false,(98893/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[115, 5, 162],⟨areaIndex (2,3,8),false,(109991/200000)⟩⟩, .regular ⟨.polynomial 32,[8, 168, 27],⟨areaIndex (2,4,9),true,(23637/50000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 11, 159],⟨areaIndex (3,4,9),true,(36389/100000)⟩⟩, .regular ⟨.polynomial 46,[165, 12, 34],⟨areaIndex (3,5,9),true,(9883/25000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 39, 20, 6, 119],⟨areaIndex (1,2,4),true,(329481/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 173, 8, 178, 4],⟨areaIndex (1,2,7),true,(28519/250000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 174, 179, 34, 5],⟨areaIndex (2,4,7),true,(151311/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 175, 180, 12, 6],⟨areaIndex (2,5,7),true,(88287/500000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 170, 29, 173, 123],⟨areaIndex (3,4,8),true,(110073/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 174, 187, 11, 160],⟨areaIndex (2,4,5),true,(59743/500000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 167, 8, 169, 21],⟨areaIndex (4,5,9),true,(139233/1000000)⟩⟩, .regular ⟨.polynomial 48,[184, 15, 179, 26, 23],⟨areaIndex (3,7,8),true,(23711/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(23711/125000)⟩, ⟨areaIndex (4,5,9),true,(139233/1000000)⟩, ⟨areaIndex (2,4,5),true,(59743/500000)⟩,
   ⟨areaIndex (3,4,8),true,(110073/1000000)⟩, ⟨areaIndex (2,5,7),true,(88287/500000)⟩, ⟨areaIndex (2,4,7),true,(151311/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(28519/250000)⟩, ⟨areaIndex (1,2,4),true,(329481/1000000)⟩, ⟨areaIndex (3,5,9),true,(9883/25000)⟩,
   ⟨areaIndex (3,4,9),true,(36389/100000)⟩, ⟨areaIndex (2,4,9),true,(23637/50000)⟩, ⟨areaIndex (2,3,8),false,(109991/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[14, 188, 9, 6, 183, 42, 158],⟨areaIndex (1,3,7),true,(169131/1000000)⟩⟩, .regular ⟨.polynomial 49,[172, 184, 170, 14, 2, 34, 163],⟨areaIndex (5,8,9),true,(150427/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[176, 181, 0, 187, 10, 182, 26],⟨areaIndex (3,8,9),true,(36321/200000)⟩⟩, .regular ⟨.polynomial 52,[8, 177, 28, 16, 183, 180, 37],⟨areaIndex (2,4,8),true,(182591/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 175, 195, 0, 32, 7, 131],⟨areaIndex (1,4,8),true,(10159/50000)⟩⟩, .regular ⟨.polynomial 17,[19, 193, 197, 184, 12, 177, 170],⟨areaIndex (4,7,9),true,(117647/500000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 194, 197, 185, 34, 178, 171],⟨areaIndex (5,7,9),true,(46841/200000)⟩⟩, .regular ⟨.polynomial 20,[13, 6, 192],⟨areaIndex (1,2,3),true,(376207/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 196, 187],⟨areaIndex (1,2,9),true,(75019/250000)⟩⟩, .regular ⟨.polynomial 53,[136, 194, 13],⟨areaIndex (3,5,7),false,(318713/500000)⟩⟩,
   .regular ⟨.polynomial 22,[195, 190, 10],⟨areaIndex (2,3,8),true,(46961/125000)⟩⟩, .regular ⟨.polynomial 24,[15, 190, 4],⟨areaIndex (2,5,9),true,(503779/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(503779/1000000)⟩, ⟨areaIndex (2,3,8),true,(46961/125000)⟩, ⟨areaIndex (3,5,7),false,(318713/500000)⟩,
   ⟨areaIndex (1,2,9),true,(75019/250000)⟩, ⟨areaIndex (1,2,3),true,(376207/1000000)⟩, ⟨areaIndex (5,7,9),true,(46841/200000)⟩,
   ⟨areaIndex (4,7,9),true,(117647/500000)⟩, ⟨areaIndex (1,4,8),true,(10159/50000)⟩, ⟨areaIndex (2,4,8),true,(182591/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(36321/200000)⟩, ⟨areaIndex (5,8,9),true,(150427/1000000)⟩, ⟨areaIndex (1,3,7),true,(169131/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 25,[15, 9, 181],⟨areaIndex (3,4,9),true,(192339/500000)⟩⟩, .regular ⟨.polynomial 54,[3, 31, 6],⟨areaIndex (3,5,9),false,(805327/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[188, 11, 12],⟨areaIndex (3,5,9),true,(53129/125000)⟩⟩, .regular ⟨.polynomial 27,[7],⟨areaIndex (1,2,5),true,(376207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[180, 195, 204, 22, 208, 30, 3],⟨areaIndex (3,4,7),true,(489847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[181, 196, 205, 23, 208, 30, 2],⟨areaIndex (3,5,7),true,(255857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[182, 197, 206, 24, 208, 20, 19],⟨areaIndex (4,5,7),true,(3577/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[183, 198, 207, 25, 14, 15, 188],⟨areaIndex (4,7,8),true,(124977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[147, 2, 24, 205, 147],⟨areaIndex (2,3,7),false,(27339/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[148, 3, 25, 206, 148],⟨areaIndex (2,5,7),false,(151143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[149, 196, 39, 11, 184, 24],⟨areaIndex (2,4,8),false,(184439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[150, 197, 40, 12, 150],⟨areaIndex (2,5,8),false,(54789/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(54789/125000)⟩, ⟨areaIndex (2,4,8),false,(184439/500000)⟩, ⟨areaIndex (2,5,7),false,(151143/500000)⟩,
   ⟨areaIndex (2,3,7),false,(27339/125000)⟩, ⟨areaIndex (4,7,8),true,(124977/1000000)⟩, ⟨areaIndex (4,5,7),true,(3577/31250)⟩,
   ⟨areaIndex (3,5,7),true,(255857/500000)⟩, ⟨areaIndex (3,4,7),true,(489847/1000000)⟩, ⟨areaIndex (1,2,5),true,(376207/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(53129/125000)⟩, ⟨areaIndex (3,5,9),false,(805327/1000000)⟩, ⟨areaIndex (3,4,9),true,(192339/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[151, 198, 41, 13, 38, 201],⟨areaIndex (3,4,8),true,(14061/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[152, 199, 42, 14, 208, 10],⟨areaIndex (3,8,9),true,(46397/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[37, 26, 206, 211, 18, 41],⟨areaIndex (1,2,7),true,(23379/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[38, 27, 207, 212, 41, 23],⟨areaIndex (2,4,7),true,(4777/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[185, 197, 2, 3, 41, 30, 16],⟨areaIndex (2,5,8),true,(8447/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[186, 198, 3, 4, 11, 10, 22],⟨areaIndex (5,7,8),true,(93553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[20, 0, 30, 204, 157, 9],⟨areaIndex (2,3,8),false,(108069/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[17, 29, 5, 205, 23, 15, 22],⟨areaIndex (1,2,8),true,(1037/3125)⟩⟩,
   .regular ⟨.polynomial 29,[212, 2],⟨areaIndex (2,3,5),true,(196739/250000)⟩⟩, .regular ⟨.polynomial 45,[6, 32, 218],⟨areaIndex (1,2,3),true,(189513/500000)⟩⟩,
   .regular ⟨.polynomial 55,[219, 6, 17],⟨areaIndex (2,3,4),true,(735711/1000000)⟩⟩, .regular ⟨.polynomial 31,[4, 220, 215],⟨areaIndex (3,7,8),false,(70869/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(70869/200000)⟩, ⟨areaIndex (2,3,4),true,(735711/1000000)⟩, ⟨areaIndex (1,2,3),true,(189513/500000)⟩,
   ⟨areaIndex (2,3,5),true,(196739/250000)⟩, ⟨areaIndex (1,2,8),true,(1037/3125)⟩, ⟨areaIndex (2,3,8),false,(108069/200000)⟩,
   ⟨areaIndex (5,7,8),true,(93553/500000)⟩, ⟨areaIndex (2,5,8),true,(8447/31250)⟩, ⟨areaIndex (2,4,7),true,(4777/31250)⟩,
   ⟨areaIndex (1,2,7),true,(23379/200000)⟩, ⟨areaIndex (3,8,9),true,(46397/250000)⟩, ⟨areaIndex (3,4,8),true,(14061/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 32,[8, 215, 30],⟨areaIndex (2,4,9),true,(240579/500000)⟩⟩, .regular ⟨.polynomial 46,[211, 11, 35],⟨areaIndex (3,5,9),true,(85803/200000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 40, 22, 3, 165],⟨areaIndex (1,2,4),true,(355091/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 219, 7, 224, 8],⟨areaIndex (1,2,7),true,(30587/250000)⟩⟩,
   .regular ⟨.polynomial 56,[225, 2, 223, 22, 167],⟨areaIndex (3,7,9),true,(48229/500000)⟩⟩, .regular ⟨.polynomial 37,[2, 218, 231, 6, 204],⟨areaIndex (2,4,5),true,(123843/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 211, 5, 213, 19],⟨areaIndex (4,5,9),true,(15253/100000)⟩⟩, .regular ⟨.polynomial 39,[228, 23, 223, 26, 7],⟨areaIndex (2,4,7),true,(40341/250000)⟩⟩,
   .regular ⟨.polynomial 48,[229, 14, 224, 26, 8],⟨areaIndex (2,5,7),true,(183409/1000000)⟩⟩, .regular ⟨.polynomial 48,[230, 15, 225, 27, 23],⟨areaIndex (3,7,8),true,(42999/200000)⟩⟩,
   .regular ⟨.polynomial 57,[35, 217, 42, 220, 22],⟨areaIndex (3,4,8),true,(59227/500000)⟩⟩, .regular ⟨.polynomial 49,[218, 230, 216, 14, 4, 36, 209],⟨areaIndex (5,8,9),true,(80359/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(80359/500000)⟩, ⟨areaIndex (3,4,8),true,(59227/500000)⟩, ⟨areaIndex (3,7,8),true,(42999/200000)⟩,
   ⟨areaIndex (2,5,7),true,(183409/1000000)⟩, ⟨areaIndex (2,4,7),true,(40341/250000)⟩, ⟨areaIndex (4,5,9),true,(15253/100000)⟩,
   ⟨areaIndex (2,4,5),true,(123843/1000000)⟩, ⟨areaIndex (3,7,9),true,(48229/500000)⟩, ⟨areaIndex (1,2,7),true,(30587/250000)⟩,
   ⟨areaIndex (1,2,4),true,(355091/1000000)⟩, ⟨areaIndex (3,5,9),true,(85803/200000)⟩, ⟨areaIndex (2,4,9),true,(240579/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[222, 227, 0, 233, 10, 228, 26],⟨areaIndex (3,8,9),true,(105023/500000)⟩⟩, .regular ⟨.polynomial 52,[5, 223, 29, 16, 229, 226, 39],⟨areaIndex (2,4,8),true,(95703/500000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 221, 241, 0, 34, 3, 177],⟨areaIndex (1,4,8),true,(217033/1000000)⟩⟩, .regular ⟨.polynomial 18,[18, 239, 242, 230, 35, 10, 216],⟨areaIndex (5,7,9),true,(239683/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[237, 8, 35],⟨areaIndex (2,3,4),true,(744211/1000000)⟩⟩, .regular ⟨.polynomial 53,[238, 8, 35],⟨areaIndex (2,3,5),true,(788123/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[239, 234, 8],⟨areaIndex (2,3,8),true,(80199/200000)⟩⟩, .regular ⟨.polynomial 25,[8, 6, 224],⟨areaIndex (3,4,9),true,(843/2000)⟩⟩,
   .regular ⟨.polynomial 26,[230, 7, 8],⟨areaIndex (3,5,9),true,(115941/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[221, 236, 245, 17, 249, 4, 1],⟨areaIndex (3,4,7),true,(518537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[222, 237, 246, 18, 249, 4, 1],⟨areaIndex (3,5,7),true,(269663/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[223, 238, 247, 19, 249, 17, 16],⟨areaIndex (4,5,7),true,(2961/25000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(2961/25000)⟩, ⟨areaIndex (3,5,7),true,(269663/500000)⟩, ⟨areaIndex (3,4,7),true,(518537/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(115941/250000)⟩, ⟨areaIndex (3,4,9),true,(843/2000)⟩, ⟨areaIndex (2,3,8),true,(80199/200000)⟩,
   ⟨areaIndex (2,3,5),true,(788123/1000000)⟩, ⟨areaIndex (2,3,4),true,(744211/1000000)⟩, ⟨areaIndex (5,7,9),true,(239683/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(217033/1000000)⟩, ⟨areaIndex (2,4,8),true,(95703/500000)⟩, ⟨areaIndex (3,8,9),true,(105023/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[224, 239, 248, 20, 9, 10, 229],⟨areaIndex (4,7,8),true,(64303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[223, 3, 17, 246, 188, 238],⟨areaIndex (3,5,7),false,(630521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[189, 3, 17, 247, 189],⟨areaIndex (2,3,7),false,(36853/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[190, 4, 18, 248, 190],⟨areaIndex (2,5,7),false,(137337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[191, 238, 35, 9, 191],⟨areaIndex (2,5,8),false,(82601/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[192, 239, 36, 10, 248, 8],⟨areaIndex (3,8,9),true,(214571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,8, false⟩,[35, 20, 246, 251, 1, 240],⟨areaIndex (5,7,8),false,(254833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[224, 236, 1, 20, 8, 7, 15],⟨areaIndex (5,7,8),true,(39107/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[6, 0, 22, 242, 195, 5],⟨areaIndex (2,3,8),false,(519123/1000000)⟩⟩, .regular ⟨.polynomial 59,[254, 24, 10],⟨areaIndex (2,3,5),true,(163147/200000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 255, 250],⟨areaIndex (3,7,8),false,(333123/1000000)⟩⟩, .regular ⟨.polynomial 39,[256, 10, 251, 13, 0],⟨areaIndex (2,4,7),true,(90333/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(90333/500000)⟩, ⟨areaIndex (3,7,8),false,(333123/1000000)⟩, ⟨areaIndex (2,3,5),true,(163147/200000)⟩,
   ⟨areaIndex (2,3,8),false,(519123/1000000)⟩, ⟨areaIndex (5,7,8),true,(39107/200000)⟩, ⟨areaIndex (5,7,8),false,(254833/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(214571/1000000)⟩, ⟨areaIndex (2,5,8),false,(82601/200000)⟩, ⟨areaIndex (2,5,7),false,(137337/500000)⟩,
   ⟨areaIndex (2,3,7),false,(36853/200000)⟩, ⟨areaIndex (3,5,7),false,(630521/1000000)⟩, ⟨areaIndex (4,7,8),true,(64303/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 48,[257, 4, 252, 13, 1],⟨areaIndex (2,5,7),true,(41031/200000)⟩⟩, .regular ⟨.polynomial 48,[258, 5, 253, 14, 9],⟨areaIndex (3,7,8),true,(248811/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[248, 13, 0, 245, 7],⟨areaIndex (3,4,8),true,(17217/125000)⟩⟩, .regular ⟨.polynomial 52,[3, 249, 14, 5, 255, 252, 13],⟨areaIndex (2,4,8),true,(51687/250000)⟩⟩,
   .regular ⟨.polynomial 58,[261, 4, 18],⟨areaIndex (2,3,4),true,(792203/1000000)⟩⟩, .regular ⟨.polynomial 53,[262, 4, 18],⟨areaIndex (2,3,5),true,(837481/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[263, 258, 4],⟨areaIndex (2,3,8),true,(434811/1000000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (3,4,5),false,(162519/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[3],⟨areaIndex (2,4,5),false,(207797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[243, 6, 5, 2, 0, 1],⟨areaIndex (4,5,8),false,(92619/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(92619/1000000)⟩, ⟨areaIndex (2,4,5),false,(207797/1000000)⟩, ⟨areaIndex (3,4,5),false,(162519/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(434811/1000000)⟩, ⟨areaIndex (2,3,5),true,(837481/1000000)⟩, ⟨areaIndex (2,3,4),true,(792203/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(51687/250000)⟩, ⟨areaIndex (3,4,8),true,(17217/125000)⟩, ⟨areaIndex (3,7,8),true,(248811/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(41031/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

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
  exact false_of_endpoints (l := 253) (u := 0)
    (index := areaIndex (4,5,8)) (low := (93/1000))
    (high := (92619/1000000)) hb20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpppmStage0
