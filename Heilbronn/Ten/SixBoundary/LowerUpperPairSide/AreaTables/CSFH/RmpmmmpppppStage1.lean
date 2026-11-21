module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((26099/200000),(721/1000)), ((106957/1000000),(201211/500000)), ((491977/1000000),(204899/250000)), ((60691/100000),(907/1000)), ((29289/100000),(756801/1000000)), ((60691/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((468651/1000000),(204899/250000)), ((26099/200000),(584293/1000000)), ((21391/200000),(15683/25000)), ((274449/1000000),(448527/500000)), ((813793/1000000),(1)), ((391493/1000000),(361969/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(432091922713/500000000000)⟩, ⟨areaIndex (2,4,5),false,(15629701731/20000000000)⟩, ⟨areaIndex (2,3,5),false,(954246139/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(688594909/1000000000)⟩, ⟨areaIndex (1,4,5),false,(756801/1000000)⟩, ⟨areaIndex (1,3,5),false,(990052999/1000000000)⟩,
   ⟨areaIndex (1,2,9),false,(257953226191/500000000000)⟩, ⟨areaIndex (1,2,3),false,(646363573/1000000000)⟩, ⟨areaIndex (0,2,3),false,(109180607/125000000)⟩,
   ⟨areaIndex (0,1,4),false,(657929259/1000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(29289/100000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(60691/100000)⟩,
   ⟨areaIndex (1,3,4),true,(276156247/1000000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(72976044491/200000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(36290183831/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (432091922713/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (15629701731/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954246139/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (688594909/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (756801/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990052999/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (257953226191/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (646363573/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (109180607/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (657929259/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (29289/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (60691/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (276156247/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (72976044491/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (36290183831/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 5 2 3 4 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 7 2 3 5 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 5 1 3 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 4 1 2 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 8 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,2,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,3,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,1,4) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (1,4,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,3,4) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,4,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (3,5,7) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 5 1 3 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 8 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 5 7 0 1 4 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,1,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 25, 21],⟨areaIndex (3,5,7),false,(768247/1000000)⟩⟩, .regular ⟨.polynomial 1,[47, 27, 41, 37, 9],⟨areaIndex (1,2,5),true,(259/2500)⟩⟩,
   .regular ⟨.polynomial 2,[28, 24, 27, 25, 5],⟨areaIndex (2,5,7),true,(133287/1000000)⟩⟩, .regular ⟨.polynomial 3,[29, 19, 27, 22, 6],⟨areaIndex (3,5,9),true,(10629/100000)⟩⟩,
   .regular ⟨.polynomial 4,[30, 14, 1, 19, 3],⟨areaIndex (2,5,8),true,(100147/1000000)⟩⟩, .regular ⟨.polynomial 5,[23, 3, 27, 37, 30, 36, 8],⟨areaIndex (1,5,7),true,(3341/25000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 34, 2, 41, 30, 0, 6],⟨areaIndex (1,3,7),true,(20101/200000)⟩⟩, .regular ⟨.polynomial 7,[40, 2, 24, 5, 37, 33, 8],⟨areaIndex (1,3,8),true,(130307/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 24, 28, 41, 36, 35, 14],⟨areaIndex (3,4,7),true,(2921/25000)⟩⟩, .regular ⟨.polynomial 9,[45, 21, 35, 39, 7, 26, 14],⟨areaIndex (2,4,8),true,(101129/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 3, 35],⟨areaIndex (1,2,3),true,(57301/200000)⟩⟩, .regular ⟨.polynomial 11,[36, 33, 2],⟨areaIndex (2,3,4),true,(7571/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(7571/25000)⟩, ⟨areaIndex (1,2,3),true,(57301/200000)⟩, ⟨areaIndex (2,4,8),true,(101129/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(2921/25000)⟩, ⟨areaIndex (1,3,8),true,(130307/1000000)⟩, ⟨areaIndex (1,3,7),true,(20101/200000)⟩,
   ⟨areaIndex (1,5,7),true,(3341/25000)⟩, ⟨areaIndex (2,5,8),true,(100147/1000000)⟩, ⟨areaIndex (3,5,9),true,(10629/100000)⟩,
   ⟨areaIndex (2,5,7),true,(133287/1000000)⟩, ⟨areaIndex (1,2,5),true,(259/2500)⟩, ⟨areaIndex (3,5,7),false,(768247/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 7, 24],⟨areaIndex (2,4,5),true,(73569/250000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (1,2,5),true,(57301/200000)⟩⟩,
   .regular ⟨.polynomial 14,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 14,[41],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (2,4,5),false,(17429/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[26, 47, 54, 59, 58, 6, 5],⟨areaIndex (2,3,8),true,(74973/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[24, 38, 46, 53, 51, 6, 34],⟨areaIndex (3,4,7),true,(163843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[25, 39, 47, 54, 11, 1, 32],⟨areaIndex (3,7,8),true,(6851/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[26, 40, 48, 55, 50, 10, 31],⟨areaIndex (4,7,8),true,(18893/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[25, 33, 50, 51, 56, 43, 18],⟨areaIndex (2,7,8),true,(1959/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[25, 3, 44, 47, 68, 67, 66],⟨areaIndex (0,1,7),true,(65033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[26, 4, 45, 48, 9, 55, 54],⟨areaIndex (1,5,7),true,(20317/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(20317/62500)⟩, ⟨areaIndex (0,1,7),true,(65033/500000)⟩, ⟨areaIndex (2,7,8),true,(1959/20000)⟩,
   ⟨areaIndex (4,7,8),true,(18893/200000)⟩, ⟨areaIndex (3,7,8),true,(6851/50000)⟩, ⟨areaIndex (3,4,7),true,(163843/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(74973/250000)⟩, ⟨areaIndex (2,4,5),false,(17429/25000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(57301/200000)⟩, ⟨areaIndex (2,4,5),true,(73569/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[27, 5, 46, 49, 50, 11],⟨areaIndex (2,5,7),true,(66737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[28, 6, 47, 50, 10, 44],⟨areaIndex (3,5,7),false,(324723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[29, 7, 48, 51, 9, 10],⟨areaIndex (4,5,7),false,(22007/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 37, 7, 42, 59, 3],⟨areaIndex (1,5,8),true,(66729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 38, 8, 43, 54, 3],⟨areaIndex (2,5,8),true,(118493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 39, 8, 41, 73, 72, 6],⟨areaIndex (0,1,8),true,(65353/500000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 40],⟨areaIndex (2,3,5),true,(3489/5000)⟩⟩, .regular ⟨.polynomial 17,[1, 68, 61],⟨areaIndex (0,1,4),true,(158353/500000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 4, 44],⟨areaIndex (1,4,5),true,(159729/500000)⟩⟩, .regular ⟨.polynomial 19,[58, 55, 14],⟨areaIndex (2,3,4),true,(349843/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[24, 5, 46],⟨areaIndex (2,4,5),true,(156311/500000)⟩⟩, .regular ⟨.polynomial 21,[50, 15, 45],⟨areaIndex (3,5,7),true,(16151/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(16151/50000)⟩, ⟨areaIndex (2,4,5),true,(156311/500000)⟩, ⟨areaIndex (2,3,4),true,(349843/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(159729/500000)⟩, ⟨areaIndex (0,1,4),true,(158353/500000)⟩, ⟨areaIndex (2,3,5),true,(3489/5000)⟩,
   ⟨areaIndex (0,1,8),true,(65353/500000)⟩, ⟨areaIndex (2,5,8),true,(118493/1000000)⟩, ⟨areaIndex (1,5,8),true,(66729/500000)⟩,
   ⟨areaIndex (4,5,7),false,(22007/40000)⟩, ⟨areaIndex (3,5,7),false,(324723/500000)⟩, ⟨areaIndex (2,5,7),true,(66737/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 2,[5, 58, 61, 1, 39],⟨areaIndex (2,5,7),true,(27293/200000)⟩⟩, .regular ⟨.polynomial 22,[69, 51, 30, 33, 11],⟨areaIndex (1,3,9),true,(103357/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 54, 62, 57, 41],⟨areaIndex (3,5,9),true,(106803/1000000)⟩⟩, .regular ⟨.polynomial 23,[82, 8, 78, 25, 44],⟨areaIndex (0,2,5),true,(29257/200000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 50, 3, 55, 14],⟨areaIndex (2,5,8),true,(23893/200000)⟩⟩, .regular ⟨.polynomial 24,[55, 27, 69, 10, 3, 4, 41],⟨areaIndex (1,3,7),true,(15281/125000)⟩⟩,
   .regular ⟨.polynomial 9,[31, 54, 11, 72, 28, 59, 47],⟨areaIndex (2,4,8),true,(29843/250000)⟩⟩, .regular ⟨.polynomial 10,[78, 1, 68],⟨areaIndex (1,2,3),true,(38531/125000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 3, 56],⟨areaIndex (2,4,5),true,(331837/1000000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(38531/125000)⟩⟩,
   .regular ⟨.polynomial 14,[15],⟨areaIndex (3,4,5),false,(1511/5000)⟩⟩, .regular ⟨.polynomial 15,[13],⟨areaIndex (2,4,5),false,(650157/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(650157/1000000)⟩, ⟨areaIndex (3,4,5),false,(1511/5000)⟩, ⟨areaIndex (1,2,5),true,(38531/125000)⟩,
   ⟨areaIndex (2,4,5),true,(331837/1000000)⟩, ⟨areaIndex (1,2,3),true,(38531/125000)⟩, ⟨areaIndex (2,4,8),true,(29843/250000)⟩,
   ⟨areaIndex (1,3,7),true,(15281/125000)⟩, ⟨areaIndex (2,5,8),true,(23893/200000)⟩, ⟨areaIndex (0,2,5),true,(29257/200000)⟩,
   ⟨areaIndex (3,5,9),true,(106803/1000000)⟩, ⟨areaIndex (1,3,9),true,(103357/1000000)⟩, ⟨areaIndex (2,5,7),true,(27293/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(668163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[56, 74, 7, 84, 79, 6, 66],⟨areaIndex (4,7,8),true,(97987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[56, 70, 78, 85, 83, 16, 66],⟨areaIndex (3,4,7),true,(43079/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[55, 63, 23, 81, 7, 17, 20],⟨areaIndex (2,3,8),true,(363453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[56, 64, 24, 82, 87, 74, 15],⟨areaIndex (2,7,8),true,(98341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[57, 65, 25, 83, 11, 2, 17],⟨areaIndex (3,7,8),true,(155749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[58, 66, 26, 84, 16, 70, 15],⟨areaIndex (3,8,9),true,(2999/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 4, 77, 80, 101, 100, 23],⟨areaIndex (0,1,7),true,(2132/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 5, 78, 81, 16, 95, 94],⟨areaIndex (0,5,7),true,(13263/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 6, 79, 82, 11, 89, 24],⟨areaIndex (1,5,7),true,(175689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 7, 80, 83, 27, 13],⟨areaIndex (2,5,7),true,(8957/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 8, 81, 84, 44, 78],⟨areaIndex (3,5,7),false,(64157/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(64157/100000)⟩, ⟨areaIndex (2,5,7),true,(8957/62500)⟩, ⟨areaIndex (1,5,7),true,(175689/500000)⟩,
   ⟨areaIndex (0,5,7),true,(13263/100000)⟩, ⟨areaIndex (0,1,7),true,(2132/15625)⟩, ⟨areaIndex (3,8,9),true,(2999/31250)⟩,
   ⟨areaIndex (3,7,8),true,(155749/1000000)⟩, ⟨areaIndex (2,7,8),true,(98341/1000000)⟩, ⟨areaIndex (2,3,8),true,(363453/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(43079/250000)⟩, ⟨areaIndex (4,7,8),true,(97987/1000000)⟩, ⟨areaIndex (2,3,4),false,(668163/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 9, 82, 85, 12, 13],⟨areaIndex (4,5,7),false,(7988/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 71, 7, 76, 17, 15, 96],⟨areaIndex (1,2,8),true,(35291/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 72, 8, 77, 94, 4],⟨areaIndex (1,5,8),true,(13891/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 73, 9, 78, 32, 4],⟨areaIndex (2,5,8),true,(30481/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 74, 14, 76, 32, 107, 8],⟨areaIndex (0,1,8),true,(70799/500000)⟩⟩, .regular ⟨.polynomial 16,[12, 75],⟨areaIndex (2,3,5),true,(698191/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 103, 96],⟨areaIndex (0,1,4),true,(163799/500000)⟩⟩, .regular ⟨.polynomial 18,[97, 4, 79],⟨areaIndex (1,4,5),true,(32491/100000)⟩⟩,
   .regular ⟨.polynomial 19,[93, 90, 17],⟨areaIndex (2,3,4),true,(89579/250000)⟩⟩, .regular ⟨.polynomial 20,[26, 5, 81],⟨areaIndex (2,4,5),true,(41787/125000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 92, 95, 0, 21],⟨areaIndex (2,5,7),true,(143709/1000000)⟩⟩, .regular ⟨.polynomial 22,[103, 85, 29, 32, 11],⟨areaIndex (1,3,9),true,(54163/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(54163/500000)⟩, ⟨areaIndex (2,5,7),true,(143709/1000000)⟩, ⟨areaIndex (2,4,5),true,(41787/125000)⟩,
   ⟨areaIndex (2,3,4),true,(89579/250000)⟩, ⟨areaIndex (1,4,5),true,(32491/100000)⟩, ⟨areaIndex (0,1,4),true,(163799/500000)⟩,
   ⟨areaIndex (2,3,5),true,(698191/1000000)⟩, ⟨areaIndex (0,1,8),true,(70799/500000)⟩, ⟨areaIndex (2,5,8),true,(30481/250000)⟩,
   ⟨areaIndex (1,5,8),true,(13891/100000)⟩, ⟨areaIndex (1,2,8),true,(35291/200000)⟩, ⟨areaIndex (4,5,7),false,(7988/15625)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 3,[6, 88, 96, 91, 23],⟨areaIndex (3,5,9),true,(110123/1000000)⟩⟩, .regular ⟨.polynomial 23,[116, 7, 112, 27, 78],⟨areaIndex (0,2,5),true,(152449/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 84, 3, 89, 14],⟨areaIndex (2,5,8),true,(122039/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 12, 94, 13, 9, 105, 27],⟨areaIndex (1,3,8),true,(201667/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[90, 30, 104, 10, 4, 5, 76],⟨areaIndex (1,3,7),true,(63161/500000)⟩⟩, .regular ⟨.polynomial 9,[33, 89, 11, 107, 31, 94, 82],⟨areaIndex (2,4,8),true,(61747/500000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 88, 108, 21, 115, 20, 17],⟨areaIndex (0,1,8),true,(73821/500000)⟩⟩, .regular ⟨.polynomial 27,[0, 116, 109],⟨areaIndex (0,1,4),true,(166821/500000)⟩⟩,
   .regular ⟨.polynomial 10,[115, 3, 105],⟨areaIndex (1,2,3),true,(156161/500000)⟩⟩, .regular ⟨.polynomial 12,[3, 6, 93],⟨areaIndex (2,4,5),true,(338533/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(156161/500000)⟩⟩, .regular ⟨.polynomial 14,[17],⟨areaIndex (3,4,5),false,(301809/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(301809/1000000)⟩, ⟨areaIndex (1,2,5),true,(156161/500000)⟩, ⟨areaIndex (2,4,5),true,(338533/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(156161/500000)⟩, ⟨areaIndex (0,1,4),true,(166821/500000)⟩, ⟨areaIndex (0,1,8),true,(73821/500000)⟩,
   ⟨areaIndex (2,4,8),true,(61747/500000)⟩, ⟨areaIndex (1,3,7),true,(63161/500000)⟩, ⟨areaIndex (1,3,8),true,(201667/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(122039/1000000)⟩, ⟨areaIndex (0,2,5),true,(152449/1000000)⟩, ⟨areaIndex (3,5,9),true,(110123/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 15,[15],⟨areaIndex (2,4,5),false,(160421/250000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(661467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[92, 106, 114, 121, 119, 17, 102],⟨areaIndex (3,4,7),true,(173843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[93, 107, 115, 122, 11, 35, 32],⟨areaIndex (3,7,8),true,(4081/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[92, 100, 25, 118, 7, 19, 22],⟨areaIndex (2,3,8),true,(368181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[93, 101, 26, 119, 124, 111, 18],⟨areaIndex (2,7,8),true,(99231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[94, 102, 27, 120, 18, 106, 17],⟨areaIndex (3,8,9),true,(96987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 4, 113, 116, 17, 130, 129],⟨areaIndex (0,5,7),true,(5391/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 5, 114, 117, 9, 124, 24],⟨areaIndex (1,5,7),true,(355509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 6, 115, 118, 27, 11],⟨areaIndex (2,5,7),true,(145759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 7, 116, 119, 79, 113],⟨areaIndex (3,5,7),false,(638883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 8, 117, 120, 10, 11],⟨areaIndex (4,5,7),false,(503681/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(503681/1000000)⟩, ⟨areaIndex (3,5,7),false,(638883/1000000)⟩, ⟨areaIndex (2,5,7),true,(145759/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(355509/1000000)⟩, ⟨areaIndex (0,5,7),true,(5391/40000)⟩, ⟨areaIndex (3,8,9),true,(96987/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(99231/1000000)⟩, ⟨areaIndex (2,3,8),true,(368181/1000000)⟩, ⟨areaIndex (3,7,8),true,(4081/25000)⟩,
   ⟨areaIndex (3,4,7),true,(173843/1000000)⟩, ⟨areaIndex (2,3,4),false,(661467/1000000)⟩, ⟨areaIndex (2,4,5),false,(160421/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 106, 8, 111, 15, 13, 131],⟨areaIndex (1,2,8),true,(45241/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 107, 9, 112, 129, 4],⟨areaIndex (1,5,8),true,(2189/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 108, 10, 113, 32, 4],⟨areaIndex (2,5,8),true,(2457/20000)⟩⟩, .regular ⟨.polynomial 16,[9, 109],⟨areaIndex (2,3,5),true,(699081/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[130, 2, 112],⟨areaIndex (1,4,5),true,(20381/62500)⟩⟩, .regular ⟨.polynomial 19,[126, 123, 14],⟨areaIndex (2,3,4),true,(359843/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[24, 3, 114],⟨areaIndex (2,4,5),true,(21209/62500)⟩⟩, .regular ⟨.polynomial 2,[3, 125, 128, 0, 17],⟨areaIndex (2,5,7),true,(145999/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[136, 118, 27, 31, 9],⟨areaIndex (1,3,9),true,(110119/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 121, 129, 124, 19],⟨areaIndex (3,5,9),true,(111363/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[149, 6, 145, 23, 111],⟨areaIndex (0,2,5),true,(153681/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 117, 3, 122, 12],⟨areaIndex (2,5,8),true,(24603/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(24603/200000)⟩, ⟨areaIndex (0,2,5),true,(153681/1000000)⟩, ⟨areaIndex (3,5,9),true,(111363/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(110119/1000000)⟩, ⟨areaIndex (2,5,7),true,(145999/1000000)⟩, ⟨areaIndex (2,4,5),true,(21209/62500)⟩,
   ⟨areaIndex (2,3,4),true,(359843/1000000)⟩, ⟨areaIndex (1,4,5),true,(20381/62500)⟩, ⟨areaIndex (2,3,5),true,(699081/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(2457/20000)⟩, ⟨areaIndex (1,5,8),true,(2189/15625)⟩, ⟨areaIndex (1,2,8),true,(45241/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[6, 10, 127, 11, 8, 138, 23],⟨areaIndex (1,3,8),true,(51527/250000)⟩⟩, .regular ⟨.polynomial 24,[123, 26, 137, 9, 4, 5, 109],⟨areaIndex (1,3,7),true,(127447/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[29, 122, 10, 140, 27, 127, 115],⟨areaIndex (2,4,8),true,(124343/1000000)⟩⟩, .regular ⟨.polynomial 26,[31, 121, 141, 19, 148, 18, 15],⟨areaIndex (0,1,8),true,(15213/100000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 149, 142],⟨areaIndex (0,1,4),true,(33813/100000)⟩⟩, .regular ⟨.polynomial 10,[148, 3, 138],⟨areaIndex (1,2,3),true,(313447/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 6, 126],⟨areaIndex (2,4,5),true,(170179/500000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(313447/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16],⟨areaIndex (3,4,5),false,(300919/1000000)⟩⟩, .regular ⟨.polynomial 15,[15],⟨areaIndex (2,4,5),false,(640157/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(329821/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[125, 139, 147, 154, 152, 17, 135],⟨areaIndex (3,4,7),true,(174119/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(174119/1000000)⟩, ⟨areaIndex (2,3,4),false,(329821/500000)⟩, ⟨areaIndex (2,4,5),false,(640157/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(300919/1000000)⟩, ⟨areaIndex (1,2,5),true,(313447/1000000)⟩, ⟨areaIndex (2,4,5),true,(170179/500000)⟩,
   ⟨areaIndex (1,2,3),true,(313447/1000000)⟩, ⟨areaIndex (0,1,4),true,(33813/100000)⟩, ⟨areaIndex (0,1,8),true,(15213/100000)⟩,
   ⟨areaIndex (2,4,8),true,(124343/1000000)⟩, ⟨areaIndex (1,3,7),true,(127447/1000000)⟩, ⟨areaIndex (1,3,8),true,(51527/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[126, 140, 148, 155, 11, 31, 29],⟨areaIndex (3,7,8),true,(20693/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[125, 133, 23, 151, 7, 19, 21],⟨areaIndex (2,3,8),true,(23089/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[126, 134, 24, 152, 157, 144, 18],⟨areaIndex (2,7,8),true,(12439/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[127, 135, 25, 153, 18, 139, 17],⟨areaIndex (3,8,9),true,(1217/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 4, 146, 149, 17, 163, 162],⟨areaIndex (0,5,7),true,(3381/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 5, 147, 150, 9, 157, 24],⟨areaIndex (1,5,7),true,(89151/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 6, 148, 151, 26, 11],⟨areaIndex (2,5,7),true,(29309/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 7, 149, 152, 112, 146],⟨areaIndex (3,5,7),false,(638141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 8, 150, 153, 10, 11],⟨areaIndex (4,5,7),false,(502077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 139, 8, 144, 15, 13, 164],⟨areaIndex (1,2,8),true,(91157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 140, 9, 145, 162, 4],⟨areaIndex (1,5,8),true,(70209/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 141, 10, 146, 31, 4],⟨areaIndex (2,5,8),true,(123237/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(123237/1000000)⟩, ⟨areaIndex (1,5,8),true,(70209/500000)⟩, ⟨areaIndex (1,2,8),true,(91157/500000)⟩,
   ⟨areaIndex (4,5,7),false,(502077/1000000)⟩, ⟨areaIndex (3,5,7),false,(638141/1000000)⟩, ⟨areaIndex (2,5,7),true,(29309/200000)⟩,
   ⟨areaIndex (1,5,7),true,(89151/250000)⟩, ⟨areaIndex (0,5,7),true,(3381/25000)⟩, ⟨areaIndex (3,8,9),true,(1217/12500)⟩,
   ⟨areaIndex (2,7,8),true,(12439/125000)⟩, ⟨areaIndex (2,3,8),true,(23089/62500)⟩, ⟨areaIndex (3,7,8),true,(20693/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 16,[9, 142],⟨areaIndex (2,3,5),true,(349681/500000)⟩⟩, .regular ⟨.polynomial 18,[163, 2, 145],⟨areaIndex (1,4,5),true,(163209/500000)⟩⟩,
   .regular ⟨.polynomial 19,[159, 156, 14],⟨areaIndex (2,3,4),true,(360119/1000000)⟩⟩, .regular ⟨.polynomial 20,[24, 3, 147],⟨areaIndex (2,4,5),true,(17029/50000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 158, 161, 0, 17],⟨areaIndex (2,5,7),true,(18327/125000)⟩⟩, .regular ⟨.polynomial 22,[169, 151, 27, 31, 9],⟨areaIndex (1,3,9),true,(110689/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 154, 162, 157, 19],⟨areaIndex (3,5,9),true,(111711/1000000)⟩⟩, .regular ⟨.polynomial 23,[182, 6, 178, 23, 144],⟨areaIndex (0,2,5),true,(19253/125000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 150, 3, 155, 12],⟨areaIndex (2,5,8),true,(123289/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 10, 160, 11, 8, 171, 23],⟨areaIndex (1,3,8),true,(103539/500000)⟩⟩,
   .regular ⟨.polynomial 24,[156, 26, 170, 9, 4, 5, 142],⟨areaIndex (1,3,7),true,(127773/1000000)⟩⟩, .regular ⟨.polynomial 9,[29, 155, 10, 173, 27, 160, 148],⟨areaIndex (2,4,8),true,(124581/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(124581/1000000)⟩, ⟨areaIndex (1,3,7),true,(127773/1000000)⟩, ⟨areaIndex (1,3,8),true,(103539/500000)⟩,
   ⟨areaIndex (2,5,8),true,(123289/1000000)⟩, ⟨areaIndex (0,2,5),true,(19253/125000)⟩, ⟨areaIndex (3,5,9),true,(111711/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(110689/1000000)⟩, ⟨areaIndex (2,5,7),true,(18327/125000)⟩, ⟨areaIndex (2,4,5),true,(17029/50000)⟩,
   ⟨areaIndex (2,3,4),true,(360119/1000000)⟩, ⟨areaIndex (1,4,5),true,(163209/500000)⟩, ⟨areaIndex (2,3,5),true,(349681/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[31, 154, 174, 19, 181, 18, 15],⟨areaIndex (0,1,8),true,(19217/125000)⟩⟩, .regular ⟨.polynomial 27,[0, 182, 175],⟨areaIndex (0,1,4),true,(42467/125000)⟩⟩,
   .regular ⟨.polynomial 10,[181, 3, 171],⟨areaIndex (1,2,3),true,(313773/1000000)⟩⟩, .regular ⟨.polynomial 12,[3, 6, 159],⟨areaIndex (2,4,5),true,(34087/100000)⟩⟩,
   .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(313773/1000000)⟩⟩, .regular ⟨.polynomial 14,[16],⟨areaIndex (3,4,5),false,(150319/500000)⟩⟩,
   .regular ⟨.polynomial 15,[15],⟨areaIndex (2,4,5),false,(639881/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(65913/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[158, 172, 180, 187, 185, 17, 168],⟨areaIndex (3,4,7),true,(21771/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[159, 173, 181, 188, 11, 31, 29],⟨areaIndex (3,7,8),true,(83091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[158, 166, 23, 184, 7, 19, 21],⟨areaIndex (2,3,8),true,(73951/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[159, 167, 24, 185, 190, 177, 18],⟨areaIndex (2,7,8),true,(24897/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(24897/250000)⟩, ⟨areaIndex (2,3,8),true,(73951/200000)⟩, ⟨areaIndex (3,7,8),true,(83091/500000)⟩,
   ⟨areaIndex (3,4,7),true,(21771/125000)⟩, ⟨areaIndex (2,3,4),false,(65913/100000)⟩, ⟨areaIndex (2,4,5),false,(639881/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(150319/500000)⟩, ⟨areaIndex (1,2,5),true,(313773/1000000)⟩, ⟨areaIndex (2,4,5),true,(34087/100000)⟩,
   ⟨areaIndex (1,2,3),true,(313773/1000000)⟩, ⟨areaIndex (0,1,4),true,(42467/125000)⟩, ⟨areaIndex (0,1,8),true,(19217/125000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[160, 168, 25, 186, 18, 172, 17],⟨areaIndex (3,8,9),true,(97473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 4, 179, 182, 17, 196, 195],⟨areaIndex (0,5,7),true,(16921/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 5, 180, 183, 9, 190, 24],⟨areaIndex (1,5,7),true,(356917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 6, 181, 184, 26, 11],⟨areaIndex (2,5,7),true,(146771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 7, 182, 185, 145, 179],⟨areaIndex (3,5,7),false,(159483/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 8, 183, 186, 10, 11],⟨areaIndex (4,5,7),false,(125433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 172, 8, 177, 15, 13, 197],⟨areaIndex (1,2,8),true,(22837/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 173, 9, 178, 195, 4],⟨areaIndex (1,5,8),true,(14051/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 174, 10, 179, 31, 4],⟨areaIndex (2,5,8),true,(15419/125000)⟩⟩, .regular ⟨.polynomial 16,[9, 175],⟨areaIndex (2,3,5),true,(349719/500000)⟩⟩,
   .regular ⟨.polynomial 18,[196, 2, 178],⟨areaIndex (1,4,5),true,(32651/100000)⟩⟩, .regular ⟨.polynomial 19,[192, 189, 14],⟨areaIndex (2,3,4),true,(45021/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(45021/125000)⟩, ⟨areaIndex (1,4,5),true,(32651/100000)⟩, ⟨areaIndex (2,3,5),true,(349719/500000)⟩,
   ⟨areaIndex (2,5,8),true,(15419/125000)⟩, ⟨areaIndex (1,5,8),true,(14051/100000)⟩, ⟨areaIndex (1,2,8),true,(22837/125000)⟩,
   ⟨areaIndex (4,5,7),false,(125433/250000)⟩, ⟨areaIndex (3,5,7),false,(159483/250000)⟩, ⟨areaIndex (2,5,7),true,(146771/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(356917/1000000)⟩, ⟨areaIndex (0,5,7),true,(16921/125000)⟩, ⟨areaIndex (3,8,9),true,(97473/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[24, 3, 180],⟨areaIndex (2,4,5),true,(340933/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 191, 194, 0, 17],⟨areaIndex (2,5,7),true,(146791/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[202, 184, 27, 31, 9],⟨areaIndex (1,3,9),true,(27713/250000)⟩⟩, .regular ⟨.polynomial 3,[5, 187, 195, 190, 19],⟨areaIndex (3,5,9),true,(111809/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[215, 6, 211, 23, 177],⟨areaIndex (0,2,5),true,(154123/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 183, 3, 188, 12],⟨areaIndex (2,5,8),true,(61683/500000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 10, 193, 11, 8, 204, 23],⟨areaIndex (1,3,8),true,(207297/1000000)⟩⟩, .regular ⟨.polynomial 24,[189, 26, 203, 9, 4, 5, 175],⟨areaIndex (1,3,7),true,(127867/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[29, 188, 10, 206, 27, 193, 181],⟨areaIndex (2,4,8),true,(124649/1000000)⟩⟩, .regular ⟨.polynomial 26,[31, 187, 207, 19, 214, 18, 15],⟨areaIndex (0,1,8),true,(154221/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 215, 208],⟨areaIndex (0,1,4),true,(340221/1000000)⟩⟩, .regular ⟨.polynomial 10,[214, 3, 204],⟨areaIndex (1,2,3),true,(313867/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(313867/1000000)⟩, ⟨areaIndex (0,1,4),true,(340221/1000000)⟩, ⟨areaIndex (0,1,8),true,(154221/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(124649/1000000)⟩, ⟨areaIndex (1,3,7),true,(127867/1000000)⟩, ⟨areaIndex (1,3,8),true,(207297/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(61683/500000)⟩, ⟨areaIndex (0,2,5),true,(154123/1000000)⟩, ⟨areaIndex (3,5,9),true,(111809/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(27713/250000)⟩, ⟨areaIndex (2,5,7),true,(146791/1000000)⟩, ⟨areaIndex (2,4,5),true,(340933/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 12,[3, 6, 192],⟨areaIndex (2,4,5),true,(68203/200000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(313867/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16],⟨areaIndex (3,4,5),false,(150281/500000)⟩⟩, .regular ⟨.polynomial 15,[15],⟨areaIndex (2,4,5),false,(79979/125000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(131797/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[191, 205, 213, 220, 218, 17, 201],⟨areaIndex (3,4,7),true,(174177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[192, 206, 214, 221, 11, 31, 29],⟨areaIndex (3,7,8),true,(166353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[191, 199, 23, 217, 7, 19, 21],⟨areaIndex (2,3,8),true,(92461/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[192, 200, 24, 218, 223, 210, 18],⟨areaIndex (2,7,8),true,(9961/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[193, 201, 25, 219, 18, 205, 17],⟨areaIndex (3,8,9),true,(19501/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 4, 212, 215, 17, 229, 228],⟨areaIndex (0,5,7),true,(33851/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 5, 213, 216, 9, 223, 24],⟨areaIndex (1,5,7),true,(357007/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(357007/1000000)⟩, ⟨areaIndex (0,5,7),true,(33851/250000)⟩, ⟨areaIndex (3,8,9),true,(19501/200000)⟩,
   ⟨areaIndex (2,7,8),true,(9961/100000)⟩, ⟨areaIndex (2,3,8),true,(92461/250000)⟩, ⟨areaIndex (3,7,8),true,(166353/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(174177/1000000)⟩, ⟨areaIndex (2,3,4),false,(131797/200000)⟩, ⟨areaIndex (2,4,5),false,(79979/125000)⟩,
   ⟨areaIndex (3,4,5),false,(150281/500000)⟩, ⟨areaIndex (1,2,5),true,(313867/1000000)⟩, ⟨areaIndex (2,4,5),true,(68203/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 6, 214, 217, 26, 11],⟨areaIndex (2,5,7),true,(29367/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 7, 215, 218, 178, 212],⟨areaIndex (3,5,7),false,(637873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 8, 216, 219, 10, 11],⟨areaIndex (4,5,7),false,(62707/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 205, 8, 210, 15, 13, 230],⟨areaIndex (1,2,8),true,(91401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 206, 9, 211, 228, 4],⟨areaIndex (1,5,8),true,(17567/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 207, 10, 212, 31, 4],⟨areaIndex (2,5,8),true,(15423/125000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 208],⟨areaIndex (2,3,5),true,(34973/50000)⟩⟩, .regular ⟨.polynomial 18,[229, 2, 211],⟨areaIndex (1,4,5),true,(40817/125000)⟩⟩,
   .regular ⟨.polynomial 19,[225, 222, 14],⟨areaIndex (2,3,4),true,(360177/1000000)⟩⟩, .regular ⟨.polynomial 20,[24, 3, 213],⟨areaIndex (2,4,5),true,(341033/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 224, 227, 0, 17],⟨areaIndex (2,5,7),true,(3671/25000)⟩⟩, .regular ⟨.polynomial 22,[235, 217, 27, 31, 9],⟨areaIndex (1,3,9),true,(55449/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(55449/500000)⟩, ⟨areaIndex (2,5,7),true,(3671/25000)⟩, ⟨areaIndex (2,4,5),true,(341033/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(360177/1000000)⟩, ⟨areaIndex (1,4,5),true,(40817/125000)⟩, ⟨areaIndex (2,3,5),true,(34973/50000)⟩,
   ⟨areaIndex (2,5,8),true,(15423/125000)⟩, ⟨areaIndex (1,5,8),true,(17567/125000)⟩, ⟨areaIndex (1,2,8),true,(91401/500000)⟩,
   ⟨areaIndex (4,5,7),false,(62707/125000)⟩, ⟨areaIndex (3,5,7),false,(637873/1000000)⟩, ⟨areaIndex (2,5,7),true,(29367/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 3,[5, 220, 228, 223, 19],⟨areaIndex (3,5,9),true,(27959/250000)⟩⟩, .regular ⟨.polynomial 23,[248, 6, 244, 23, 210],⟨areaIndex (0,2,5),true,(19269/125000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 216, 3, 221, 12],⟨areaIndex (2,5,8),true,(30847/250000)⟩⟩, .regular ⟨.polynomial 25,[6, 10, 226, 11, 8, 237, 23],⟨areaIndex (1,3,8),true,(51837/250000)⟩⟩,
   .regular ⟨.polynomial 24,[222, 26, 236, 9, 4, 5, 208],⟨areaIndex (1,3,7),true,(127893/1000000)⟩⟩, .regular ⟨.polynomial 9,[29, 221, 10, 239, 27, 226, 214],⟨areaIndex (2,4,8),true,(124669/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[31, 220, 240, 19, 247, 18, 15],⟨areaIndex (0,1,8),true,(77179/500000)⟩⟩, .regular ⟨.polynomial 27,[0, 248, 241],⟨areaIndex (0,1,4),true,(170179/500000)⟩⟩,
   .regular ⟨.polynomial 10,[247, 3, 237],⟨areaIndex (1,2,3),true,(313893/1000000)⟩⟩, .regular ⟨.polynomial 12,[3, 6, 225],⟨areaIndex (2,4,5),true,(341057/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(313893/1000000)⟩⟩, .regular ⟨.polynomial 14,[16],⟨areaIndex (3,4,5),false,(15027/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(15027/50000)⟩, ⟨areaIndex (1,2,5),true,(313893/1000000)⟩, ⟨areaIndex (2,4,5),true,(341057/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(313893/1000000)⟩, ⟨areaIndex (0,1,4),true,(170179/500000)⟩, ⟨areaIndex (0,1,8),true,(77179/500000)⟩,
   ⟨areaIndex (2,4,8),true,(124669/1000000)⟩, ⟨areaIndex (1,3,7),true,(127893/1000000)⟩, ⟨areaIndex (1,3,8),true,(51837/250000)⟩,
   ⟨areaIndex (2,5,8),true,(30847/250000)⟩, ⟨areaIndex (0,2,5),true,(19269/125000)⟩, ⟨areaIndex (3,5,9),true,(27959/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[15],⟨areaIndex (2,4,5),false,(639823/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(658943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[224, 238, 246, 253, 251, 17, 234],⟨areaIndex (3,4,7),true,(174179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[225, 239, 247, 254, 11, 31, 29],⟨areaIndex (3,7,8),true,(166399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[224, 232, 23, 250, 7, 19, 21],⟨areaIndex (2,3,8),true,(92467/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[225, 233, 24, 251, 256, 243, 18],⟨areaIndex (2,7,8),true,(3113/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[226, 234, 25, 252, 18, 238, 17],⟨areaIndex (3,8,9),true,(48757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 4, 245, 248, 17, 262, 261],⟨areaIndex (0,5,7),true,(27083/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 5, 246, 249, 9, 256, 24],⟨areaIndex (1,5,7),true,(44629/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 6, 247, 250, 26, 11],⟨areaIndex (2,5,7),true,(146853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 7, 248, 251, 211, 245],⟨areaIndex (3,5,7),false,(19933/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 8, 249, 252, 10, 11],⟨areaIndex (4,5,7),false,(501637/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(501637/1000000)⟩, ⟨areaIndex (3,5,7),false,(19933/31250)⟩, ⟨areaIndex (2,5,7),true,(146853/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(44629/125000)⟩, ⟨areaIndex (0,5,7),true,(27083/200000)⟩, ⟨areaIndex (3,8,9),true,(48757/500000)⟩,
   ⟨areaIndex (2,7,8),true,(3113/31250)⟩, ⟨areaIndex (2,3,8),true,(92467/250000)⟩, ⟨areaIndex (3,7,8),true,(166399/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(174179/1000000)⟩, ⟨areaIndex (2,3,4),false,(658943/1000000)⟩, ⟨areaIndex (2,4,5),false,(639823/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 238, 8, 243, 15, 13, 263],⟨areaIndex (1,2,8),true,(182831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 239, 9, 244, 261, 4],⟨areaIndex (1,5,8),true,(140543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 240, 10, 245, 31, 4],⟨areaIndex (2,5,8),true,(123393/1000000)⟩⟩, .regular ⟨.polynomial 16,[9, 241],⟨areaIndex (2,3,5),true,(349733/500000)⟩⟩,
   .regular ⟨.polynomial 18,[262, 2, 244],⟨areaIndex (1,4,5),true,(326543/1000000)⟩⟩, .regular ⟨.polynomial 19,[258, 255, 14],⟨areaIndex (2,3,4),true,(360179/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[24, 3, 246],⟨areaIndex (2,4,5),true,(170531/500000)⟩⟩, .regular ⟨.polynomial 2,[3, 257, 260, 0, 17],⟨areaIndex (2,5,7),true,(29371/200000)⟩⟩,
   .regular ⟨.polynomial 22,[268, 250, 27, 31, 9],⟨areaIndex (1,3,9),true,(110911/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 253, 261, 256, 19],⟨areaIndex (3,5,9),true,(27961/250000)⟩⟩,
   .regular ⟨.polynomial 23,[281, 6, 277, 23, 243],⟨areaIndex (0,2,5),true,(154159/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 249, 3, 254, 12],⟨areaIndex (2,5,8),true,(61697/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(61697/500000)⟩, ⟨areaIndex (0,2,5),true,(154159/1000000)⟩, ⟨areaIndex (3,5,9),true,(27961/250000)⟩,
   ⟨areaIndex (1,3,9),true,(110911/1000000)⟩, ⟨areaIndex (2,5,7),true,(29371/200000)⟩, ⟨areaIndex (2,4,5),true,(170531/500000)⟩,
   ⟨areaIndex (2,3,4),true,(360179/1000000)⟩, ⟨areaIndex (1,4,5),true,(326543/1000000)⟩, ⟨areaIndex (2,3,5),true,(349733/500000)⟩,
   ⟨areaIndex (2,5,8),true,(123393/1000000)⟩, ⟨areaIndex (1,5,8),true,(140543/1000000)⟩, ⟨areaIndex (1,2,8),true,(182831/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 25,[6, 10, 259, 11, 8, 270, 23],⟨areaIndex (1,3,8),true,(648/3125)⟩⟩, .regular ⟨.polynomial 24,[255, 26, 269, 9, 4, 5, 241],⟨areaIndex (1,3,7),true,(127901/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[29, 254, 10, 272, 27, 259, 247],⟨areaIndex (2,4,8),true,(62337/500000)⟩⟩, .regular ⟨.polynomial 26,[31, 253, 273, 19, 280, 18, 15],⟨areaIndex (0,1,8),true,(38599/250000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 281, 274],⟨areaIndex (0,1,4),true,(85099/250000)⟩⟩, .regular ⟨.polynomial 10,[280, 3, 270],⟨areaIndex (1,2,3),true,(313901/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 6, 258],⟨areaIndex (2,4,5),true,(85267/250000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(313901/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16],⟨areaIndex (3,4,5),false,(150267/500000)⟩⟩, .regular ⟨.polynomial 15,[15],⟨areaIndex (2,4,5),false,(639821/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(164733/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[257, 271, 279, 286, 10, 30, 28],⟨areaIndex (3,7,8),true,(166411/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(166411/1000000)⟩, ⟨areaIndex (2,3,4),false,(164733/250000)⟩, ⟨areaIndex (2,4,5),false,(639821/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(150267/500000)⟩, ⟨areaIndex (1,2,5),true,(313901/1000000)⟩, ⟨areaIndex (2,4,5),true,(85267/250000)⟩,
   ⟨areaIndex (1,2,3),true,(313901/1000000)⟩, ⟨areaIndex (0,1,4),true,(85099/250000)⟩, ⟨areaIndex (0,1,8),true,(38599/250000)⟩,
   ⟨areaIndex (2,4,8),true,(62337/500000)⟩, ⟨areaIndex (1,3,7),true,(127901/1000000)⟩, ⟨areaIndex (1,3,8),true,(648/3125)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[256, 264, 22, 282, 287, 274, 16],⟨areaIndex (2,7,8),true,(49809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 34, 275, 278, 14, 292, 291],⟨areaIndex (0,5,7),true,(67709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 35, 276, 279, 6, 286, 21],⟨areaIndex (1,5,7),true,(357039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 36, 277, 280, 23, 8],⟨areaIndex (2,5,7),true,(73429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 37, 278, 281, 241, 275],⟨areaIndex (3,5,7),false,(637851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 38, 279, 282, 7, 8],⟨areaIndex (4,5,7),false,(501633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 268, 6, 273, 290, 3],⟨areaIndex (1,5,8),true,(28109/200000)⟩⟩, .regular ⟨.polynomial 16,[6, 269],⟨areaIndex (2,3,5),true,(174867/250000)⟩⟩,
   .regular ⟨.polynomial 18,[290, 1, 272],⟨areaIndex (1,4,5),true,(65309/200000)⟩⟩, .regular ⟨.polynomial 22,[293, 275, 19, 23, 4],⟨areaIndex (1,3,9),true,(22183/200000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 278, 286, 281, 11],⟨areaIndex (3,5,9),true,(55923/500000)⟩⟩, .regular ⟨.polynomial 23,[306, 3, 302, 15, 268],⟨areaIndex (0,2,5),true,(77081/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(77081/500000)⟩, ⟨areaIndex (3,5,9),true,(55923/500000)⟩, ⟨areaIndex (1,3,9),true,(22183/200000)⟩,
   ⟨areaIndex (1,4,5),true,(65309/200000)⟩, ⟨areaIndex (2,3,5),true,(174867/250000)⟩, ⟨areaIndex (1,5,8),true,(28109/200000)⟩,
   ⟨areaIndex (4,5,7),false,(501633/1000000)⟩, ⟨areaIndex (3,5,7),false,(637851/1000000)⟩, ⟨areaIndex (2,5,7),true,(73429/500000)⟩,
   ⟨areaIndex (1,5,7),true,(357039/1000000)⟩, ⟨areaIndex (0,5,7),true,(67709/500000)⟩, ⟨areaIndex (2,7,8),true,(49809/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 4,[4, 274, 8, 279, 7],⟨areaIndex (2,5,8),true,(30849/250000)⟩⟩, .regular ⟨.polynomial 24,[279, 17, 293, 5, 3, 9, 265],⟨areaIndex (1,3,7),true,(127903/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 278, 6, 296, 18, 283, 271],⟨areaIndex (2,4,8),true,(31169/250000)⟩⟩, .regular ⟨.polynomial 26,[22, 277, 297, 13, 304, 12, 9],⟨areaIndex (0,1,8),true,(77203/500000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 305, 298],⟨areaIndex (0,1,4),true,(170203/500000)⟩⟩, .regular ⟨.polynomial 10,[304, 3, 294],⟨areaIndex (1,2,3),true,(313903/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 5, 282],⟨areaIndex (2,4,5),true,(21317/62500)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(313903/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12],⟨areaIndex (3,4,5),false,(75133/250000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,4),false,(41183/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 55, 296, 299, 10, 313, 312],⟨areaIndex (0,5,7),true,(135419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[1, 56, 297, 300, 3, 307, 14],⟨areaIndex (1,5,7),true,(357041/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(357041/1000000)⟩, ⟨areaIndex (0,5,7),true,(135419/1000000)⟩, ⟨areaIndex (2,3,4),false,(41183/62500)⟩,
   ⟨areaIndex (3,4,5),false,(75133/250000)⟩, ⟨areaIndex (1,2,5),true,(313903/1000000)⟩, ⟨areaIndex (2,4,5),true,(21317/62500)⟩,
   ⟨areaIndex (1,2,3),true,(313903/1000000)⟩, ⟨areaIndex (0,1,4),true,(170203/500000)⟩, ⟨areaIndex (0,1,8),true,(77203/500000)⟩,
   ⟨areaIndex (2,4,8),true,(31169/250000)⟩, ⟨areaIndex (1,3,7),true,(127903/1000000)⟩, ⟨areaIndex (2,5,8),true,(30849/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 57, 298, 301, 16, 5],⟨areaIndex (2,5,7),true,(7343/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 58, 299, 302, 262, 296],⟨areaIndex (3,5,7),false,(12757/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 59, 300, 303, 28, 5],⟨areaIndex (4,5,7),false,(7838/15625)⟩⟩, .regular ⟨.polynomial 22,[311, 293, 13, 16, 1],⟨areaIndex (1,3,9),true,(27729/250000)⟩⟩,
   .regular ⟨.polynomial 24,[294, 8, 308, 20, 0, 3, 280],⟨areaIndex (1,3,7),true,(3997/31250)⟩⟩, .regular ⟨.polynomial 26,[12, 291, 311, 6, 318, 5, 2],⟨areaIndex (0,1,8),true,(154409/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 319, 312],⟨areaIndex (0,1,4),true,(340409/1000000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (1,3,4),false,(659591/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(659591/1000000)⟩, ⟨areaIndex (0,1,4),true,(340409/1000000)⟩, ⟨areaIndex (0,1,8),true,(154409/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(3997/31250)⟩, ⟨areaIndex (1,3,9),true,(27729/250000)⟩, ⟨areaIndex (4,5,7),false,(7838/15625)⟩,
   ⟨areaIndex (3,5,7),false,(12757/20000)⟩, ⟨areaIndex (2,5,7),true,(7343/50000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,4),false,(659591/1000000)⟩, ⟨areaIndex (1,3,7),true,(3997/31250)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(360179/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppppStage1
