module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15239/125000),(115457/250000)), ((105911/1000000),(109691/200000)), ((93/250),(868151/1000000)), ((83213/200000),(823837/1000000)), ((18401/50000),(833213/1000000)), ((165021/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((92411/200000),(907/1000)), ((350589/1000000),(73971/100000)), ((39049/250000),(319527/500000)), ((298539/500000),(907/1000)), ((71/100),(1)), ((60973/500000),(325583/500000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(543235803047/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(15764791017/25000000000)⟩, ⟨areaIndex (2,4,5),false,(105636123151/125000000000)⟩,
   ⟨areaIndex (2,3,4),false,(31563943563/50000000000)⟩, ⟨areaIndex (0,5,9),false,(109761/125000)⟩, ⟨areaIndex (0,4,9),false,(21951887183/25000000000)⟩,
   ⟨areaIndex (0,4,5),false,(91454292093/125000000000)⟩, ⟨areaIndex (0,3,8),false,(184785619503/250000000000)⟩, ⟨areaIndex (0,3,5),false,(109761/125000)⟩,
   ⟨areaIndex (0,3,4),false,(38491690647/50000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(18401/50000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(448238661131/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(116817687451/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(4627024057/12500000000)⟩, ⟨areaIndex (0,2,3),true,(57834229/250000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (543235803047/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (15764791017/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (105636123151/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (31563943563/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (109761/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (21951887183/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (91454292093/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (184785619503/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (109761/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (38491690647/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (18401/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (448238661131/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (116817687451/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (4627024057/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (57834229/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 3 2 4 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 0 3 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 3 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 7 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,3,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def relation16 : Relation := .fan (0,3,5) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,4,5) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,3,4) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,4,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (2,8,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 8 2 4 5 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 7 0 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 0 2 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (0,3,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 8 0 3 7 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 16, 12],⟨areaIndex (3,4,8),false,(89309/250000)⟩⟩, .regular ⟨.polynomial 1,[29, 19, 27, 22, 4],⟨areaIndex (3,5,9),true,(1674/15625)⟩⟩,
   .regular ⟨.polynomial 2,[42, 15, 35, 26, 4],⟨areaIndex (0,4,7),true,(152909/1000000)⟩⟩, .regular ⟨.polynomial 3,[43, 15, 35, 28, 9],⟨areaIndex (2,4,8),true,(11729/125000)⟩⟩,
   .regular ⟨.polynomial 4,[32, 16, 29, 20, 4],⟨areaIndex (2,5,8),true,(6987/50000)⟩⟩, .regular ⟨.polynomial 5,[40, 17, 37, 21, 4],⟨areaIndex (0,5,8),true,(96843/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 42, 19, 47, 30, 43, 15],⟨areaIndex (2,5,7),true,(162003/1000000)⟩⟩, .regular ⟨.polynomial 7,[44, 31, 24, 47, 43, 32, 10],⟨areaIndex (0,5,7),true,(149851/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 31, 22, 48, 42, 32, 11],⟨areaIndex (0,7,9),true,(21867/200000)⟩⟩, .regular ⟨.polynomial 9,[19, 49, 40, 33, 0, 5, 10],⟨areaIndex (0,7,8),true,(112007/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 7, 30],⟨areaIndex (0,3,4),true,(338909/1000000)⟩⟩, .regular ⟨.polynomial 11,[47, 3, 28],⟨areaIndex (0,3,5),true,(335851/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(335851/1000000)⟩, ⟨areaIndex (0,3,4),true,(338909/1000000)⟩, ⟨areaIndex (0,7,8),true,(112007/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(21867/200000)⟩, ⟨areaIndex (0,5,7),true,(149851/1000000)⟩, ⟨areaIndex (2,5,7),true,(162003/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(96843/1000000)⟩, ⟨areaIndex (2,5,8),true,(6987/50000)⟩, ⟨areaIndex (2,4,8),true,(11729/125000)⟩,
   ⟨areaIndex (0,4,7),true,(152909/1000000)⟩, ⟨areaIndex (3,5,9),true,(1674/15625)⟩, ⟨areaIndex (3,4,8),false,(89309/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 6, 24],⟨areaIndex (0,4,5),true,(282843/1000000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(282843/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[35],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 15,[44],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[23, 31, 6, 52, 54, 42, 38],⟨areaIndex (2,7,9),true,(58201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[23, 29, 11, 49, 22, 21],⟨areaIndex (0,8,9),false,(766471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[24, 30, 12, 50, 57, 42, 11],⟨areaIndex (2,7,8),true,(52399/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 29, 10, 9, 8, 38, 37],⟨areaIndex (3,4,7),true,(122837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[23, 0, 44, 47, 6, 8, 7],⟨areaIndex (0,5,7),true,(72663/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[5, 33, 16, 17, 59, 26, 25],⟨areaIndex (0,8,9),false,(188207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[22, 34, 38, 41, 63, 62, 8],⟨areaIndex (0,2,8),true,(3299/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,3, true⟩,[23, 35, 39, 42, 32, 31],⟨areaIndex (0,3,8),false,(70923/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(70923/100000)⟩, ⟨areaIndex (0,2,8),true,(3299/12500)⟩, ⟨areaIndex (0,8,9),false,(188207/250000)⟩,
   ⟨areaIndex (0,5,7),true,(72663/250000)⟩, ⟨areaIndex (3,4,7),true,(122837/1000000)⟩, ⟨areaIndex (2,7,8),true,(52399/500000)⟩,
   ⟨areaIndex (0,8,9),false,(766471/1000000)⟩, ⟨areaIndex (2,7,9),true,(58201/500000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(282843/1000000)⟩, ⟨areaIndex (0,4,5),true,(282843/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[24, 36, 40, 43, 12, 11],⟨areaIndex (0,5,8),true,(52959/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[25, 37, 41, 44, 28, 10],⟨areaIndex (2,3,8),false,(9097/15625)⟩⟩,
   .regular ⟨.polynomial 16,[62, 5, 43],⟨areaIndex (0,3,5),true,(119163/250000)⟩⟩, .regular ⟨.polynomial 17,[59, 2, 39],⟨areaIndex (0,4,5),true,(145959/500000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 52, 8],⟨areaIndex (2,3,4),true,(308837/1000000)⟩⟩, .regular ⟨.polynomial 19,[53, 12, 40],⟨areaIndex (2,4,9),true,(151201/500000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 13, 40],⟨areaIndex (2,8,9),true,(1571/5000)⟩⟩, .regular ⟨.polynomial 21,[72, 29, 4, 57, 16],⟨areaIndex (0,3,9),true,(95857/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 44, 4, 48, 32],⟨areaIndex (0,5,8),true,(16447/125000)⟩⟩, .regular ⟨.polynomial 6,[58, 69, 46, 74, 57, 6, 42],⟨areaIndex (2,5,7),true,(185881/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[47, 11, 0, 66, 58, 1, 18],⟨areaIndex (0,7,8),true,(5723/40000)⟩⟩, .regular ⟨.polynomial 8,[71, 5, 49, 75, 3, 59, 38],⟨areaIndex (0,7,9),true,(113203/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(113203/1000000)⟩, ⟨areaIndex (0,7,8),true,(5723/40000)⟩, ⟨areaIndex (2,5,7),true,(185881/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(16447/125000)⟩, ⟨areaIndex (0,3,9),true,(95857/1000000)⟩, ⟨areaIndex (2,8,9),true,(1571/5000)⟩,
   ⟨areaIndex (2,4,9),true,(151201/500000)⟩, ⟨areaIndex (2,3,4),true,(308837/1000000)⟩, ⟨areaIndex (0,4,5),true,(145959/500000)⟩,
   ⟨areaIndex (0,3,5),true,(119163/250000)⟩, ⟨areaIndex (2,3,8),false,(9097/15625)⟩, ⟨areaIndex (0,5,8),true,(52959/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[77, 49, 9, 60, 22, 16, 21],⟨areaIndex (0,4,7),true,(49797/250000)⟩⟩, .regular ⟨.polynomial 25,[78, 49, 65, 69, 23, 56, 45],⟨areaIndex (2,4,8),true,(101931/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[74, 1, 18],⟨areaIndex (0,3,4),true,(16601/40000)⟩⟩, .regular ⟨.polynomial 26,[75, 4, 54],⟨areaIndex (0,3,8),true,(13163/40000)⟩⟩,
   .regular ⟨.polynomial 12,[72, 7, 52],⟨areaIndex (0,4,5),true,(39697/125000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(39697/125000)⟩⟩,
   .regular ⟨.polynomial 15,[13],⟨areaIndex (2,4,5),false,(691163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[19, 58, 8, 79, 81, 69, 12],⟨areaIndex (2,7,9),true,(24401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[50, 56, 11, 76, 83, 68, 10],⟨areaIndex (2,7,8),true,(107833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[23, 55, 9, 10, 6, 64, 63],⟨areaIndex (3,4,7),true,(132781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[49, 0, 70, 73, 4, 19, 5],⟨areaIndex (0,5,7),true,(341011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[50, 1, 71, 74, 24, 7, 79],⟨areaIndex (0,7,8),true,(163729/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(163729/1000000)⟩, ⟨areaIndex (0,5,7),true,(341011/1000000)⟩, ⟨areaIndex (3,4,7),true,(132781/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(107833/1000000)⟩, ⟨areaIndex (2,7,9),true,(24401/200000)⟩, ⟨areaIndex (2,4,5),false,(691163/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(39697/125000)⟩, ⟨areaIndex (0,4,5),true,(39697/125000)⟩, ⟨areaIndex (0,3,8),true,(13163/40000)⟩,
   ⟨areaIndex (0,3,4),true,(16601/40000)⟩, ⟨areaIndex (2,4,8),true,(101931/1000000)⟩, ⟨areaIndex (0,4,7),true,(49797/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[5, 60, 43, 10, 89, 57, 56],⟨areaIndex (0,3,8),false,(353461/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[6, 61, 44, 11, 87, 54, 53],⟨areaIndex (0,8,9),false,(37371/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[50, 62, 66, 69, 91, 90, 8],⟨areaIndex (0,2,8),true,(269867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[51, 63, 67, 70, 24, 10],⟨areaIndex (0,5,8),true,(4249/31250)⟩⟩,
   .regular ⟨.polynomial 16,[88, 5, 69],⟨areaIndex (0,3,5),true,(527011/1000000)⟩⟩, .regular ⟨.polynomial 27,[89, 5, 68],⟨areaIndex (0,3,8),true,(349729/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[86, 2, 66],⟨areaIndex (0,4,5),true,(20123/62500)⟩⟩, .regular ⟨.polynomial 18,[82, 79, 9],⟨areaIndex (2,3,4),true,(318781/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[80, 12, 67],⟨areaIndex (2,4,9),true,(61601/200000)⟩⟩, .regular ⟨.polynomial 20,[12, 13, 67],⟨areaIndex (2,8,9),true,(161419/500000)⟩⟩,
   .regular ⟨.polynomial 21,[99, 56, 5, 84, 43],⟨areaIndex (0,3,9),true,(102353/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 71, 4, 75, 59],⟨areaIndex (0,5,8),true,(72671/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(72671/500000)⟩, ⟨areaIndex (0,3,9),true,(102353/1000000)⟩, ⟨areaIndex (2,8,9),true,(161419/500000)⟩,
   ⟨areaIndex (2,4,9),true,(61601/200000)⟩, ⟨areaIndex (2,3,4),true,(318781/1000000)⟩, ⟨areaIndex (0,4,5),true,(20123/62500)⟩,
   ⟨areaIndex (0,3,8),true,(349729/1000000)⟩, ⟨areaIndex (0,3,5),true,(527011/1000000)⟩, ⟨areaIndex (0,5,8),true,(4249/31250)⟩,
   ⟨areaIndex (0,2,8),true,(269867/1000000)⟩, ⟨areaIndex (0,8,9),false,(37371/50000)⟩, ⟨areaIndex (0,3,8),false,(353461/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[85, 96, 73, 101, 84, 7, 69],⟨areaIndex (2,5,7),true,(47991/250000)⟩⟩, .regular ⟨.polynomial 8,[97, 4, 75, 101, 2, 85, 64],⟨areaIndex (0,7,9),true,(57493/500000)⟩⟩,
   .regular ⟨.polynomial 24,[103, 75, 9, 86, 20, 16, 47],⟨areaIndex (0,4,7),true,(107991/500000)⟩⟩, .regular ⟨.polynomial 25,[104, 75, 91, 95, 21, 82, 71],⟨areaIndex (2,4,8),true,(10561/100000)⟩⟩,
   .regular ⟨.polynomial 10,[100, 1, 18],⟨areaIndex (0,3,4),true,(441763/1000000)⟩⟩, .regular ⟨.polynomial 12,[97, 5, 77],⟨areaIndex (0,4,5),true,(165671/500000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(165671/500000)⟩⟩, .regular ⟨.polynomial 15,[11],⟨areaIndex (2,4,5),false,(681219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[76, 85, 21, 104, 109, 1],⟨areaIndex (0,2,7),true,(62467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[20, 84, 21, 105, 107, 95, 11],⟨areaIndex (2,7,9),true,(30809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[76, 82, 10, 102, 1, 94, 9],⟨areaIndex (2,7,8),true,(54819/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[21, 81, 9, 23, 6, 90, 89],⟨areaIndex (3,4,7),true,(27279/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(27279/200000)⟩, ⟨areaIndex (2,7,8),true,(54819/500000)⟩, ⟨areaIndex (2,7,9),true,(30809/250000)⟩,
   ⟨areaIndex (0,2,7),true,(62467/500000)⟩, ⟨areaIndex (2,4,5),false,(681219/1000000)⟩, ⟨areaIndex (0,2,5),true,(165671/500000)⟩,
   ⟨areaIndex (0,4,5),true,(165671/500000)⟩, ⟨areaIndex (0,3,4),true,(441763/1000000)⟩, ⟨areaIndex (2,4,8),true,(10561/100000)⟩,
   ⟨areaIndex (0,4,7),true,(107991/500000)⟩, ⟨areaIndex (0,7,9),true,(57493/500000)⟩, ⟨areaIndex (2,5,7),true,(47991/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[75, 0, 96, 99, 5, 19, 6],⟨areaIndex (0,5,7),true,(360167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[76, 1, 97, 100, 22, 19, 105],⟨areaIndex (0,7,8),true,(33807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[6, 86, 69, 10, 115, 83, 82],⟨areaIndex (0,3,8),false,(704423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[7, 87, 70, 11, 113, 80, 79],⟨areaIndex (0,8,9),false,(745513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[76, 88, 92, 95, 117, 116, 9],⟨areaIndex (0,2,8),true,(272223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[77, 89, 93, 96, 24, 11],⟨areaIndex (0,5,8),true,(73473/500000)⟩⟩,
   .regular ⟨.polynomial 16,[114, 5, 95],⟨areaIndex (0,3,5),true,(546167/1000000)⟩⟩, .regular ⟨.polynomial 27,[115, 5, 94],⟨areaIndex (0,3,8),true,(71007/200000)⟩⟩,
   .regular ⟨.polynomial 17,[112, 2, 92],⟨areaIndex (0,4,5),true,(166473/500000)⟩⟩, .regular ⟨.polynomial 18,[108, 105, 9],⟨areaIndex (2,3,4),true,(64479/200000)⟩⟩,
   .regular ⟨.polynomial 19,[106, 12, 93],⟨areaIndex (2,4,9),true,(77309/250000)⟩⟩, .regular ⟨.polynomial 20,[12, 13, 93],⟨areaIndex (2,8,9),true,(162937/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(162937/500000)⟩, ⟨areaIndex (2,4,9),true,(77309/250000)⟩, ⟨areaIndex (2,3,4),true,(64479/200000)⟩,
   ⟨areaIndex (0,4,5),true,(166473/500000)⟩, ⟨areaIndex (0,3,8),true,(71007/200000)⟩, ⟨areaIndex (0,3,5),true,(546167/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(73473/500000)⟩, ⟨areaIndex (0,2,8),true,(272223/1000000)⟩, ⟨areaIndex (0,8,9),false,(745513/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(704423/1000000)⟩, ⟨areaIndex (0,7,8),true,(33807/200000)⟩, ⟨areaIndex (0,5,7),true,(360167/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[125, 82, 5, 110, 69],⟨areaIndex (0,3,9),true,(104823/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 97, 4, 101, 85],⟨areaIndex (0,5,8),true,(301/2000)⟩⟩,
   .regular ⟨.polynomial 6,[111, 122, 99, 127, 110, 7, 95],⟨areaIndex (2,5,7),true,(97139/500000)⟩⟩, .regular ⟨.polynomial 8,[123, 4, 101, 127, 2, 111, 90],⟨areaIndex (0,7,9),true,(115531/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[129, 101, 9, 112, 21, 16, 73],⟨areaIndex (0,4,7),true,(27831/125000)⟩⟩, .regular ⟨.polynomial 25,[130, 101, 117, 121, 22, 108, 97],⟨areaIndex (2,4,8),true,(26767/250000)⟩⟩,
   .regular ⟨.polynomial 10,[126, 1, 18],⟨areaIndex (0,3,4),true,(452043/1000000)⟩⟩, .regular ⟨.polynomial 12,[123, 5, 103],⟨areaIndex (0,4,5),true,(673/2000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (0,2,5),true,(673/2000)⟩⟩, .regular ⟨.polynomial 15,[11],⟨areaIndex (2,4,5),false,(135521/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[102, 111, 21, 130, 135, 1],⟨areaIndex (0,2,7),true,(130527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[20, 110, 21, 131, 133, 121, 11],⟨areaIndex (2,7,9),true,(3867/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(3867/31250)⟩, ⟨areaIndex (0,2,7),true,(130527/1000000)⟩, ⟨areaIndex (2,4,5),false,(135521/200000)⟩,
   ⟨areaIndex (0,2,5),true,(673/2000)⟩, ⟨areaIndex (0,4,5),true,(673/2000)⟩, ⟨areaIndex (0,3,4),true,(452043/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(26767/250000)⟩, ⟨areaIndex (0,4,7),true,(27831/125000)⟩, ⟨areaIndex (0,7,9),true,(115531/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(97139/500000)⟩, ⟨areaIndex (0,5,8),true,(301/2000)⟩, ⟨areaIndex (0,3,9),true,(104823/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[102, 108, 10, 128, 1, 120, 9],⟨areaIndex (2,7,8),true,(110643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[21, 107, 9, 23, 6, 116, 115],⟨areaIndex (3,4,7),true,(137789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[101, 0, 122, 125, 5, 19, 6],⟨areaIndex (0,5,7),true,(91847/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[102, 1, 123, 126, 22, 19, 131],⟨areaIndex (0,7,8),true,(170721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[6, 112, 95, 10, 141, 109, 108],⟨areaIndex (0,3,8),false,(703497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[7, 113, 96, 11, 139, 106, 105],⟨areaIndex (0,8,9),false,(372403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[102, 114, 118, 121, 143, 142, 9],⟨areaIndex (0,2,8),true,(136553/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[103, 115, 119, 122, 24, 11],⟨areaIndex (0,5,8),true,(151109/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[140, 15, 6],⟨areaIndex (0,3,4),true,(453437/1000000)⟩⟩, .regular ⟨.polynomial 16,[141, 6, 122],⟨areaIndex (0,3,5),true,(138347/250000)⟩⟩,
   .regular ⟨.polynomial 27,[142, 6, 121],⟨areaIndex (0,3,8),true,(356721/1000000)⟩⟩, .regular ⟨.polynomial 17,[139, 3, 119],⟨areaIndex (0,4,5),true,(337109/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(337109/1000000)⟩, ⟨areaIndex (0,3,8),true,(356721/1000000)⟩, ⟨areaIndex (0,3,5),true,(138347/250000)⟩,
   ⟨areaIndex (0,3,4),true,(453437/1000000)⟩, ⟨areaIndex (0,5,8),true,(151109/1000000)⟩, ⟨areaIndex (0,2,8),true,(136553/500000)⟩,
   ⟨areaIndex (0,8,9),false,(372403/500000)⟩, ⟨areaIndex (0,3,8),false,(703497/1000000)⟩, ⟨areaIndex (0,7,8),true,(170721/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(91847/250000)⟩, ⟨areaIndex (3,4,7),true,(137789/1000000)⟩, ⟨areaIndex (2,7,8),true,(110643/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 18,[135, 132, 10],⟨areaIndex (2,3,4),true,(323789/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 13, 119],⟨areaIndex (2,8,9),true,(327387/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[151, 108, 4, 136, 95],⟨areaIndex (0,3,9),true,(21151/200000)⟩⟩, .regular ⟨.polynomial 29,[6, 123, 143, 132, 117],⟨areaIndex (3,4,8),true,(46551/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 124, 4, 128, 112],⟨areaIndex (0,5,8),true,(152449/1000000)⟩⟩, .regular ⟨.polynomial 6,[138, 149, 126, 154, 137, 7, 122],⟨areaIndex (2,5,7),true,(195151/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[150, 4, 128, 11, 3, 17, 88],⟨areaIndex (0,7,9),true,(58009/500000)⟩⟩, .regular ⟨.polynomial 24,[156, 128, 9, 139, 22, 17, 100],⟨areaIndex (0,4,7),true,(112603/500000)⟩⟩,
   .regular ⟨.polynomial 25,[157, 128, 144, 148, 23, 4, 124],⟨areaIndex (2,4,8),true,(107653/1000000)⟩⟩, .regular ⟨.polynomial 10,[153, 1, 19],⟨areaIndex (0,3,4),true,(91199/200000)⟩⟩,
   .regular ⟨.polynomial 12,[150, 5, 130],⟨areaIndex (0,4,5),true,(338449/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 135, 131],⟨areaIndex (3,4,5),true,(139551/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(139551/500000)⟩, ⟨areaIndex (0,4,5),true,(338449/1000000)⟩, ⟨areaIndex (0,3,4),true,(91199/200000)⟩,
   ⟨areaIndex (2,4,8),true,(107653/1000000)⟩, ⟨areaIndex (0,4,7),true,(112603/500000)⟩, ⟨areaIndex (0,7,9),true,(58009/500000)⟩,
   ⟨areaIndex (2,5,7),true,(195151/1000000)⟩, ⟨areaIndex (0,5,8),true,(152449/1000000)⟩, ⟨areaIndex (3,4,8),true,(46551/500000)⟩,
   ⟨areaIndex (0,3,9),true,(21151/200000)⟩, ⟨areaIndex (2,8,9),true,(327387/1000000)⟩, ⟨areaIndex (2,3,4),true,(323789/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[1],⟨areaIndex (0,2,5),true,(338449/1000000)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (2,3,5),false,(360449/500000)⟩⟩,
   .regular ⟨.polynomial 15,[13],⟨areaIndex (2,4,5),false,(676211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[131, 140, 24, 159, 164, 2],⟨areaIndex (0,2,7),true,(33159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[23, 139, 24, 160, 162, 150, 14],⟨areaIndex (2,7,9),true,(24797/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[131, 137, 12, 157, 1, 149, 11],⟨areaIndex (2,7,8),true,(55511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[132, 138, 13, 158, 8, 6],⟨areaIndex (3,4,8),true,(292/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[25, 137, 12, 27, 9, 0, 145],⟨areaIndex (3,4,7),true,(138393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[131, 0, 152, 155, 7, 22, 9],⟨areaIndex (0,5,7),true,(370113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[132, 1, 153, 156, 26, 22, 161],⟨areaIndex (0,7,8),true,(34267/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[7, 142, 125, 13, 171, 139, 138],⟨areaIndex (0,3,8),false,(703137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[8, 143, 126, 14, 169, 136, 135],⟨areaIndex (0,8,9),false,(744531/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(744531/1000000)⟩, ⟨areaIndex (0,3,8),false,(703137/1000000)⟩, ⟨areaIndex (0,7,8),true,(34267/200000)⟩,
   ⟨areaIndex (0,5,7),true,(370113/1000000)⟩, ⟨areaIndex (3,4,7),true,(138393/1000000)⟩, ⟨areaIndex (3,4,8),true,(292/3125)⟩,
   ⟨areaIndex (2,7,8),true,(55511/500000)⟩, ⟨areaIndex (2,7,9),true,(24797/200000)⟩, ⟨areaIndex (0,2,7),true,(33159/250000)⟩,
   ⟨areaIndex (2,4,5),false,(676211/1000000)⟩, ⟨areaIndex (2,3,5),false,(360449/500000)⟩, ⟨areaIndex (0,2,5),true,(338449/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[132, 144, 148, 5, 173, 172, 11],⟨areaIndex (0,2,8),true,(273527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[133, 145, 149, 6, 27, 14],⟨areaIndex (0,5,8),true,(152679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[134, 146, 150, 7, 137, 12],⟨areaIndex (2,3,8),false,(582141/1000000)⟩⟩, .regular ⟨.polynomial 28,[171, 19, 7],⟨areaIndex (0,3,4),true,(456599/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[172, 7, 153],⟨areaIndex (0,3,5),true,(556113/1000000)⟩⟩, .regular ⟨.polynomial 27,[173, 7, 152],⟨areaIndex (0,3,8),true,(71467/200000)⟩⟩,
   .regular ⟨.polynomial 17,[170, 4, 150],⟨areaIndex (0,4,5),true,(338679/1000000)⟩⟩, .regular ⟨.polynomial 18,[166, 163, 11],⟨areaIndex (2,3,4),true,(324393/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 15, 150],⟨areaIndex (2,8,9),true,(328007/1000000)⟩⟩, .regular ⟨.polynomial 0,[14, 157, 153],⟨areaIndex (3,4,5),true,(3493/12500)⟩⟩,
   .regular ⟨.polynomial 21,[183, 140, 5, 168, 20],⟨areaIndex (0,3,9),true,(106121/1000000)⟩⟩, .regular ⟨.polynomial 1,[171, 161, 169, 1, 146],⟨areaIndex (3,5,9),true,(107201/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(107201/1000000)⟩, ⟨areaIndex (0,3,9),true,(106121/1000000)⟩, ⟨areaIndex (3,4,5),true,(3493/12500)⟩,
   ⟨areaIndex (2,8,9),true,(328007/1000000)⟩, ⟨areaIndex (2,3,4),true,(324393/1000000)⟩, ⟨areaIndex (0,4,5),true,(338679/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(71467/200000)⟩, ⟨areaIndex (0,3,5),true,(556113/1000000)⟩, ⟨areaIndex (0,3,4),true,(456599/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(582141/1000000)⟩, ⟨areaIndex (0,5,8),true,(152679/1000000)⟩, ⟨areaIndex (0,2,8),true,(273527/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[8, 156, 176, 2, 150],⟨areaIndex (3,4,8),true,(93559/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 157, 6, 161, 145],⟨areaIndex (0,5,8),true,(30637/200000)⟩⟩,
   .regular ⟨.polynomial 6,[171, 182, 159, 187, 170, 9, 155],⟨areaIndex (2,5,7),true,(4887/25000)⟩⟩, .regular ⟨.polynomial 30,[183, 6, 161, 14, 4, 21, 12],⟨areaIndex (0,7,9),true,(7271/62500)⟩⟩,
   .regular ⟨.polynomial 24,[189, 161, 11, 172, 27, 20, 26],⟨areaIndex (0,4,7),true,(113123/500000)⟩⟩, .regular ⟨.polynomial 25,[190, 161, 177, 181, 28, 4, 157],⟨areaIndex (2,4,8),true,(27009/250000)⟩⟩,
   .regular ⟨.polynomial 10,[186, 1, 22],⟨areaIndex (0,3,4),true,(457639/1000000)⟩⟩, .regular ⟨.polynomial 12,[183, 5, 163],⟨areaIndex (0,4,5),true,(67837/200000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 168, 164],⟨areaIndex (3,4,5),true,(279559/1000000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (0,2,5),true,(67837/200000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (2,3,5),false,(720441/1000000)⟩⟩, .regular ⟨.polynomial 15,[15],⟨areaIndex (2,4,5),false,(675607/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(675607/1000000)⟩, ⟨areaIndex (2,3,5),false,(720441/1000000)⟩, ⟨areaIndex (0,2,5),true,(67837/200000)⟩,
   ⟨areaIndex (3,4,5),true,(279559/1000000)⟩, ⟨areaIndex (0,4,5),true,(67837/200000)⟩, ⟨areaIndex (0,3,4),true,(457639/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(27009/250000)⟩, ⟨areaIndex (0,4,7),true,(113123/500000)⟩, ⟨areaIndex (0,7,9),true,(7271/62500)⟩,
   ⟨areaIndex (2,5,7),true,(4887/25000)⟩, ⟨areaIndex (0,5,8),true,(30637/200000)⟩, ⟨areaIndex (3,4,8),true,(93559/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[164, 173, 27, 192, 197, 2],⟨areaIndex (0,2,7),true,(133431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[26, 172, 27, 193, 195, 183, 16],⟨areaIndex (2,7,9),true,(124083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[164, 170, 12, 190, 1, 182, 11],⟨areaIndex (2,7,8),true,(22233/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[165, 171, 13, 191, 8, 6],⟨areaIndex (3,4,8),true,(93707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[28, 170, 12, 30, 9, 0, 178],⟨areaIndex (3,4,7),true,(138657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[164, 0, 185, 188, 7, 24, 9],⟨areaIndex (0,5,7),true,(185571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[165, 1, 186, 189, 29, 24, 194],⟨areaIndex (0,7,8),true,(171593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[7, 175, 158, 13, 204, 172, 171],⟨areaIndex (0,3,8),false,(702981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[8, 176, 159, 14, 202, 169, 168],⟨areaIndex (0,8,9),false,(186103/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[165, 177, 181, 5, 206, 205, 11],⟨areaIndex (0,2,8),true,(136853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[166, 178, 182, 6, 29, 14],⟨areaIndex (0,5,8),true,(153271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[167, 179, 183, 7, 170, 12],⟨areaIndex (2,3,8),false,(7273/12500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(7273/12500)⟩, ⟨areaIndex (0,5,8),true,(153271/1000000)⟩, ⟨areaIndex (0,2,8),true,(136853/500000)⟩,
   ⟨areaIndex (0,8,9),false,(186103/250000)⟩, ⟨areaIndex (0,3,8),false,(702981/1000000)⟩, ⟨areaIndex (0,7,8),true,(171593/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(185571/500000)⟩, ⟨areaIndex (3,4,7),true,(138657/1000000)⟩, ⟨areaIndex (3,4,8),true,(93707/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(22233/200000)⟩, ⟨areaIndex (2,7,9),true,(124083/1000000)⟩, ⟨areaIndex (0,2,7),true,(133431/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[204, 19, 7],⟨areaIndex (0,3,4),true,(457903/1000000)⟩⟩, .regular ⟨.polynomial 16,[205, 7, 186],⟨areaIndex (0,3,5),true,(278571/500000)⟩⟩,
   .regular ⟨.polynomial 27,[206, 7, 185],⟨areaIndex (0,3,8),true,(357593/1000000)⟩⟩, .regular ⟨.polynomial 17,[203, 4, 183],⟨areaIndex (0,4,5),true,(339271/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[199, 196, 11],⟨areaIndex (2,3,4),true,(324657/1000000)⟩⟩, .regular ⟨.polynomial 20,[14, 15, 183],⟨areaIndex (2,8,9),true,(41031/125000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 190, 186],⟨areaIndex (3,4,5),true,(279707/1000000)⟩⟩, .regular ⟨.polynomial 21,[216, 31, 5, 201, 20],⟨areaIndex (0,3,9),true,(53171/500000)⟩⟩,
   .regular ⟨.polynomial 1,[204, 194, 202, 1, 179],⟨areaIndex (3,5,9),true,(2681/25000)⟩⟩, .regular ⟨.polynomial 29,[8, 189, 209, 2, 183],⟨areaIndex (3,4,8),true,(93759/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 190, 6, 194, 178],⟨areaIndex (0,5,8),true,(76731/500000)⟩⟩, .regular ⟨.polynomial 6,[204, 215, 192, 220, 203, 9, 188],⟨areaIndex (2,5,7),true,(48901/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(48901/250000)⟩, ⟨areaIndex (0,5,8),true,(76731/500000)⟩, ⟨areaIndex (3,4,8),true,(93759/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(2681/25000)⟩, ⟨areaIndex (0,3,9),true,(53171/500000)⟩, ⟨areaIndex (3,4,5),true,(279707/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(41031/125000)⟩, ⟨areaIndex (2,3,4),true,(324657/1000000)⟩, ⟨areaIndex (0,4,5),true,(339271/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(357593/1000000)⟩, ⟨areaIndex (0,3,5),true,(278571/500000)⟩, ⟨areaIndex (0,3,4),true,(457903/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[216, 6, 194, 14, 4, 21, 12],⟨areaIndex (0,7,9),true,(29133/250000)⟩⟩, .regular ⟨.polynomial 24,[222, 194, 11, 205, 27, 20, 26],⟨areaIndex (0,4,7),true,(56697/250000)⟩⟩,
   .regular ⟨.polynomial 25,[223, 194, 210, 214, 28, 4, 190],⟨areaIndex (2,4,8),true,(3381/31250)⟩⟩, .regular ⟨.polynomial 10,[219, 1, 22],⟨areaIndex (0,3,4),true,(91689/200000)⟩⟩,
   .regular ⟨.polynomial 12,[216, 5, 196],⟨areaIndex (0,4,5),true,(169731/500000)⟩⟩, .regular ⟨.polynomial 31,[7, 201, 197],⟨areaIndex (3,4,5),true,(279759/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1],⟨areaIndex (0,2,5),true,(169731/500000)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (2,3,5),false,(720241/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[15],⟨areaIndex (2,4,5),false,(675343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[197, 206, 27, 225, 230, 2],⟨areaIndex (0,2,7),true,(33433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[26, 205, 27, 226, 228, 216, 16],⟨areaIndex (2,7,9),true,(124121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[197, 203, 12, 223, 1, 215, 11],⟨areaIndex (2,7,8),true,(111219/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(111219/1000000)⟩, ⟨areaIndex (2,7,9),true,(124121/1000000)⟩, ⟨areaIndex (0,2,7),true,(33433/250000)⟩,
   ⟨areaIndex (2,4,5),false,(675343/1000000)⟩, ⟨areaIndex (2,3,5),false,(720241/1000000)⟩, ⟨areaIndex (0,2,5),true,(169731/500000)⟩,
   ⟨areaIndex (3,4,5),true,(279759/1000000)⟩, ⟨areaIndex (0,4,5),true,(169731/500000)⟩, ⟨areaIndex (0,3,4),true,(91689/200000)⟩,
   ⟨areaIndex (2,4,8),true,(3381/31250)⟩, ⟨areaIndex (0,4,7),true,(56697/250000)⟩, ⟨areaIndex (0,7,9),true,(29133/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[198, 204, 13, 224, 8, 6],⟨areaIndex (3,4,8),true,(18767/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[28, 203, 12, 30, 9, 0, 211],⟨areaIndex (3,4,7),true,(69393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[197, 0, 218, 221, 7, 24, 9],⟨areaIndex (0,5,7),true,(37153/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[198, 1, 219, 222, 29, 24, 227],⟨areaIndex (0,7,8),true,(171707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[7, 208, 191, 13, 237, 205, 204],⟨areaIndex (0,3,8),false,(10983/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[8, 209, 192, 14, 235, 202, 201],⟨areaIndex (0,8,9),false,(18609/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[198, 210, 214, 5, 239, 238, 11],⟨areaIndex (0,2,8),true,(13689/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[199, 211, 215, 6, 29, 14],⟨areaIndex (0,5,8),true,(30699/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[200, 212, 216, 7, 203, 12],⟨areaIndex (2,3,8),false,(581709/1000000)⟩⟩, .regular ⟨.polynomial 28,[237, 19, 7],⟨areaIndex (0,3,4),true,(229287/500000)⟩⟩,
   .regular ⟨.polynomial 16,[238, 7, 219],⟨areaIndex (0,3,5),true,(55753/100000)⟩⟩, .regular ⟨.polynomial 27,[239, 7, 218],⟨areaIndex (0,3,8),true,(357707/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(357707/1000000)⟩, ⟨areaIndex (0,3,5),true,(55753/100000)⟩, ⟨areaIndex (0,3,4),true,(229287/500000)⟩,
   ⟨areaIndex (2,3,8),false,(581709/1000000)⟩, ⟨areaIndex (0,5,8),true,(30699/200000)⟩, ⟨areaIndex (0,2,8),true,(13689/50000)⟩,
   ⟨areaIndex (0,8,9),false,(18609/25000)⟩, ⟨areaIndex (0,3,8),false,(10983/15625)⟩, ⟨areaIndex (0,7,8),true,(171707/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(37153/100000)⟩, ⟨areaIndex (3,4,7),true,(69393/500000)⟩, ⟨areaIndex (3,4,8),true,(18767/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 17,[236, 4, 216],⟨areaIndex (0,4,5),true,(67899/200000)⟩⟩, .regular ⟨.polynomial 18,[232, 229, 11],⟨areaIndex (2,3,4),true,(162393/500000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 15, 216],⟨areaIndex (2,8,9),true,(16417/50000)⟩⟩, .regular ⟨.polynomial 0,[14, 223, 219],⟨areaIndex (3,4,5),true,(55967/200000)⟩⟩,
   .regular ⟨.polynomial 21,[249, 31, 5, 234, 20],⟨areaIndex (0,3,9),true,(21287/200000)⟩⟩, .regular ⟨.polynomial 1,[237, 227, 235, 1, 212],⟨areaIndex (3,5,9),true,(107259/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 222, 242, 2, 216],⟨areaIndex (3,4,8),true,(93861/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 223, 6, 227, 211],⟨areaIndex (0,5,8),true,(153567/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[237, 248, 225, 253, 236, 9, 221],⟨areaIndex (2,5,7),true,(195651/1000000)⟩⟩, .regular ⟨.polynomial 30,[249, 6, 227, 14, 4, 21, 12],⟨areaIndex (0,7,9),true,(29153/250000)⟩⟩,
   .regular ⟨.polynomial 24,[255, 227, 11, 238, 27, 20, 26],⟨areaIndex (0,4,7),true,(45403/200000)⟩⟩, .regular ⟨.polynomial 25,[256, 227, 243, 247, 28, 4, 223],⟨areaIndex (2,4,8),true,(108261/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(108261/1000000)⟩, ⟨areaIndex (0,4,7),true,(45403/200000)⟩, ⟨areaIndex (0,7,9),true,(29153/250000)⟩,
   ⟨areaIndex (2,5,7),true,(195651/1000000)⟩, ⟨areaIndex (0,5,8),true,(153567/1000000)⟩, ⟨areaIndex (3,4,8),true,(93861/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(107259/1000000)⟩, ⟨areaIndex (0,3,9),true,(21287/200000)⟩, ⟨areaIndex (3,4,5),true,(55967/200000)⟩,
   ⟨areaIndex (2,8,9),true,(16417/50000)⟩, ⟨areaIndex (2,3,4),true,(162393/500000)⟩, ⟨areaIndex (0,4,5),true,(67899/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 10,[252, 1, 22],⟨areaIndex (0,3,4),true,(458801/1000000)⟩⟩, .regular ⟨.polynomial 12,[249, 5, 229],⟨areaIndex (0,4,5),true,(339567/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 234, 230],⟨areaIndex (3,4,5),true,(279861/1000000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (0,2,5),true,(339567/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (2,3,5),false,(720139/1000000)⟩⟩, .regular ⟨.polynomial 15,[15],⟨areaIndex (2,4,5),false,(337607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[230, 239, 27, 258, 263, 2],⟨areaIndex (0,2,7),true,(26769/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[26, 238, 27, 259, 261, 249, 16],⟨areaIndex (2,7,9),true,(124137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[230, 236, 12, 256, 1, 248, 11],⟨areaIndex (2,7,8),true,(2781/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[231, 237, 13, 257, 8, 6],⟨areaIndex (3,4,8),true,(93893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[28, 236, 12, 30, 9, 0, 244],⟨areaIndex (3,4,7),true,(69421/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[230, 0, 251, 254, 7, 24, 9],⟨areaIndex (0,5,7),true,(371677/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(371677/1000000)⟩, ⟨areaIndex (3,4,7),true,(69421/500000)⟩, ⟨areaIndex (3,4,8),true,(93893/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(2781/25000)⟩, ⟨areaIndex (2,7,9),true,(124137/1000000)⟩, ⟨areaIndex (0,2,7),true,(26769/200000)⟩,
   ⟨areaIndex (2,4,5),false,(337607/500000)⟩, ⟨areaIndex (2,3,5),false,(720139/1000000)⟩, ⟨areaIndex (0,2,5),true,(339567/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(279861/1000000)⟩, ⟨areaIndex (0,4,5),true,(339567/1000000)⟩, ⟨areaIndex (0,3,4),true,(458801/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[231, 1, 252, 255, 29, 24, 260],⟨areaIndex (0,7,8),true,(42939/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[7, 241, 224, 13, 267, 234, 233],⟨areaIndex (0,8,9),false,(372167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[230, 242, 246, 4, 271, 270, 10],⟨areaIndex (0,2,8),true,(273809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[231, 243, 247, 5, 28, 13],⟨areaIndex (0,5,8),true,(153579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[232, 244, 248, 6, 235, 11],⟨areaIndex (2,3,8),false,(290821/500000)⟩⟩, .regular ⟨.polynomial 28,[269, 18, 6],⟨areaIndex (0,3,4),true,(458857/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[270, 6, 251],⟨areaIndex (0,3,5),true,(557677/1000000)⟩⟩, .regular ⟨.polynomial 17,[267, 3, 247],⟨areaIndex (0,4,5),true,(339579/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 12, 246],⟨areaIndex (2,8,9),true,(328377/1000000)⟩⟩, .regular ⟨.polynomial 0,[11, 253, 249],⟨areaIndex (3,4,5),true,(279893/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[279, 28, 3, 264, 17],⟨areaIndex (0,3,9),true,(4259/40000)⟩⟩, .regular ⟨.polynomial 29,[5, 251, 271, 1, 245],⟨areaIndex (3,4,8),true,(5869/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(5869/62500)⟩, ⟨areaIndex (0,3,9),true,(4259/40000)⟩, ⟨areaIndex (3,4,5),true,(279893/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(328377/1000000)⟩, ⟨areaIndex (0,4,5),true,(339579/1000000)⟩, ⟨areaIndex (0,3,5),true,(557677/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(458857/1000000)⟩, ⟨areaIndex (2,3,8),false,(290821/500000)⟩, ⟨areaIndex (0,5,8),true,(153579/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(273809/1000000)⟩, ⟨areaIndex (0,8,9),false,(372167/500000)⟩, ⟨areaIndex (0,7,8),true,(42939/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[5, 252, 4, 256, 240],⟨areaIndex (0,5,8),true,(76803/500000)⟩⟩, .regular ⟨.polynomial 30,[277, 4, 255, 10, 2, 16, 8],⟨areaIndex (0,7,9),true,(14581/125000)⟩⟩,
   .regular ⟨.polynomial 24,[283, 255, 7, 266, 22, 15, 21],⟨areaIndex (0,4,7),true,(227113/1000000)⟩⟩, .regular ⟨.polynomial 10,[279, 0, 16],⟨areaIndex (0,3,4),true,(91791/200000)⟩⟩,
   .regular ⟨.polynomial 12,[276, 3, 256],⟨areaIndex (0,4,5),true,(169803/500000)⟩⟩, .regular ⟨.polynomial 31,[5, 261, 257],⟨areaIndex (3,4,5),true,(8747/31250)⟩⟩,
   .regular ⟨.polynomial 13,[1],⟨areaIndex (0,2,5),true,(169803/500000)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (2,3,5),false,(22503/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[254, 260, 7, 280, 4, 2],⟨areaIndex (3,4,8),true,(46959/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[19, 259, 7, 20, 5, 0, 267],⟨areaIndex (3,4,7),true,(138867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[253, 0, 274, 277, 3, 15, 5],⟨areaIndex (0,5,7),true,(92933/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[251, 263, 267, 2, 16, 6],⟨areaIndex (0,5,8),true,(153611/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(153611/1000000)⟩, ⟨areaIndex (0,5,7),true,(92933/250000)⟩, ⟨areaIndex (3,4,7),true,(138867/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(46959/500000)⟩, ⟨areaIndex (2,3,5),false,(22503/31250)⟩, ⟨areaIndex (0,2,5),true,(169803/500000)⟩,
   ⟨areaIndex (3,4,5),true,(8747/31250)⟩, ⟨areaIndex (0,4,5),true,(169803/500000)⟩, ⟨areaIndex (0,3,4),true,(91791/200000)⟩,
   ⟨areaIndex (0,4,7),true,(227113/1000000)⟩, ⟨areaIndex (0,7,9),true,(14581/125000)⟩, ⟨areaIndex (0,5,8),true,(76803/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 28,[288, 9, 2],⟨areaIndex (0,3,4),true,(22949/50000)⟩⟩, .regular ⟨.polynomial 16,[289, 2, 270],⟨areaIndex (0,3,5),true,(139433/250000)⟩⟩,
   .regular ⟨.polynomial 17,[286, 2, 266],⟨areaIndex (0,4,5),true,(339611/1000000)⟩⟩, .regular ⟨.polynomial 18,[282, 279, 5],⟨areaIndex (2,3,4),true,(324867/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 272, 268],⟨areaIndex (3,4,5),true,(139959/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 269, 289, 0, 263],⟨areaIndex (3,4,8),true,(93923/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 270, 3, 274, 258],⟨areaIndex (0,5,8),true,(153621/1000000)⟩⟩, .regular ⟨.polynomial 24,[300, 272, 5, 283, 12, 9, 11],⟨areaIndex (0,4,7),true,(227153/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[296, 0, 10],⟨areaIndex (0,3,4),true,(22951/50000)⟩⟩, .regular ⟨.polynomial 12,[293, 2, 273],⟨areaIndex (0,4,5),true,(339621/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 278, 274],⟨areaIndex (3,4,5),true,(279923/1000000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (0,2,5),true,(339621/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(339621/1000000)⟩, ⟨areaIndex (3,4,5),true,(279923/1000000)⟩, ⟨areaIndex (0,4,5),true,(339621/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(22951/50000)⟩, ⟨areaIndex (0,4,7),true,(227153/1000000)⟩, ⟨areaIndex (0,5,8),true,(153621/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93923/1000000)⟩, ⟨areaIndex (3,4,5),true,(139959/500000)⟩, ⟨areaIndex (2,3,4),true,(324867/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(339611/1000000)⟩, ⟨areaIndex (0,3,5),true,(139433/250000)⟩, ⟨areaIndex (0,3,4),true,(22949/50000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 14,[1],⟨areaIndex (2,3,5),false,(720077/1000000)⟩⟩, .regular ⟨.polynomial 15,[9],⟨areaIndex (2,4,5),false,(675133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[272, 278, 7, 298, 5, 3],⟨areaIndex (3,4,8),true,(93929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[267, 279, 283, 0, 13, 5],⟨areaIndex (0,5,8),true,(153623/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(153623/1000000)⟩, ⟨areaIndex (3,4,8),true,(93929/1000000)⟩, ⟨areaIndex (2,4,5),false,(675133/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(720077/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(339621/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(139433/250000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(339621/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(153623/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(720077/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(675133/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmStage1
