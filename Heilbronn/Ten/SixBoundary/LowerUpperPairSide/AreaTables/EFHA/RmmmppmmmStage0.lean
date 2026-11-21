module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(143553/500000)), ((21139/200000),(43887/125000)), ((440533/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((146689/1000000),(110913/200000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((106589/250000),(907/1000)), ((404949/1000000),(867349/1000000)), ((213489/1000000),(4191/6250)), ((90227/250000),(699793/1000000)), ((71/100),(1)), ((119863/1000000),(24107/40000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,8),false,(134782958403/250000000000)⟩, ⟨areaIndex (2,3,5),false,(959030431/1000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(418351046861/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(167091053/500000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(37399747/100000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(125152851183/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (134782958403/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959030431/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (418351046861/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (167091053/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (37399747/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (125152851183/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 9 0 3 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 0 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,5,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (3,5,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (4,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(3,4,8),(3,4,9)]), ((-1023/1000),[(3,4,8)]), ((1023/1000),[(4,8,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 8) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((-1),[(3,7,8)]), ((-1),[(7,8,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (4,5,9) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 9 3 5 7 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (3,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (3,4,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 27, 17],⟨areaIndex (0,4,7),false,(650703/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 16, 12],⟨areaIndex (5,7,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 16, 10],⟨areaIndex (3,8,9),false,(442107/1000000)⟩⟩, .regular ⟨.polynomial 3,[32, 27, 30, 29, 2],⟨areaIndex (0,3,8),true,(112479/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 17, 32, 24, 6],⟨areaIndex (0,3,9),true,(15527/62500)⟩⟩, .regular ⟨.polynomial 5,[34, 17, 1, 22, 6],⟨areaIndex (0,3,7),true,(139117/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 19, 1, 21, 12],⟨areaIndex (3,7,9),true,(67973/500000)⟩⟩, .regular ⟨.polynomial 7,[13, 4, 2, 21, 20],⟨areaIndex (0,3,8),false,(460811/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 16, 33, 22, 8],⟨areaIndex (0,5,8),true,(4149/20000)⟩⟩, .regular ⟨.polynomial 9,[0, 21, 33, 23, 1],⟨areaIndex (5,7,8),true,(49087/500000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 18, 24, 19, 7],⟨areaIndex (4,5,8),true,(58689/500000)⟩⟩, .regular ⟨.polynomial 11,[34, 24, 32, 31, 14],⟨areaIndex (2,5,9),true,(33959/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(33959/250000)⟩, ⟨areaIndex (4,5,8),true,(58689/500000)⟩, ⟨areaIndex (5,7,8),true,(49087/500000)⟩,
   ⟨areaIndex (0,5,8),true,(4149/20000)⟩, ⟨areaIndex (0,3,8),false,(460811/1000000)⟩, ⟨areaIndex (3,7,9),true,(67973/500000)⟩,
   ⟨areaIndex (0,3,7),true,(139117/1000000)⟩, ⟨areaIndex (0,3,9),true,(15527/62500)⟩, ⟨areaIndex (0,3,8),true,(112479/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(442107/1000000)⟩, ⟨areaIndex (5,7,9),false,(628107/1000000)⟩, ⟨areaIndex (0,4,7),false,(650703/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 1, 40, 34, 43, 28, 16],⟨areaIndex (0,4,8),true,(54653/500000)⟩⟩, .regular ⟨.polynomial 13,[26, 32, 1, 29, 33, 2, 15],⟨areaIndex (4,8,9),true,(59099/500000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 22, 26, 39, 38, 27, 12],⟨areaIndex (0,3,8),true,(17873/100000)⟩⟩, .regular ⟨.polynomial 15,[28, 39, 40, 27, 10, 5, 21],⟨areaIndex (7,8,9),true,(140561/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 10, 31],⟨areaIndex (0,5,7),false,(32401/50000)⟩⟩, .regular ⟨.polynomial 17,[34, 10, 27],⟨areaIndex (3,4,9),true,(160973/500000)⟩⟩,
   .regular ⟨.polynomial 18,[33, 30, 8],⟨areaIndex (3,5,8),true,(142087/500000)⟩⟩, .regular ⟨.polynomial 19,[8, 5, 27],⟨areaIndex (4,5,9),true,(5134/15625)⟩⟩,
   .regular ⟨.polynomial 20,[0],⟨areaIndex (3,4,9),false,(551561/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (4,5,9),false,(558191/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[40],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 21,[36],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(558191/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(551561/1000000)⟩, ⟨areaIndex (4,5,9),true,(5134/15625)⟩, ⟨areaIndex (3,5,8),true,(142087/500000)⟩,
   ⟨areaIndex (3,4,9),true,(160973/500000)⟩, ⟨areaIndex (0,5,7),false,(32401/50000)⟩, ⟨areaIndex (7,8,9),true,(140561/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(17873/100000)⟩, ⟨areaIndex (4,8,9),true,(59099/500000)⟩, ⟨areaIndex (0,4,8),true,(54653/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 22 ⟨areaIndex (3,4,8), areaIndex (3,4,9), areaIndex (4,8,9), (1023/1000)⟩ [40, 3] ⟨areaIndex (4,8,9),true,(64287/500000)⟩, .regular ⟨.polynomial 23,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[9, 16, 50, 17, 21, 39, 19],⟨areaIndex (3,8,9),true,(58269/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[4, 35, 0, 8, 33, 22],⟨areaIndex (0,3,8),false,(368711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[5, 36, 1, 9, 56, 53],⟨areaIndex (0,5,8),true,(217017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[6, 37, 2, 10, 6],⟨areaIndex (3,8,9),false,(409963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[7, 38, 3, 11, 48, 10],⟨areaIndex (4,5,8),true,(129611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[9, 39, 6, 0, 7, 10],⟨areaIndex (3,4,8),false,(187747/500000)⟩⟩,
   .regular ⟨.polynomial 24,[44, 16],⟨areaIndex (3,5,9),true,(740411/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 8, 41],⟨areaIndex (4,5,9),true,(70237/200000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 1, 62, 54, 8],⟨areaIndex (0,3,9),true,(275491/1000000)⟩⟩, .regular ⟨.polynomial 26,[64, 2, 40, 11, 41],⟨areaIndex (3,4,9),true,(83471/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(83471/200000)⟩, ⟨areaIndex (0,3,9),true,(275491/1000000)⟩, ⟨areaIndex (4,5,9),true,(70237/200000)⟩,
   ⟨areaIndex (3,5,9),true,(740411/1000000)⟩, ⟨areaIndex (3,4,8),false,(187747/500000)⟩, ⟨areaIndex (4,5,8),true,(129611/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(409963/1000000)⟩, ⟨areaIndex (0,5,8),true,(217017/1000000)⟩, ⟨areaIndex (0,3,8),false,(368711/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(58269/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,8,9),true,(64287/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 5,[65, 48, 21, 53, 4],⟨areaIndex (0,3,7),true,(27019/125000)⟩⟩, .regular ⟨.polynomial 6,[0, 4, 2, 52, 43],⟨areaIndex (3,7,9),true,(105473/500000)⟩⟩,
   .regular ⟨.polynomial 27,[25, 50, 62, 54, 10],⟨areaIndex (4,7,8),true,(48971/500000)⟩⟩, .regular ⟨.polynomial 10,[55, 47, 20, 14, 9],⟨areaIndex (4,5,8),true,(76207/500000)⟩⟩,
   .regular ⟨.polynomial 11,[63, 7, 61, 60, 43],⟨areaIndex (2,5,9),true,(8873/62500)⟩⟩, .regular ⟨.polynomial 13,[8, 60, 0, 57, 61, 1, 15],⟨areaIndex (4,8,9),true,(8451/62500)⟩⟩,
   .regular ⟨.polynomial 28,[57, 0, 54, 8, 23, 52, 21],⟨areaIndex (5,7,8),true,(16241/125000)⟩⟩, .regular ⟨.polynomial 16,[49, 6, 58],⟨areaIndex (0,5,7),false,(114197/200000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 68, 1],⟨areaIndex (0,5,7),true,(87989/200000)⟩⟩, .regular ⟨.polynomial 30,[62, 57, 6],⟨areaIndex (3,4,8),true,(141971/500000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 58, 3],⟨areaIndex (3,5,8),true,(39491/125000)⟩⟩, .regular ⟨.polynomial 19,[7, 5, 55],⟨areaIndex (4,5,9),true,(38063/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(38063/100000)⟩, ⟨areaIndex (3,5,8),true,(39491/125000)⟩, ⟨areaIndex (3,4,8),true,(141971/500000)⟩,
   ⟨areaIndex (0,5,7),true,(87989/200000)⟩, ⟨areaIndex (0,5,7),false,(114197/200000)⟩, ⟨areaIndex (5,7,8),true,(16241/125000)⟩,
   ⟨areaIndex (4,8,9),true,(8451/62500)⟩, ⟨areaIndex (2,5,9),true,(8873/62500)⟩, ⟨areaIndex (4,5,8),true,(76207/500000)⟩,
   ⟨areaIndex (4,7,8),true,(48971/500000)⟩, ⟨areaIndex (3,7,9),true,(105473/500000)⟩, ⟨areaIndex (0,3,7),true,(27019/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 20,[0],⟨areaIndex (3,4,9),false,(499507/1000000)⟩⟩, .regular ⟨.polynomial 20,[13],⟨areaIndex (4,5,9),false,(231391/500000)⟩⟩,
   .regular ⟨.polynomial 21,[17],⟨areaIndex (3,4,5),false,(69863/500000)⟩⟩, .support 22 ⟨areaIndex (3,4,8), areaIndex (3,4,9), areaIndex (4,8,9), (1023/1000)⟩ [5, 2] ⟨areaIndex (4,8,9),true,(145299/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,4, false⟩,[58, 67, 7, 15, 81, 70],⟨areaIndex (3,4,7),true,(96171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[9, 10, 77, 24, 18, 20, 15],⟨areaIndex (3,8,9),true,(31187/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[31, 62, 0, 7, 72, 6],⟨areaIndex (4,5,8),true,(81879/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[5, 63, 3, 0, 4, 6],⟨areaIndex (3,4,8),false,(286167/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 68, 17],⟨areaIndex (3,4,8),true,(287113/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(287113/1000000)⟩, ⟨areaIndex (3,4,8),false,(286167/1000000)⟩, ⟨areaIndex (4,5,8),true,(81879/500000)⟩,
   ⟨areaIndex (3,8,9),true,(31187/100000)⟩, ⟨areaIndex (3,4,7),true,(96171/1000000)⟩, ⟨areaIndex (4,8,9),true,(145299/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(69863/500000)⟩, ⟨areaIndex (4,5,9),false,(231391/500000)⟩, ⟨areaIndex (3,4,9),false,(499507/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (3,4,8)) (low := (287113/1000000))
    (high := (286167/1000000)) hb5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmmmStage0
