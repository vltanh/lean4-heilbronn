module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpmmmH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(30579/50000)), ((21139/200000),(361109/1000000)), ((626163/1000000),(881577/1000000)), ((38039/50000),(907/1000)), ((25139/62500),(671769/1000000)), ((38039/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((618787/1000000),(86617/100000)), ((83277/200000),(667279/1000000)), ((109447/500000),(76051/125000)), ((9479/25000),(808223/1000000)), ((389051/500000),(1)), ((119863/1000000),(233637/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(125864347437/250000000000)⟩, ⟨areaIndex (3,5,9),false,(403886757/500000000)⟩, ⟨areaIndex (2,5,7),false,(657832420477/1000000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,4),false,(33435583369/50000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,7),false,(76234826529/100000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(25139/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(38039/50000)⟩, ⟨areaIndex (1,5,9),true,(360523542607/1000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(16564416631/50000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(38039/50000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(5041194553/25000000000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(521181511471/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(141237855527/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(37520944463/200000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (125864347437/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (403886757/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (657832420477/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (33435583369/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (76234826529/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (25139/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (38039/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (360523542607/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (16564416631/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (38039/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (5041194553/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (521181511471/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (141237855527/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37520944463/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 0 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 2 4 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 5 9 1 2 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def relation22 : Relation := .fan (0,3,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (5,7,9) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 2 3 5 7 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 7 2 3 5 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (3,8,9) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,1,4,7,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 29, 24],⟨areaIndex (1,2,7),false,(127/250)⟩⟩, .regular ⟨.polynomial 1,[2, 14, 10],⟨areaIndex (3,5,7),false,(217887/500000)⟩⟩,
   .regular ⟨.polynomial 2,[34, 25, 33, 27, 7],⟨areaIndex (2,5,9),true,(12897/100000)⟩⟩, .regular ⟨.polynomial 3,[44, 27, 41, 32, 8],⟨areaIndex (0,3,7),true,(94981/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 28, 33, 29, 2],⟨areaIndex (1,2,3),true,(324721/1000000)⟩⟩, .regular ⟨.polynomial 4,[35, 29, 34, 30, 10],⟨areaIndex (3,5,7),true,(203897/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[31, 16, 25, 0, 8],⟨areaIndex (3,5,8),true,(136379/1000000)⟩⟩, .regular ⟨.polynomial 6,[32, 16, 4, 1, 8],⟨areaIndex (2,5,7),true,(295323/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[33, 16, 5, 1, 9],⟨areaIndex (2,5,8),true,(109363/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 17, 24, 19, 9],⟨areaIndex (3,5,8),true,(165861/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[41, 25, 36, 33, 13],⟨areaIndex (2,5,9),true,(34829/250000)⟩⟩, .regular ⟨.polynomial 10,[3, 46, 21, 49, 2, 7, 18],⟨areaIndex (2,7,8),true,(49039/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(49039/500000)⟩, ⟨areaIndex (2,5,9),true,(34829/250000)⟩, ⟨areaIndex (3,5,8),true,(165861/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(109363/1000000)⟩, ⟨areaIndex (2,5,7),true,(295323/1000000)⟩, ⟨areaIndex (3,5,8),true,(136379/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(203897/1000000)⟩, ⟨areaIndex (1,2,3),true,(324721/1000000)⟩, ⟨areaIndex (0,3,7),true,(94981/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(12897/100000)⟩, ⟨areaIndex (3,5,7),false,(217887/500000)⟩, ⟨areaIndex (1,2,7),false,(127/250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[48, 39, 2, 52, 47, 40, 16],⟨areaIndex (0,5,8),true,(59953/500000)⟩⟩, .regular ⟨.polynomial 12,[24, 38, 31, 30, 33, 7, 14],⟨areaIndex (2,4,7),true,(121771/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 23, 38, 40, 43, 3, 15],⟨areaIndex (1,2,7),true,(169703/1000000)⟩⟩, .regular ⟨.polynomial 14,[50, 2, 5],⟨areaIndex (0,3,5),true,(378767/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 45, 40],⟨areaIndex (1,2,3),true,(355703/1000000)⟩⟩, .regular ⟨.polynomial 16,[41, 3, 33],⟨areaIndex (2,3,4),true,(307771/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 6, 28],⟨areaIndex (2,5,7),true,(300441/1000000)⟩⟩, .regular ⟨.polynomial 18,[36],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(355703/1000000)⟩⟩, .regular ⟨.polynomial 20,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(692229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[30, 13, 10, 58, 64, 53],⟨areaIndex (1,3,8),true,(57871/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(57871/500000)⟩, ⟨areaIndex (2,4,5),false,(692229/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(355703/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,7),true,(300441/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(307771/1000000)⟩, ⟨areaIndex (1,2,3),true,(355703/1000000)⟩, ⟨areaIndex (0,3,5),true,(378767/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(169703/1000000)⟩, ⟨areaIndex (2,4,7),true,(121771/1000000)⟩, ⟨areaIndex (0,5,8),true,(59953/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[30, 34, 57, 11, 61, 41, 40],⟨areaIndex (3,4,8),true,(11569/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[30, 49, 54, 10, 53, 47, 42],⟨areaIndex (4,5,7),true,(166369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[30, 1, 53, 2, 65, 10, 60],⟨areaIndex (0,5,8),true,(66371/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[5, 21, 8, 51, 5],⟨areaIndex (2,5,7),false,(610103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[5, 40, 19, 49, 46, 39, 37],⟨areaIndex (7,8,9),true,(29497/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[9, 38, 42, 23, 12, 8, 60],⟨areaIndex (1,2,7),true,(217153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[10, 39, 43, 24, 10],⟨areaIndex (5,7,9),false,(1532/3125)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[0, 2, 39, 41, 25, 46],⟨areaIndex (3,5,8),true,(170333/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[67, 5, 0],⟨areaIndex (0,3,5),true,(15843/40000)⟩⟩, .regular ⟨.polynomial 0,[3, 62, 57],⟨areaIndex (1,2,3),true,(403153/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[44, 42, 5],⟨areaIndex (5,7,9),true,(75997/250000)⟩⟩, .regular ⟨.polynomial 2,[14, 58, 66, 60, 40],⟨areaIndex (2,5,9),true,(29923/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(29923/200000)⟩, ⟨areaIndex (5,7,9),true,(75997/250000)⟩, ⟨areaIndex (1,2,3),true,(403153/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(15843/40000)⟩, ⟨areaIndex (3,5,8),true,(170333/1000000)⟩, ⟨areaIndex (5,7,9),false,(1532/3125)⟩,
   ⟨areaIndex (1,2,7),true,(217153/1000000)⟩, ⟨areaIndex (7,8,9),true,(29497/250000)⟩, ⟨areaIndex (2,5,7),false,(610103/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(66371/500000)⟩, ⟨areaIndex (4,5,7),true,(166369/1000000)⟩, ⟨areaIndex (3,4,8),true,(11569/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 7,[61, 44, 0, 4, 16],⟨areaIndex (2,5,8),true,(122261/1000000)⟩⟩, .regular ⟨.polynomial 24,[59, 47, 0, 11, 9],⟨areaIndex (4,5,8),true,(94651/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[32, 69, 3, 4, 51, 17, 18],⟨areaIndex (1,2,7),true,(55453/250000)⟩⟩, .regular ⟨.polynomial 11,[6, 66, 7, 79, 74, 67, 43],⟨areaIndex (0,5,8),true,(34283/250000)⟩⟩,
   .regular ⟨.polynomial 26,[65, 51, 4, 56, 63, 14, 20],⟨areaIndex (2,4,7),true,(127219/1000000)⟩⟩, .regular ⟨.polynomial 14,[76, 1, 9],⟨areaIndex (0,3,5),true,(80093/200000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 71, 66],⟨areaIndex (1,2,3),true,(101953/250000)⟩⟩, .regular ⟨.polynomial 16,[67, 2, 59],⟨areaIndex (2,3,4),true,(313219/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (1,2,5),true,(101953/250000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(686781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[51, 70, 75, 7, 1, 24],⟨areaIndex (2,5,7),false,(121853/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[1, 9, 10, 68, 65, 58, 12],⟨areaIndex (7,8,9),true,(12157/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(12157/100000)⟩, ⟨areaIndex (2,5,7),false,(121853/200000)⟩, ⟨areaIndex (2,4,5),false,(686781/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(101953/250000)⟩, ⟨areaIndex (2,3,4),true,(313219/1000000)⟩, ⟨areaIndex (1,2,3),true,(101953/250000)⟩,
   ⟨areaIndex (0,3,5),true,(80093/200000)⟩, ⟨areaIndex (2,4,7),true,(127219/1000000)⟩, ⟨areaIndex (0,5,8),true,(34283/250000)⟩,
   ⟨areaIndex (1,2,7),true,(55453/250000)⟩, ⟨areaIndex (4,5,8),true,(94651/1000000)⟩, ⟨areaIndex (2,5,8),true,(122261/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[28, 13, 61, 42, 5, 3, 79],⟨areaIndex (1,2,7),true,(251773/1000000)⟩⟩, .regular ⟨.polynomial 0,[0, 78, 73],⟨areaIndex (1,2,3),true,(437773/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[60, 58, 2],⟨areaIndex (5,7,9),true,(30757/100000)⟩⟩, .regular ⟨.polynomial 2,[6, 74, 82, 76, 56],⟨areaIndex (2,5,9),true,(78299/500000)⟩⟩,
   .regular ⟨.polynomial 7,[77, 60, 0, 20, 32],⟨areaIndex (2,5,8),true,(123773/1000000)⟩⟩, .regular ⟨.polynomial 24,[75, 63, 0, 27, 6],⟨areaIndex (4,5,8),true,(47597/500000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 81, 22, 94, 89, 82, 58],⟨areaIndex (0,5,8),true,(137743/1000000)⟩⟩, .regular ⟨.polynomial 26,[80, 66, 3, 71, 78, 29, 35],⟨areaIndex (2,4,7),true,(32011/250000)⟩⟩,
   .regular ⟨.polynomial 14,[91, 1, 24],⟨areaIndex (0,3,5),true,(100269/250000)⟩⟩, .regular ⟨.polynomial 16,[81, 1, 73],⟨areaIndex (2,3,4),true,(78511/250000)⟩⟩,
   .regular ⟨.polynomial 19,[8],⟨areaIndex (1,2,5),true,(437773/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(171489/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(171489/250000)⟩, ⟨areaIndex (1,2,5),true,(437773/1000000)⟩, ⟨areaIndex (2,3,4),true,(78511/250000)⟩,
   ⟨areaIndex (0,3,5),true,(100269/250000)⟩, ⟨areaIndex (2,4,7),true,(32011/250000)⟩, ⟨areaIndex (0,5,8),true,(137743/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(47597/500000)⟩, ⟨areaIndex (2,5,8),true,(123773/1000000)⟩, ⟨areaIndex (2,5,9),true,(78299/500000)⟩,
   ⟨areaIndex (5,7,9),true,(30757/100000)⟩, ⟨areaIndex (1,2,3),true,(437773/1000000)⟩, ⟨areaIndex (1,2,7),true,(251773/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[65, 84, 89, 11, 1, 38],⟨areaIndex (2,5,7),false,(2421/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[1, 7, 8, 82, 79, 72, 10],⟨areaIndex (7,8,9),true,(12209/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[42, 11, 75, 56, 12, 3, 93],⟨areaIndex (1,2,7),true,(268453/1000000)⟩⟩, .regular ⟨.polynomial 0,[0, 92, 87],⟨areaIndex (1,2,3),true,(454453/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[78, 77, 2],⟨areaIndex (3,8,9),true,(30809/100000)⟩⟩, .regular ⟨.polynomial 23,[75, 73, 3],⟨areaIndex (5,7,9),true,(30809/100000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 89, 97, 91, 71],⟨areaIndex (2,5,9),true,(160613/1000000)⟩⟩, .regular ⟨.polynomial 7,[92, 75, 0, 35, 47],⟨areaIndex (2,5,8),true,(124641/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[90, 78, 0, 42, 7],⟨areaIndex (4,5,8),true,(1501/15625)⟩⟩, .regular ⟨.polynomial 11,[12, 96, 37, 109, 104, 97, 73],⟨areaIndex (0,5,8),true,(34457/250000)⟩⟩,
   .regular ⟨.polynomial 26,[95, 81, 3, 86, 93, 44, 50],⟨areaIndex (2,4,7),true,(64259/500000)⟩⟩, .regular ⟨.polynomial 14,[106, 1, 39],⟨areaIndex (0,3,5),true,(401161/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(401161/1000000)⟩, ⟨areaIndex (2,4,7),true,(64259/500000)⟩, ⟨areaIndex (0,5,8),true,(34457/250000)⟩,
   ⟨areaIndex (4,5,8),true,(1501/15625)⟩, ⟨areaIndex (2,5,8),true,(124641/1000000)⟩, ⟨areaIndex (2,5,9),true,(160613/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(30809/100000)⟩, ⟨areaIndex (3,8,9),true,(30809/100000)⟩, ⟨areaIndex (1,2,3),true,(454453/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(268453/1000000)⟩, ⟨areaIndex (7,8,9),true,(12209/100000)⟩, ⟨areaIndex (2,5,7),false,(2421/4000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[96, 1, 88],⟨areaIndex (2,3,4),true,(157259/500000)⟩⟩, .regular ⟨.polynomial 19,[9],⟨areaIndex (1,2,5),true,(454453/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(342741/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[80, 99, 104, 12, 1, 53],⟨areaIndex (2,5,7),false,(120603/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[1, 7, 8, 97, 94, 87, 10],⟨areaIndex (7,8,9),true,(122181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[57, 11, 90, 71, 13, 3, 108],⟨areaIndex (1,2,7),true,(13859/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[58, 86, 13, 46, 14, 4, 109],⟨areaIndex (1,2,8),true,(13859/50000)⟩⟩, .regular ⟨.polynomial 0,[1, 108, 103],⟨areaIndex (1,2,3),true,(23159/50000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 107, 101],⟨areaIndex (1,2,4),true,(23159/50000)⟩⟩, .regular ⟨.polynomial 27,[95, 94, 4],⟨areaIndex (3,8,9),true,(308181/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[92, 90, 5],⟨areaIndex (5,7,9),true,(308181/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 106, 114, 108, 88],⟨areaIndex (2,5,9),true,(5089/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(5089/31250)⟩, ⟨areaIndex (5,7,9),true,(308181/1000000)⟩, ⟨areaIndex (3,8,9),true,(308181/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(23159/50000)⟩, ⟨areaIndex (1,2,3),true,(23159/50000)⟩, ⟨areaIndex (1,2,8),true,(13859/50000)⟩,
   ⟨areaIndex (1,2,7),true,(13859/50000)⟩, ⟨areaIndex (7,8,9),true,(122181/1000000)⟩, ⟨areaIndex (2,5,7),false,(120603/200000)⟩,
   ⟨areaIndex (2,4,5),false,(342741/500000)⟩, ⟨areaIndex (1,2,5),true,(454453/1000000)⟩, ⟨areaIndex (2,3,4),true,(157259/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[3, 102, 115, 13, 83],⟨areaIndex (2,4,9),true,(54161/500000)⟩⟩, .regular ⟨.polynomial 30,[11, 100, 115, 1, 63],⟨areaIndex (1,5,9),true,(121081/250000)⟩⟩,
   .regular ⟨.polynomial 7,[111, 94, 2, 54, 66],⟨areaIndex (2,5,8),true,(1001/8000)⟩⟩, .regular ⟨.polynomial 24,[109, 97, 0, 61, 11],⟨areaIndex (4,5,8),true,(48277/500000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 115, 56, 128, 123, 116, 92],⟨areaIndex (0,5,8),true,(1723/12500)⟩⟩, .regular ⟨.polynomial 12,[100, 114, 107, 106, 4, 83, 69],⟨areaIndex (2,4,7),true,(128933/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[114, 0, 106],⟨areaIndex (2,3,4),true,(314933/1000000)⟩⟩, .regular ⟨.polynomial 19,[11],⟨areaIndex (1,2,5),true,(23159/50000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(685067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[98, 117, 122, 15, 1, 71],⟨areaIndex (2,5,7),false,(120369/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[99, 118, 123, 16, 8, 10, 74],⟨areaIndex (5,7,9),false,(489451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[2, 7, 8, 116, 113, 106, 12],⟨areaIndex (7,8,9),true,(122211/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(122211/1000000)⟩, ⟨areaIndex (5,7,9),false,(489451/1000000)⟩, ⟨areaIndex (2,5,7),false,(120369/200000)⟩,
   ⟨areaIndex (2,4,5),false,(685067/1000000)⟩, ⟨areaIndex (1,2,5),true,(23159/50000)⟩, ⟨areaIndex (2,3,4),true,(314933/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(128933/1000000)⟩, ⟨areaIndex (0,5,8),true,(1723/12500)⟩, ⟨areaIndex (4,5,8),true,(48277/500000)⟩,
   ⟨areaIndex (2,5,8),true,(1001/8000)⟩, ⟨areaIndex (1,5,9),true,(121081/250000)⟩, ⟨areaIndex (2,4,9),true,(54161/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[76, 13, 109, 90, 16, 4, 127],⟨areaIndex (1,2,7),true,(28167/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[77, 105, 15, 65, 17, 5, 128],⟨areaIndex (1,2,8),true,(28167/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 2, 106, 108, 92, 113],⟨areaIndex (3,5,8),true,(10663/62500)⟩⟩, .regular ⟨.polynomial 22,[134, 10, 0],⟨areaIndex (0,3,5),true,(50181/125000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 129, 124],⟨areaIndex (1,2,3),true,(46767/100000)⟩⟩, .regular ⟨.polynomial 28,[3, 128, 122],⟨areaIndex (1,2,4),true,(46767/100000)⟩⟩,
   .regular ⟨.polynomial 27,[116, 115, 6],⟨areaIndex (3,8,9),true,(308211/1000000)⟩⟩, .regular ⟨.polynomial 23,[113, 111, 7],⟨areaIndex (5,7,9),true,(308211/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 127, 135, 129, 109],⟨areaIndex (2,5,9),true,(164017/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 123, 136, 15, 104],⟨areaIndex (2,4,9),true,(5461/50000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 121, 136, 1, 84],⟨areaIndex (1,5,9),true,(245991/500000)⟩⟩, .regular ⟨.polynomial 7,[132, 115, 2, 8, 87],⟨areaIndex (2,5,8),true,(25087/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(25087/200000)⟩, ⟨areaIndex (1,5,9),true,(245991/500000)⟩, ⟨areaIndex (2,4,9),true,(5461/50000)⟩,
   ⟨areaIndex (2,5,9),true,(164017/1000000)⟩, ⟨areaIndex (5,7,9),true,(308211/1000000)⟩, ⟨areaIndex (3,8,9),true,(308211/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(46767/100000)⟩, ⟨areaIndex (1,2,3),true,(46767/100000)⟩, ⟨areaIndex (0,3,5),true,(50181/125000)⟩,
   ⟨areaIndex (3,5,8),true,(10663/62500)⟩, ⟨areaIndex (1,2,8),true,(28167/100000)⟩, ⟨areaIndex (1,2,7),true,(28167/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 24,[130, 118, 0, 82, 14],⟨areaIndex (4,5,8),true,(96827/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 136, 10, 149, 144, 137, 113],⟨areaIndex (0,5,8),true,(68969/500000)⟩⟩,
   .regular ⟨.polynomial 12,[121, 135, 128, 127, 4, 104, 90],⟨areaIndex (2,4,7),true,(25833/200000)⟩⟩, .regular ⟨.polynomial 16,[135, 0, 127],⟨areaIndex (2,3,4),true,(63033/200000)⟩⟩,
   .regular ⟨.polynomial 19,[11],⟨areaIndex (1,2,5),true,(46767/100000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(136967/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[119, 138, 143, 17, 1, 92],⟨areaIndex (2,5,7),false,(150311/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[120, 139, 144, 18, 8, 10, 95],⟨areaIndex (5,7,9),false,(122067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[2, 7, 8, 137, 134, 127, 12],⟨areaIndex (7,8,9),true,(4889/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[97, 13, 130, 111, 16, 4, 148],⟨areaIndex (1,2,7),true,(70993/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[98, 126, 15, 19, 17, 5, 149],⟨areaIndex (1,2,8),true,(70993/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 2, 127, 129, 113, 134],⟨areaIndex (3,5,8),true,(171021/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(171021/1000000)⟩, ⟨areaIndex (1,2,8),true,(70993/250000)⟩, ⟨areaIndex (1,2,7),true,(70993/250000)⟩,
   ⟨areaIndex (7,8,9),true,(4889/40000)⟩, ⟨areaIndex (5,7,9),false,(122067/250000)⟩, ⟨areaIndex (2,5,7),false,(150311/250000)⟩,
   ⟨areaIndex (2,4,5),false,(136967/200000)⟩, ⟨areaIndex (1,2,5),true,(46767/100000)⟩, ⟨areaIndex (2,3,4),true,(63033/200000)⟩,
   ⟨areaIndex (2,4,7),true,(25833/200000)⟩, ⟨areaIndex (0,5,8),true,(68969/500000)⟩, ⟨areaIndex (4,5,8),true,(96827/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[155, 10, 0],⟨areaIndex (0,3,5),true,(401959/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 150, 145],⟨areaIndex (1,2,3),true,(117493/250000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 149, 143],⟨areaIndex (1,2,4),true,(117493/250000)⟩⟩, .regular ⟨.polynomial 27,[137, 136, 6],⟨areaIndex (3,8,9),true,(12329/40000)⟩⟩,
   .regular ⟨.polynomial 23,[134, 132, 7],⟨areaIndex (5,7,9),true,(12329/40000)⟩⟩, .regular ⟨.polynomial 2,[12, 148, 156, 150, 130],⟨areaIndex (2,5,9),true,(164619/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 144, 157, 15, 125],⟨areaIndex (2,4,9),true,(27421/250000)⟩⟩, .regular ⟨.polynomial 30,[14, 142, 157, 1, 105],⟨areaIndex (1,5,9),true,(247961/500000)⟩⟩,
   .regular ⟨.polynomial 7,[153, 136, 2, 8, 108],⟨areaIndex (2,5,8),true,(31413/250000)⟩⟩, .regular ⟨.polynomial 24,[151, 139, 0, 103, 14],⟨areaIndex (4,5,8),true,(12123/125000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 157, 10, 170, 165, 158, 134],⟨areaIndex (0,5,8),true,(8631/62500)⟩⟩, .regular ⟨.polynomial 12,[142, 156, 149, 148, 4, 125, 111],⟨areaIndex (2,4,7),true,(25857/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(25857/200000)⟩, ⟨areaIndex (0,5,8),true,(8631/62500)⟩, ⟨areaIndex (4,5,8),true,(12123/125000)⟩,
   ⟨areaIndex (2,5,8),true,(31413/250000)⟩, ⟨areaIndex (1,5,9),true,(247961/500000)⟩, ⟨areaIndex (2,4,9),true,(27421/250000)⟩,
   ⟨areaIndex (2,5,9),true,(164619/1000000)⟩, ⟨areaIndex (5,7,9),true,(12329/40000)⟩, ⟨areaIndex (3,8,9),true,(12329/40000)⟩,
   ⟨areaIndex (1,2,4),true,(117493/250000)⟩, ⟨areaIndex (1,2,3),true,(117493/250000)⟩, ⟨areaIndex (0,3,5),true,(401959/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 16,[156, 0, 148],⟨areaIndex (2,3,4),true,(63057/200000)⟩⟩, .regular ⟨.polynomial 19,[11],⟨areaIndex (1,2,5),true,(117493/250000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(136943/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[140, 159, 164, 17, 1, 113],⟨areaIndex (2,5,7),false,(120187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[141, 160, 165, 18, 8, 10, 116],⟨areaIndex (5,7,9),false,(487659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[2, 7, 8, 158, 155, 148, 12],⟨areaIndex (7,8,9),true,(15279/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[118, 13, 151, 132, 16, 4, 169],⟨areaIndex (1,2,7),true,(8911/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[119, 147, 15, 19, 17, 5, 170],⟨areaIndex (1,2,8),true,(8911/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 2, 148, 150, 134, 155],⟨areaIndex (3,5,8),true,(34247/200000)⟩⟩, .regular ⟨.polynomial 22,[176, 10, 0],⟨areaIndex (0,3,5),true,(402331/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 171, 166],⟨areaIndex (1,2,3),true,(29447/62500)⟩⟩, .regular ⟨.polynomial 28,[3, 170, 164],⟨areaIndex (1,2,4),true,(29447/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(29447/62500)⟩, ⟨areaIndex (1,2,3),true,(29447/62500)⟩, ⟨areaIndex (0,3,5),true,(402331/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(34247/200000)⟩, ⟨areaIndex (1,2,8),true,(8911/31250)⟩, ⟨areaIndex (1,2,7),true,(8911/31250)⟩,
   ⟨areaIndex (7,8,9),true,(15279/125000)⟩, ⟨areaIndex (5,7,9),false,(487659/1000000)⟩, ⟨areaIndex (2,5,7),false,(120187/200000)⟩,
   ⟨areaIndex (2,4,5),false,(136943/200000)⟩, ⟨areaIndex (1,2,5),true,(117493/250000)⟩, ⟨areaIndex (2,3,4),true,(63057/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[158, 157, 6],⟨areaIndex (3,8,9),true,(38529/125000)⟩⟩, .regular ⟨.polynomial 23,[155, 153, 7],⟨areaIndex (5,7,9),true,(38529/125000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 169, 177, 171, 151],⟨areaIndex (2,5,9),true,(164927/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 165, 178, 15, 146],⟨areaIndex (2,4,9),true,(54961/500000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 163, 178, 1, 126],⟨areaIndex (1,5,9),true,(248971/500000)⟩⟩, .regular ⟨.polynomial 7,[174, 157, 2, 8, 129],⟨areaIndex (2,5,8),true,(31441/250000)⟩⟩,
   .regular ⟨.polynomial 24,[172, 160, 0, 124, 14],⟨areaIndex (4,5,8),true,(19413/200000)⟩⟩, .regular ⟨.polynomial 11,[9, 178, 10, 191, 186, 179, 155],⟨areaIndex (0,5,8),true,(138193/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[163, 177, 170, 169, 4, 146, 132],⟨areaIndex (2,4,7),true,(129347/1000000)⟩⟩, .regular ⟨.polynomial 16,[177, 0, 169],⟨areaIndex (2,3,4),true,(315347/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[11],⟨areaIndex (1,2,5),true,(29447/62500)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(684653/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(684653/1000000)⟩, ⟨areaIndex (1,2,5),true,(29447/62500)⟩, ⟨areaIndex (2,3,4),true,(315347/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(129347/1000000)⟩, ⟨areaIndex (0,5,8),true,(138193/1000000)⟩, ⟨areaIndex (4,5,8),true,(19413/200000)⟩,
   ⟨areaIndex (2,5,8),true,(31441/250000)⟩, ⟨areaIndex (1,5,9),true,(248971/500000)⟩, ⟨areaIndex (2,4,9),true,(54961/500000)⟩,
   ⟨areaIndex (2,5,9),true,(164927/1000000)⟩, ⟨areaIndex (5,7,9),true,(38529/125000)⟩, ⟨areaIndex (3,8,9),true,(38529/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[161, 180, 185, 17, 1, 134],⟨areaIndex (2,5,7),false,(600777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[162, 181, 186, 18, 8, 10, 137],⟨areaIndex (5,7,9),false,(487347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[2, 7, 8, 179, 176, 169, 12],⟨areaIndex (7,8,9),true,(30559/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[139, 13, 172, 153, 16, 4, 190],⟨areaIndex (1,2,7),true,(285757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[140, 168, 15, 19, 17, 5, 191],⟨areaIndex (1,2,8),true,(285757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 2, 169, 171, 155, 176],⟨areaIndex (3,5,8),true,(10709/62500)⟩⟩,
   .regular ⟨.polynomial 22,[197, 10, 0],⟨areaIndex (0,3,5),true,(402537/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 192, 187],⟨areaIndex (1,2,3),true,(471757/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 191, 185],⟨areaIndex (1,2,4),true,(471757/1000000)⟩⟩, .regular ⟨.polynomial 27,[179, 178, 6],⟨areaIndex (3,8,9),true,(77059/250000)⟩⟩,
   .regular ⟨.polynomial 23,[176, 174, 7],⟨areaIndex (5,7,9),true,(77059/250000)⟩⟩, .regular ⟨.polynomial 2,[12, 190, 198, 192, 172],⟨areaIndex (2,5,9),true,(33017/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(33017/200000)⟩, ⟨areaIndex (5,7,9),true,(77059/250000)⟩, ⟨areaIndex (3,8,9),true,(77059/250000)⟩,
   ⟨areaIndex (1,2,4),true,(471757/1000000)⟩, ⟨areaIndex (1,2,3),true,(471757/1000000)⟩, ⟨areaIndex (0,3,5),true,(402537/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(10709/62500)⟩, ⟨areaIndex (1,2,8),true,(285757/1000000)⟩, ⟨areaIndex (1,2,7),true,(285757/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(30559/250000)⟩, ⟨areaIndex (5,7,9),false,(487347/1000000)⟩, ⟨areaIndex (2,5,7),false,(600777/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 29,[3, 186, 199, 15, 167],⟨areaIndex (2,4,9),true,(27511/250000)⟩⟩, .regular ⟨.polynomial 30,[14, 184, 199, 1, 147],⟨areaIndex (1,5,9),true,(498977/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[195, 178, 2, 8, 150],⟨areaIndex (2,5,8),true,(125821/1000000)⟩⟩, .regular ⟨.polynomial 24,[193, 181, 0, 145, 14],⟨areaIndex (4,5,8),true,(48553/500000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 199, 10, 212, 207, 200, 176],⟨areaIndex (0,5,8),true,(34561/250000)⟩⟩, .regular ⟨.polynomial 12,[184, 198, 191, 190, 4, 167, 153],⟨areaIndex (2,4,7),true,(129379/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[198, 0, 190],⟨areaIndex (2,3,4),true,(315379/1000000)⟩⟩, .regular ⟨.polynomial 19,[11],⟨areaIndex (1,2,5),true,(471757/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(684621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[182, 201, 206, 17, 1, 155],⟨areaIndex (2,5,7),false,(75087/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[183, 202, 207, 18, 8, 10, 158],⟨areaIndex (5,7,9),false,(121797/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[2, 7, 8, 200, 197, 190, 12],⟨areaIndex (7,8,9),true,(122237/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(122237/1000000)⟩, ⟨areaIndex (5,7,9),false,(121797/250000)⟩, ⟨areaIndex (2,5,7),false,(75087/125000)⟩,
   ⟨areaIndex (2,4,5),false,(684621/1000000)⟩, ⟨areaIndex (1,2,5),true,(471757/1000000)⟩, ⟨areaIndex (2,3,4),true,(315379/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(129379/1000000)⟩, ⟨areaIndex (0,5,8),true,(34561/250000)⟩, ⟨areaIndex (4,5,8),true,(48553/500000)⟩,
   ⟨areaIndex (2,5,8),true,(125821/1000000)⟩, ⟨areaIndex (1,5,9),true,(498977/1000000)⟩, ⟨areaIndex (2,4,9),true,(27511/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[160, 13, 193, 174, 16, 4, 211],⟨areaIndex (1,2,7),true,(286067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[161, 189, 15, 19, 17, 5, 212],⟨areaIndex (1,2,8),true,(286067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 2, 190, 192, 176, 197],⟨areaIndex (3,5,8),true,(857/5000)⟩⟩, .regular ⟨.polynomial 22,[218, 10, 0],⟨areaIndex (0,3,5),true,(100661/250000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 211, 205],⟨areaIndex (1,2,4),true,(472067/1000000)⟩⟩, .regular ⟨.polynomial 23,[195, 193, 5],⟨areaIndex (5,7,9),true,(308237/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 209, 217, 211, 191],⟨areaIndex (2,5,9),true,(165167/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 205, 218, 13, 186],⟨areaIndex (2,4,9),true,(110107/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 203, 218, 1, 166],⟨areaIndex (1,5,9),true,(499509/1000000)⟩⟩, .regular ⟨.polynomial 31,[219, 197, 0, 6, 169],⟨areaIndex (1,5,8),true,(99327/500000)⟩⟩,
   .regular ⟨.polynomial 7,[215, 198, 3, 7, 170],⟨areaIndex (2,5,8),true,(125851/1000000)⟩⟩, .regular ⟨.polynomial 24,[213, 201, 0, 165, 13],⟨areaIndex (4,5,8),true,(12141/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(12141/125000)⟩, ⟨areaIndex (2,5,8),true,(125851/1000000)⟩, ⟨areaIndex (1,5,8),true,(99327/500000)⟩,
   ⟨areaIndex (1,5,9),true,(499509/1000000)⟩, ⟨areaIndex (2,4,9),true,(110107/1000000)⟩, ⟨areaIndex (2,5,9),true,(165167/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(308237/1000000)⟩, ⟨areaIndex (1,2,4),true,(472067/1000000)⟩, ⟨areaIndex (0,3,5),true,(100661/250000)⟩,
   ⟨areaIndex (3,5,8),true,(857/5000)⟩, ⟨areaIndex (1,2,8),true,(286067/1000000)⟩, ⟨areaIndex (1,2,7),true,(286067/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 11,[8, 219, 9, 232, 227, 220, 196],⟨areaIndex (0,5,8),true,(138271/1000000)⟩⟩, .regular ⟨.polynomial 12,[204, 218, 211, 210, 5, 187, 173],⟨areaIndex (2,4,7),true,(25879/200000)⟩⟩,
   .regular ⟨.polynomial 14,[229, 1, 11],⟨areaIndex (0,3,5),true,(402671/1000000)⟩⟩, .regular ⟨.polynomial 16,[219, 1, 211],⟨areaIndex (2,3,4),true,(63079/200000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (2,4,5),false,(136921/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[202, 221, 226, 16, 8, 10, 177],⟨areaIndex (5,7,9),false,(97421/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[1, 6, 7, 219, 216, 209, 12],⟨areaIndex (7,8,9),true,(61119/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[1, 0, 207, 209, 193, 214],⟨areaIndex (3,5,8),true,(17143/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(17143/100000)⟩, ⟨areaIndex (7,8,9),true,(61119/500000)⟩, ⟨areaIndex (5,7,9),false,(97421/200000)⟩,
   ⟨areaIndex (2,4,5),false,(136921/200000)⟩, ⟨areaIndex (2,3,4),true,(63079/200000)⟩, ⟨areaIndex (0,3,5),true,(402671/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(25879/200000)⟩, ⟨areaIndex (0,5,8),true,(138271/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(402671/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(99327/500000)⟩, ⟨areaIndex (3,5,8),true,(17143/100000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhStage0
