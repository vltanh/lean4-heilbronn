module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(287923/1000000)), ((21139/200000),(279287/500000)), ((214349/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((28237/200000),(5029/8000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184787/500000),(907/1000)), ((161147/500000),(165087/200000)), ((157961/1000000),(645551/1000000)), ((111471/250000),(42051/50000)), ((71/100),(1)), ((119863/1000000),(287831/500000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(89005106213/100000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(17590848043/20000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(83833183913/100000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(13457899787/100000000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(61700333799/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(10994893787/100000000000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (89005106213/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (17590848043/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (83833183913/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (13457899787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (61700333799/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (10994893787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 1 2 4 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 4 3 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 0 3 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 5 7 0 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,5,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,5,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (1,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,5,7) 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,2,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,3,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 4 0 2 3 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 4 1 3 7 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 8 0 1 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (0,2,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 1 4 3 5 7 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 4 0 3 7 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 8 0 3 4 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,4,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 33, 14],⟨areaIndex (0,4,7),false,(163083/250000)⟩⟩, .regular ⟨.polynomial 1,[5, 30, 14],⟨areaIndex (0,3,8),false,(163083/250000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 35, 14],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[30, 27, 29, 28, 3],⟨areaIndex (1,2,3),true,(101667/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 18, 37, 29, 8],⟨areaIndex (1,3,7),true,(93757/1000000)⟩⟩, .regular ⟨.polynomial 5,[40, 16, 37, 20, 8],⟨areaIndex (3,4,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 16, 39, 0, 4],⟨areaIndex (3,4,7),true,(113597/1000000)⟩⟩, .regular ⟨.polynomial 7,[41, 17, 40, 18, 5],⟨areaIndex (3,5,7),true,(112199/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 40, 25, 47, 30, 44, 12],⟨areaIndex (1,2,8),true,(136999/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 38, 14, 44, 19, 40, 8],⟨areaIndex (3,5,8),true,(64097/500000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 32, 0, 48, 42, 33, 12],⟨areaIndex (0,5,8),true,(2064/15625)⟩⟩, .regular ⟨.polynomial 11,[46, 16, 40, 3, 43, 19, 8],⟨areaIndex (3,4,8),true,(72697/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(72697/500000)⟩, ⟨areaIndex (0,5,8),true,(2064/15625)⟩, ⟨areaIndex (3,5,8),true,(64097/500000)⟩,
   ⟨areaIndex (1,2,8),true,(136999/1000000)⟩, ⟨areaIndex (3,5,7),true,(112199/1000000)⟩, ⟨areaIndex (3,4,7),true,(113597/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25703/250000)⟩, ⟨areaIndex (1,3,7),true,(93757/1000000)⟩, ⟨areaIndex (1,2,3),true,(101667/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(694137/1000000)⟩, ⟨areaIndex (0,3,8),false,(163083/250000)⟩, ⟨areaIndex (0,4,7),false,(163083/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[16, 41, 0],⟨areaIndex (0,3,8),false,(299969/500000)⟩⟩, .regular ⟨.polynomial 13,[16, 46, 5],⟨areaIndex (0,5,7),false,(337469/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 42, 19],⟨areaIndex (0,5,7),true,(19881/62500)⟩⟩, .regular ⟨.polynomial 15,[6, 37, 32],⟨areaIndex (1,2,4),true,(322999/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 38, 4],⟨areaIndex (1,3,8),false,(641149/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 38, 27],⟨areaIndex (1,3,8),true,(279757/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [28, 2] ⟨areaIndex (1,3,9),true,(104141/1000000)⟩,
   .regular ⟨.polynomial 20,[39],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[25, 14, 51, 54, 60, 46],⟨areaIndex (1,3,7),true,(97471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[26, 10, 51, 54, 62, 18, 6],⟨areaIndex (1,2,8),true,(85253/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[26, 15, 8, 56, 59, 43],⟨areaIndex (2,3,7),true,(104793/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(104793/1000000)⟩, ⟨areaIndex (1,2,8),true,(85253/500000)⟩, ⟨areaIndex (1,3,7),true,(97471/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (1,3,9),true,(104141/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (1,3,8),true,(279757/1000000)⟩, ⟨areaIndex (1,3,8),false,(641149/1000000)⟩, ⟨areaIndex (1,2,4),true,(322999/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(19881/62500)⟩, ⟨areaIndex (0,5,7),false,(337469/500000)⟩, ⟨areaIndex (0,3,8),false,(299969/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[11, 34, 52, 57, 59, 12],⟨areaIndex (3,4,7),true,(130119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[11, 30, 53, 14, 60, 40, 0],⟨areaIndex (3,4,8),true,(45769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[28, 0, 48, 8, 65, 30],⟨areaIndex (0,3,8),false,(33983/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[29, 1, 49, 9, 65, 62],⟨areaIndex (0,4,8),true,(96267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[30, 2, 50, 10, 65, 62, 59],⟨areaIndex (0,5,8),true,(156547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[31, 3, 51, 11, 31],⟨areaIndex (1,3,8),false,(603467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,3,4, false⟩,[0, 40, 51, 8, 55, 4],⟨areaIndex (3,4,7),true,(68261/500000)⟩⟩, .regular ⟨.polynomial 0,[35, 64, 0],⟨areaIndex (0,4,7),false,(60881/100000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 60, 37],⟨areaIndex (0,5,7),true,(342547/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 55, 50],⟨areaIndex (1,2,4),true,(178253/500000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 55, 44],⟨areaIndex (1,3,8),true,(283471/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 51, 45],⟨areaIndex (2,3,8),true,(290793/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(290793/1000000)⟩, ⟨areaIndex (1,3,8),true,(283471/1000000)⟩, ⟨areaIndex (1,2,4),true,(178253/500000)⟩,
   ⟨areaIndex (0,5,7),true,(342547/1000000)⟩, ⟨areaIndex (0,4,7),false,(60881/100000)⟩, ⟨areaIndex (3,4,7),true,(68261/500000)⟩,
   ⟨areaIndex (1,3,8),false,(603467/1000000)⟩, ⟨areaIndex (0,5,8),true,(156547/1000000)⟩, ⟨areaIndex (0,4,8),true,(96267/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(33983/62500)⟩, ⟨areaIndex (3,4,8),true,(45769/250000)⟩, ⟨areaIndex (3,4,7),true,(130119/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 3,[2, 16, 62, 61, 36],⟨areaIndex (1,2,3),true,(28557/250000)⟩⟩, .regular ⟨.polynomial 4,[76, 6, 70, 62, 41],⟨areaIndex (1,3,7),true,(25401/250000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 48, 71, 12, 11],⟨areaIndex (3,4,7),true,(2344/15625)⟩⟩, .regular ⟨.polynomial 7,[73, 49, 72, 29, 12],⟨areaIndex (3,5,7),true,(140629/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 12, 45, 75, 50, 71, 8],⟨areaIndex (3,5,8),true,(17807/125000)⟩⟩, .regular ⟨.polynomial 25,[77, 63, 5, 79, 73, 7, 43],⟨areaIndex (0,2,8),true,(87767/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 59, 52, 8, 7, 60, 21],⟨areaIndex (1,7,8),true,(47827/500000)⟩⟩, .regular ⟨.polynomial 27,[82, 50, 77, 65, 80, 17, 44],⟨areaIndex (0,4,8),true,(3863/40000)⟩⟩,
   .regular ⟨.polynomial 13,[47, 77, 4],⟨areaIndex (0,5,7),false,(161627/250000)⟩⟩, .regular ⟨.polynomial 28,[1, 73, 51],⟨areaIndex (0,4,7),true,(11303/40000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 3, 56],⟨areaIndex (1,3,8),true,(145129/500000)⟩⟩, .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [56, 17] ⟨areaIndex (1,3,9),true,(57209/500000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(57209/500000)⟩, ⟨areaIndex (1,3,8),true,(145129/500000)⟩, ⟨areaIndex (0,4,7),true,(11303/40000)⟩,
   ⟨areaIndex (0,5,7),false,(161627/250000)⟩, ⟨areaIndex (0,4,8),true,(3863/40000)⟩, ⟨areaIndex (1,7,8),true,(47827/500000)⟩,
   ⟨areaIndex (0,2,8),true,(87767/500000)⟩, ⟨areaIndex (3,5,8),true,(17807/125000)⟩, ⟨areaIndex (3,5,7),true,(140629/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(2344/15625)⟩, ⟨areaIndex (1,3,7),true,(25401/250000)⟩, ⟨areaIndex (1,2,3),true,(28557/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[52, 9, 2, 81, 87, 73],⟨areaIndex (1,3,7),true,(104037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[53, 10, 3, 82, 87, 51],⟨areaIndex (1,4,7),false,(302453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[54, 24, 6, 82, 90, 13, 16],⟨areaIndex (1,2,8),true,(183141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[54, 11, 18, 84, 87, 71],⟨areaIndex (2,3,7),true,(22553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[7, 57, 80, 23, 87, 67, 13],⟨areaIndex (3,4,8),true,(193259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[55, 0, 75, 6, 92, 57],⟨areaIndex (0,3,8),false,(33267/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[56, 1, 76, 7, 92, 89],⟨areaIndex (0,4,8),true,(4877/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[57, 2, 77, 8, 57],⟨areaIndex (1,3,8),false,(148321/250000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 1, 73],⟨areaIndex (0,2,4),true,(183037/500000)⟩⟩, .regular ⟨.polynomial 22,[6, 79, 74],⟨areaIndex (1,2,4),true,(369141/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 15, 68],⟨areaIndex (1,3,8),true,(292691/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 75, 69],⟨areaIndex (2,3,8),true,(59753/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(59753/200000)⟩, ⟨areaIndex (1,3,8),true,(292691/1000000)⟩, ⟨areaIndex (1,2,4),true,(369141/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(183037/500000)⟩, ⟨areaIndex (1,3,8),false,(148321/250000)⟩, ⟨areaIndex (0,4,8),true,(4877/50000)⟩,
   ⟨areaIndex (0,3,8),false,(33267/62500)⟩, ⟨areaIndex (3,4,8),true,(193259/1000000)⟩, ⟨areaIndex (2,3,7),true,(22553/200000)⟩,
   ⟨areaIndex (1,2,8),true,(183141/1000000)⟩, ⟨areaIndex (1,4,7),false,(302453/500000)⟩, ⟨areaIndex (1,3,7),true,(104037/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 3,[2, 12, 86, 85, 60],⟨areaIndex (1,2,3),true,(3749/31250)⟩⟩, .regular ⟨.polynomial 6,[96, 71, 94, 8, 7],⟨areaIndex (3,4,7),true,(9689/62500)⟩⟩,
   .regular ⟨.polynomial 7,[96, 72, 95, 21, 8],⟨areaIndex (3,5,7),true,(146147/1000000)⟩⟩, .regular ⟨.polynomial 25,[99, 85, 3, 101, 95, 5, 65],⟨areaIndex (0,2,8),true,(180539/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 86, 69, 89, 74, 87, 14],⟨areaIndex (3,5,8),true,(149857/1000000)⟩⟩, .regular ⟨.polynomial 31,[98, 82, 75, 8, 97, 83, 44],⟨areaIndex (0,7,8),true,(47601/500000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 83, 76, 8, 7, 84, 45],⟨areaIndex (1,7,8),true,(98787/1000000)⟩⟩, .regular ⟨.polynomial 32,[102, 72, 82, 1, 98, 77, 70],⟨areaIndex (4,7,8),true,(46609/500000)⟩⟩,
   .regular ⟨.polynomial 13,[71, 101, 5],⟨areaIndex (0,5,7),false,(64099/100000)⟩⟩, .regular ⟨.polynomial 33,[102, 3, 79],⟨areaIndex (0,3,8),true,(140601/500000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 4, 2],⟨areaIndex (0,4,7),true,(7149/25000)⟩⟩, .regular ⟨.polynomial 14,[42, 5, 76],⟨areaIndex (0,5,7),true,(344749/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(344749/1000000)⟩, ⟨areaIndex (0,4,7),true,(7149/25000)⟩, ⟨areaIndex (0,3,8),true,(140601/500000)⟩,
   ⟨areaIndex (0,5,7),false,(64099/100000)⟩, ⟨areaIndex (4,7,8),true,(46609/500000)⟩, ⟨areaIndex (1,7,8),true,(98787/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(47601/500000)⟩, ⟨areaIndex (3,5,8),true,(149857/1000000)⟩, ⟨areaIndex (0,2,8),true,(180539/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(146147/1000000)⟩, ⟨areaIndex (3,4,7),true,(9689/62500)⟩, ⟨areaIndex (1,2,3),true,(3749/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[23, 5, 82],⟨areaIndex (1,3,8),true,(18489/62500)⟩⟩, .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [82, 17] ⟨areaIndex (1,3,9),true,(23439/200000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[78, 12, 3, 107, 113, 99],⟨areaIndex (1,3,7),true,(5247/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[79, 13, 4, 108, 113, 77],⟨areaIndex (1,4,7),false,(119799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[80, 23, 21, 6, 116, 15, 18],⟨areaIndex (1,2,8),true,(188763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[80, 14, 5, 110, 113, 97],⟨areaIndex (2,3,7),true,(114313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[9, 83, 12, 49, 113, 93, 16],⟨areaIndex (3,4,8),true,(39069/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[81, 0, 101, 6, 118, 83],⟨areaIndex (0,3,8),false,(21197/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[82, 1, 102, 7, 118, 115],⟨areaIndex (0,4,8),true,(489/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[83, 2, 103, 8, 83],⟨areaIndex (1,3,8),false,(295599/500000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 1, 99],⟨areaIndex (0,2,4),true,(371339/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 105, 100],⟨areaIndex (1,2,4),true,(374763/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(374763/1000000)⟩, ⟨areaIndex (0,2,4),true,(371339/1000000)⟩, ⟨areaIndex (1,3,8),false,(295599/500000)⟩,
   ⟨areaIndex (0,4,8),true,(489/5000)⟩, ⟨areaIndex (0,3,8),false,(21197/40000)⟩, ⟨areaIndex (3,4,8),true,(39069/200000)⟩,
   ⟨areaIndex (2,3,7),true,(114313/1000000)⟩, ⟨areaIndex (1,2,8),true,(188763/1000000)⟩, ⟨areaIndex (1,4,7),false,(119799/200000)⟩,
   ⟨areaIndex (1,3,7),true,(5247/50000)⟩, ⟨areaIndex (1,3,9),true,(23439/200000)⟩, ⟨areaIndex (1,3,8),true,(18489/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[9, 17, 94],⟨areaIndex (1,3,8),true,(296727/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 101, 95],⟨areaIndex (2,3,8),true,(300313/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 12, 112, 111, 86],⟨areaIndex (1,2,3),true,(6093/50000)⟩⟩, .regular ⟨.polynomial 6,[122, 97, 120, 8, 7],⟨areaIndex (3,4,7),true,(39019/250000)⟩⟩,
   .regular ⟨.polynomial 7,[122, 98, 121, 23, 8],⟨areaIndex (3,5,7),true,(148093/1000000)⟩⟩, .regular ⟨.polynomial 25,[125, 111, 3, 127, 19, 5, 91],⟨areaIndex (0,2,8),true,(91727/500000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 112, 95, 115, 100, 113, 14],⟨areaIndex (3,5,8),true,(75819/500000)⟩⟩, .regular ⟨.polynomial 31,[124, 108, 101, 8, 21, 109, 70],⟨areaIndex (0,7,8),true,(19233/200000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 109, 102, 8, 7, 110, 71],⟨areaIndex (1,7,8),true,(100149/1000000)⟩⟩, .regular ⟨.polynomial 32,[128, 98, 108, 1, 124, 103, 96],⟨areaIndex (4,7,8),true,(93319/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[97, 127, 5],⟨areaIndex (0,5,7),false,(159761/250000)⟩⟩, .regular ⟨.polynomial 33,[128, 3, 105],⟨areaIndex (0,3,8),true,(56433/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(56433/200000)⟩, ⟨areaIndex (0,5,7),false,(159761/250000)⟩, ⟨areaIndex (4,7,8),true,(93319/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(100149/1000000)⟩, ⟨areaIndex (0,7,8),true,(19233/200000)⟩, ⟨areaIndex (3,5,8),true,(75819/500000)⟩,
   ⟨areaIndex (0,2,8),true,(91727/500000)⟩, ⟨areaIndex (3,5,7),true,(148093/1000000)⟩, ⟨areaIndex (3,4,7),true,(39019/250000)⟩,
   ⟨areaIndex (1,2,3),true,(6093/50000)⟩, ⟨areaIndex (2,3,8),true,(300313/1000000)⟩, ⟨areaIndex (1,3,8),true,(296727/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[15, 4, 2],⟨areaIndex (0,4,7),true,(71821/250000)⟩⟩, .regular ⟨.polynomial 14,[68, 5, 102],⟨areaIndex (0,5,7),true,(21607/62500)⟩⟩,
   .regular ⟨.polynomial 17,[23, 5, 108],⟨areaIndex (1,3,8),true,(298089/1000000)⟩⟩, .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [108, 17] ⟨areaIndex (1,3,9),true,(29441/250000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[104, 12, 3, 133, 139, 125],⟨areaIndex (1,3,7),true,(10513/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[105, 13, 4, 134, 139, 103],⟨areaIndex (1,4,7),false,(597753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[106, 23, 21, 6, 142, 15, 18],⟨areaIndex (1,2,8),true,(95601/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[106, 14, 5, 136, 139, 123],⟨areaIndex (2,3,7),true,(57429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[9, 109, 12, 75, 139, 119, 16],⟨areaIndex (3,4,8),true,(39183/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[107, 0, 127, 6, 144, 109],⟨areaIndex (0,3,8),false,(132321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[108, 1, 128, 7, 144, 141],⟨areaIndex (0,4,8),true,(6117/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[109, 2, 129, 8, 109],⟨areaIndex (1,3,8),false,(147657/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(147657/250000)⟩, ⟨areaIndex (0,4,8),true,(6117/62500)⟩, ⟨areaIndex (0,3,8),false,(132321/250000)⟩,
   ⟨areaIndex (3,4,8),true,(39183/200000)⟩, ⟨areaIndex (2,3,7),true,(57429/500000)⟩, ⟨areaIndex (1,2,8),true,(95601/500000)⟩,
   ⟨areaIndex (1,4,7),false,(597753/1000000)⟩, ⟨areaIndex (1,3,7),true,(10513/100000)⟩, ⟨areaIndex (1,3,9),true,(29441/250000)⟩,
   ⟨areaIndex (1,3,8),true,(298089/1000000)⟩, ⟨areaIndex (0,5,7),true,(21607/62500)⟩, ⟨areaIndex (0,4,7),true,(71821/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 29,[18, 1, 125],⟨areaIndex (0,2,4),true,(187163/500000)⟩⟩, .regular ⟨.polynomial 22,[6, 131, 126],⟨areaIndex (1,2,4),true,(188601/500000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 17, 120],⟨areaIndex (1,3,8),true,(298279/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 127, 121],⟨areaIndex (2,3,8),true,(150429/500000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 12, 138, 137, 112],⟨areaIndex (1,2,3),true,(122423/1000000)⟩⟩, .regular ⟨.polynomial 6,[148, 123, 146, 8, 7],⟨areaIndex (3,4,7),true,(78183/500000)⟩⟩,
   .regular ⟨.polynomial 7,[148, 124, 147, 23, 8],⟨areaIndex (3,5,7),true,(74293/500000)⟩⟩, .regular ⟨.polynomial 25,[151, 137, 3, 153, 19, 5, 117],⟨areaIndex (0,2,8),true,(36943/200000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 138, 121, 141, 126, 139, 14],⟨areaIndex (3,5,8),true,(152029/1000000)⟩⟩, .regular ⟨.polynomial 31,[150, 134, 127, 8, 21, 135, 96],⟨areaIndex (0,7,8),true,(48337/500000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 135, 128, 8, 7, 136, 97],⟨areaIndex (1,7,8),true,(100689/1000000)⟩⟩, .regular ⟨.polynomial 32,[154, 124, 134, 1, 150, 129, 122],⟨areaIndex (4,7,8),true,(93373/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(93373/1000000)⟩, ⟨areaIndex (1,7,8),true,(100689/1000000)⟩, ⟨areaIndex (0,7,8),true,(48337/500000)⟩,
   ⟨areaIndex (3,5,8),true,(152029/1000000)⟩, ⟨areaIndex (0,2,8),true,(36943/200000)⟩, ⟨areaIndex (3,5,7),true,(74293/500000)⟩,
   ⟨areaIndex (3,4,7),true,(78183/500000)⟩, ⟨areaIndex (1,2,3),true,(122423/1000000)⟩, ⟨areaIndex (2,3,8),true,(150429/500000)⟩,
   ⟨areaIndex (1,3,8),true,(298279/1000000)⟩, ⟨areaIndex (1,2,4),true,(188601/500000)⟩, ⟨areaIndex (0,2,4),true,(187163/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[123, 153, 5],⟨areaIndex (0,5,7),false,(638551/1000000)⟩⟩, .regular ⟨.polynomial 33,[154, 3, 131],⟨areaIndex (0,3,8),true,(141337/500000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 4, 2],⟨areaIndex (0,4,7),true,(287919/1000000)⟩⟩, .regular ⟨.polynomial 14,[94, 5, 128],⟨areaIndex (0,5,7),true,(346221/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 5, 134],⟨areaIndex (1,3,8),true,(298819/1000000)⟩⟩, .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [134, 17] ⟨areaIndex (1,3,9),true,(117919/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[130, 12, 3, 159, 165, 151],⟨areaIndex (1,3,7),true,(52591/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[131, 13, 4, 160, 165, 129],⟨areaIndex (1,4,7),false,(597411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[132, 23, 21, 6, 168, 15, 18],⟨areaIndex (1,2,8),true,(24033/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[132, 14, 5, 162, 165, 149],⟨areaIndex (2,3,7),true,(114997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[9, 135, 12, 101, 165, 145, 16],⟨areaIndex (3,4,8),true,(39213/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[133, 0, 153, 6, 170, 135],⟨areaIndex (0,3,8),false,(105823/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(105823/200000)⟩, ⟨areaIndex (3,4,8),true,(39213/200000)⟩, ⟨areaIndex (2,3,7),true,(114997/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(24033/125000)⟩, ⟨areaIndex (1,4,7),false,(597411/1000000)⟩, ⟨areaIndex (1,3,7),true,(52591/500000)⟩,
   ⟨areaIndex (1,3,9),true,(117919/1000000)⟩, ⟨areaIndex (1,3,8),true,(298819/1000000)⟩, ⟨areaIndex (0,5,7),true,(346221/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(287919/1000000)⟩, ⟨areaIndex (0,3,8),true,(141337/500000)⟩, ⟨areaIndex (0,5,7),false,(638551/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[134, 1, 154, 7, 170, 167],⟨areaIndex (0,4,8),true,(9789/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[135, 2, 155, 8, 135],⟨areaIndex (1,3,8),false,(295239/500000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 1, 151],⟨areaIndex (0,2,4),true,(75121/200000)⟩⟩, .regular ⟨.polynomial 22,[6, 157, 152],⟨areaIndex (1,2,4),true,(47283/125000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 17, 146],⟨areaIndex (1,3,8),true,(298871/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 153, 147],⟨areaIndex (2,3,8),true,(300997/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 12, 164, 163, 138],⟨areaIndex (1,2,3),true,(122629/1000000)⟩⟩, .regular ⟨.polynomial 6,[174, 149, 172, 8, 7],⟨areaIndex (3,4,7),true,(78221/500000)⟩⟩,
   .regular ⟨.polynomial 7,[174, 150, 173, 23, 8],⟨areaIndex (3,5,7),true,(74351/500000)⟩⟩, .regular ⟨.polynomial 25,[177, 163, 3, 179, 19, 5, 143],⟨areaIndex (0,2,8),true,(46323/250000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 164, 147, 167, 152, 165, 14],⟨areaIndex (3,5,8),true,(30427/200000)⟩⟩, .regular ⟨.polynomial 31,[176, 160, 153, 8, 21, 161, 122],⟨areaIndex (0,7,8),true,(19381/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(19381/200000)⟩, ⟨areaIndex (3,5,8),true,(30427/200000)⟩, ⟨areaIndex (0,2,8),true,(46323/250000)⟩,
   ⟨areaIndex (3,5,7),true,(74351/500000)⟩, ⟨areaIndex (3,4,7),true,(78221/500000)⟩, ⟨areaIndex (1,2,3),true,(122629/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(300997/1000000)⟩, ⟨areaIndex (1,3,8),true,(298871/1000000)⟩, ⟨areaIndex (1,2,4),true,(47283/125000)⟩,
   ⟨areaIndex (0,2,4),true,(75121/200000)⟩, ⟨areaIndex (1,3,8),false,(295239/500000)⟩, ⟨areaIndex (0,4,8),true,(9789/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[17, 161, 154, 8, 7, 162, 123],⟨areaIndex (1,7,8),true,(100909/1000000)⟩⟩, .regular ⟨.polynomial 32,[180, 150, 160, 1, 176, 155, 148],⟨areaIndex (4,7,8),true,(46699/500000)⟩⟩,
   .regular ⟨.polynomial 13,[149, 179, 5],⟨areaIndex (0,5,7),false,(127687/200000)⟩⟩, .regular ⟨.polynomial 33,[180, 3, 157],⟨areaIndex (0,3,8),true,(56581/200000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 4, 2],⟨areaIndex (0,4,7),true,(288193/1000000)⟩⟩, .regular ⟨.polynomial 14,[120, 5, 154],⟨areaIndex (0,5,7),true,(86613/250000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 5, 160],⟨areaIndex (1,3,8),true,(299091/1000000)⟩⟩, .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [160, 17] ⟨areaIndex (1,3,9),true,(2949/25000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[156, 12, 3, 185, 191, 177],⟨areaIndex (1,3,7),true,(26299/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[157, 13, 4, 186, 191, 155],⟨areaIndex (1,4,7),false,(597321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[158, 23, 21, 6, 194, 15, 18],⟨areaIndex (1,2,8),true,(7709/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[158, 14, 5, 188, 191, 175],⟨areaIndex (2,3,7),true,(115029/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(115029/1000000)⟩, ⟨areaIndex (1,2,8),true,(7709/40000)⟩, ⟨areaIndex (1,4,7),false,(597321/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(26299/250000)⟩, ⟨areaIndex (1,3,9),true,(2949/25000)⟩, ⟨areaIndex (1,3,8),true,(299091/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(86613/250000)⟩, ⟨areaIndex (0,4,7),true,(288193/1000000)⟩, ⟨areaIndex (0,3,8),true,(56581/200000)⟩,
   ⟨areaIndex (0,5,7),false,(127687/200000)⟩, ⟨areaIndex (4,7,8),true,(46699/500000)⟩, ⟨areaIndex (1,7,8),true,(100909/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[9, 161, 12, 127, 191, 171, 16],⟨areaIndex (3,4,8),true,(196103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[159, 0, 179, 6, 196, 161],⟨areaIndex (0,3,8),false,(529073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[160, 1, 180, 7, 196, 193],⟨areaIndex (0,4,8),true,(19579/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[161, 2, 181, 8, 161],⟨areaIndex (1,3,8),false,(14761/25000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 1, 177],⟨areaIndex (0,2,4),true,(376187/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 183, 178],⟨areaIndex (1,2,4),true,(15149/40000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 17, 172],⟨areaIndex (1,3,8),true,(59821/200000)⟩⟩, .regular ⟨.polynomial 24,[7, 179, 173],⟨areaIndex (2,3,8),true,(301029/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 12, 190, 189, 164],⟨areaIndex (1,2,3),true,(30677/250000)⟩⟩, .regular ⟨.polynomial 6,[200, 175, 198, 8, 7],⟨areaIndex (3,4,7),true,(156461/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[200, 176, 199, 23, 8],⟨areaIndex (3,5,7),true,(37183/250000)⟩⟩, .regular ⟨.polynomial 25,[203, 189, 3, 205, 19, 5, 169],⟨areaIndex (0,2,8),true,(185543/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(185543/1000000)⟩, ⟨areaIndex (3,5,7),true,(37183/250000)⟩, ⟨areaIndex (3,4,7),true,(156461/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(30677/250000)⟩, ⟨areaIndex (2,3,8),true,(301029/1000000)⟩, ⟨areaIndex (1,3,8),true,(59821/200000)⟩,
   ⟨areaIndex (1,2,4),true,(15149/40000)⟩, ⟨areaIndex (0,2,4),true,(376187/1000000)⟩, ⟨areaIndex (1,3,8),false,(14761/25000)⟩,
   ⟨areaIndex (0,4,8),true,(19579/200000)⟩, ⟨areaIndex (0,3,8),false,(529073/1000000)⟩, ⟨areaIndex (3,4,8),true,(196103/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[1, 190, 173, 193, 178, 191, 14],⟨areaIndex (3,5,8),true,(76081/500000)⟩⟩, .regular ⟨.polynomial 31,[202, 186, 179, 8, 21, 187, 148],⟨areaIndex (0,7,8),true,(9701/100000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 187, 180, 8, 7, 188, 149],⟨areaIndex (1,7,8),true,(101/1000)⟩⟩, .regular ⟨.polynomial 32,[206, 176, 186, 1, 202, 181, 174],⟨areaIndex (4,7,8),true,(93409/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[175, 205, 5],⟨areaIndex (0,5,7),false,(127681/200000)⟩⟩, .regular ⟨.polynomial 33,[206, 3, 183],⟨areaIndex (0,3,8),true,(28301/100000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 4, 2],⟨areaIndex (0,4,7),true,(144157/500000)⟩⟩, .regular ⟨.polynomial 14,[146, 5, 180],⟨areaIndex (0,5,7),true,(346557/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 5, 186],⟨areaIndex (1,3,8),true,(74799/250000)⟩⟩, .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [186, 17] ⟨areaIndex (1,3,9),true,(11797/100000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[182, 12, 3, 211, 217, 203],⟨areaIndex (1,3,7),true,(263/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[183, 13, 4, 212, 217, 181],⟨areaIndex (1,4,7),false,(597299/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(597299/1000000)⟩, ⟨areaIndex (1,3,7),true,(263/2500)⟩, ⟨areaIndex (1,3,9),true,(11797/100000)⟩,
   ⟨areaIndex (1,3,8),true,(74799/250000)⟩, ⟨areaIndex (0,5,7),true,(346557/1000000)⟩, ⟨areaIndex (0,4,7),true,(144157/500000)⟩,
   ⟨areaIndex (0,3,8),true,(28301/100000)⟩, ⟨areaIndex (0,5,7),false,(127681/200000)⟩, ⟨areaIndex (4,7,8),true,(93409/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(101/1000)⟩, ⟨areaIndex (0,7,8),true,(9701/100000)⟩, ⟨areaIndex (3,5,8),true,(76081/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[184, 23, 21, 6, 220, 15, 18],⟨areaIndex (1,2,8),true,(96463/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[184, 14, 5, 214, 217, 201],⟨areaIndex (2,3,7),true,(57519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[9, 187, 12, 153, 217, 197, 16],⟨areaIndex (3,4,8),true,(12257/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[185, 0, 205, 6, 222, 187],⟨areaIndex (0,3,8),false,(264531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[186, 1, 206, 7, 222, 219],⟨areaIndex (0,4,8),true,(12237/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[187, 2, 207, 8, 187],⟨areaIndex (1,3,8),false,(590431/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 1, 203],⟨areaIndex (0,2,4),true,(376439/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 209, 204],⟨areaIndex (1,2,4),true,(189463/500000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 17, 198],⟨areaIndex (1,3,8),true,(187/625)⟩⟩, .regular ⟨.polynomial 24,[7, 205, 199],⟨areaIndex (2,3,8),true,(150519/500000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 12, 216, 215, 190],⟨areaIndex (1,2,3),true,(61369/500000)⟩⟩, .regular ⟨.polynomial 6,[226, 201, 224, 8, 7],⟨areaIndex (3,4,7),true,(78233/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(78233/500000)⟩, ⟨areaIndex (1,2,3),true,(61369/500000)⟩, ⟨areaIndex (2,3,8),true,(150519/500000)⟩,
   ⟨areaIndex (1,3,8),true,(187/625)⟩, ⟨areaIndex (1,2,4),true,(189463/500000)⟩, ⟨areaIndex (0,2,4),true,(376439/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(590431/1000000)⟩, ⟨areaIndex (0,4,8),true,(12237/125000)⟩, ⟨areaIndex (0,3,8),false,(264531/500000)⟩,
   ⟨areaIndex (3,4,8),true,(12257/62500)⟩, ⟨areaIndex (2,3,7),true,(57519/500000)⟩, ⟨areaIndex (1,2,8),true,(96463/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 7,[226, 202, 225, 23, 8],⟨areaIndex (3,5,7),true,(7437/50000)⟩⟩, .regular ⟨.polynomial 25,[229, 215, 3, 231, 19, 5, 195],⟨areaIndex (0,2,8),true,(92827/500000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 216, 199, 219, 204, 217, 14],⟨areaIndex (3,5,8),true,(152169/1000000)⟩⟩, .regular ⟨.polynomial 31,[228, 212, 205, 8, 21, 213, 174],⟨areaIndex (0,7,8),true,(3033/31250)⟩⟩,
   .regular ⟨.polynomial 26,[17, 213, 206, 8, 7, 214, 175],⟨areaIndex (1,7,8),true,(101039/1000000)⟩⟩, .regular ⟨.polynomial 32,[232, 202, 212, 1, 228, 207, 200],⟨areaIndex (4,7,8),true,(46707/500000)⟩⟩,
   .regular ⟨.polynomial 13,[201, 231, 5],⟨areaIndex (0,5,7),false,(638397/1000000)⟩⟩, .regular ⟨.polynomial 33,[232, 3, 209],⟨areaIndex (0,3,8),true,(17691/62500)⟩⟩,
   .regular ⟨.polynomial 28,[15, 4, 2],⟨areaIndex (0,4,7),true,(144183/500000)⟩⟩, .regular ⟨.polynomial 14,[172, 5, 206],⟨areaIndex (0,5,7),true,(346603/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 5, 212],⟨areaIndex (1,3,8),true,(299239/1000000)⟩⟩, .support 19 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [212, 17] ⟨areaIndex (1,3,9),true,(117973/1000000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(117973/1000000)⟩, ⟨areaIndex (1,3,8),true,(299239/1000000)⟩, ⟨areaIndex (0,5,7),true,(346603/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(144183/500000)⟩, ⟨areaIndex (0,3,8),true,(17691/62500)⟩, ⟨areaIndex (0,5,7),false,(638397/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(46707/500000)⟩, ⟨areaIndex (1,7,8),true,(101039/1000000)⟩, ⟨areaIndex (0,7,8),true,(3033/31250)⟩,
   ⟨areaIndex (3,5,8),true,(152169/1000000)⟩, ⟨areaIndex (0,2,8),true,(92827/500000)⟩, ⟨areaIndex (3,5,7),true,(7437/50000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[208, 12, 3, 237, 242, 206],⟨areaIndex (1,4,7),false,(597293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[209, 22, 20, 5, 245, 14, 17],⟨areaIndex (1,2,8),true,(193013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[209, 13, 4, 239, 242, 226],⟨areaIndex (2,3,7),true,(719/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[8, 212, 11, 178, 242, 222, 15],⟨areaIndex (3,4,8),true,(39223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[210, 0, 230, 5, 247, 212],⟨areaIndex (0,3,8),false,(529059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[211, 1, 231, 6, 247, 244],⟨areaIndex (0,4,8),true,(97897/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 0, 227],⟨areaIndex (0,2,4),true,(376551/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 233, 228],⟨areaIndex (1,2,4),true,(379013/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 228, 222],⟨areaIndex (2,3,8),true,(3763/12500)⟩⟩, .regular ⟨.polynomial 3,[1, 9, 239, 238, 213],⟨areaIndex (1,2,3),true,(122751/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[249, 224, 247, 6, 5],⟨areaIndex (3,4,7),true,(156467/1000000)⟩⟩, .regular ⟨.polynomial 7,[249, 225, 248, 20, 6],⟨areaIndex (3,5,7),true,(74371/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(74371/500000)⟩, ⟨areaIndex (3,4,7),true,(156467/1000000)⟩, ⟨areaIndex (1,2,3),true,(122751/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(3763/12500)⟩, ⟨areaIndex (1,2,4),true,(379013/1000000)⟩, ⟨areaIndex (0,2,4),true,(376551/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(97897/1000000)⟩, ⟨areaIndex (0,3,8),false,(529059/1000000)⟩, ⟨areaIndex (3,4,8),true,(39223/200000)⟩,
   ⟨areaIndex (2,3,7),true,(719/6250)⟩, ⟨areaIndex (1,2,8),true,(193013/1000000)⟩, ⟨areaIndex (1,4,7),false,(597293/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[252, 238, 3, 254, 16, 4, 218],⟨areaIndex (0,2,8),true,(92851/500000)⟩⟩, .regular ⟨.polynomial 30,[1, 239, 222, 242, 227, 240, 12],⟨areaIndex (3,5,8),true,(152171/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[251, 235, 228, 7, 18, 236, 197],⟨areaIndex (0,7,8),true,(24269/250000)⟩⟩, .regular ⟨.polynomial 26,[40, 236, 229, 7, 16, 237, 198],⟨areaIndex (1,7,8),true,(20211/200000)⟩⟩,
   .regular ⟨.polynomial 32,[255, 225, 235, 1, 251, 230, 223],⟨areaIndex (4,7,8),true,(11677/125000)⟩⟩, .regular ⟨.polynomial 34,[4, 11, 238],⟨areaIndex (0,2,4),true,(376599/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[255, 3, 232],⟨areaIndex (0,3,8),true,(70769/250000)⟩⟩, .regular ⟨.polynomial 28,[13, 4, 2],⟨areaIndex (0,4,7),true,(288389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[228, 9, 0, 257, 263, 249],⟨areaIndex (1,3,7),true,(105201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[229, 17, 15, 2, 265, 11, 13],⟨areaIndex (1,2,8),true,(193051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[17, 236, 7, 259, 260, 8],⟨areaIndex (3,5,7),true,(148743/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 249, 244],⟨areaIndex (1,2,4),true,(379051/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(379051/1000000)⟩, ⟨areaIndex (3,5,7),true,(148743/1000000)⟩, ⟨areaIndex (1,2,8),true,(193051/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(105201/1000000)⟩, ⟨areaIndex (0,4,7),true,(288389/1000000)⟩, ⟨areaIndex (0,3,8),true,(70769/250000)⟩,
   ⟨areaIndex (0,2,4),true,(376599/1000000)⟩, ⟨areaIndex (4,7,8),true,(11677/125000)⟩, ⟨areaIndex (1,7,8),true,(20211/200000)⟩,
   ⟨areaIndex (0,7,8),true,(24269/250000)⟩, ⟨areaIndex (3,5,8),true,(152171/1000000)⟩, ⟨areaIndex (0,2,8),true,(92851/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[3, 8, 238],⟨areaIndex (1,3,8),true,(37407/125000)⟩⟩, .regular ⟨.polynomial 31,[262, 246, 239, 7, 6, 247, 208],⟨areaIndex (0,7,8),true,(19417/200000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 247, 240, 2, 1, 248, 209],⟨areaIndex (1,7,8),true,(50531/500000)⟩⟩, .regular ⟨.polynomial 32,[266, 236, 246, 1, 262, 241, 234],⟨areaIndex (4,7,8),true,(93417/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[265, 2, 242],⟨areaIndex (0,3,8),true,(56617/200000)⟩⟩, .regular ⟨.polynomial 14,[204, 3, 238],⟨areaIndex (0,5,7),true,(43329/125000)⟩⟩,
   .regular ⟨.polynomial 35,[256, 3, 2],⟨areaIndex (1,4,7),true,(287479/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(287479/1000000)⟩, ⟨areaIndex (0,5,7),true,(43329/125000)⟩, ⟨areaIndex (0,3,8),true,(56617/200000)⟩,
   ⟨areaIndex (4,7,8),true,(93417/1000000)⟩, ⟨areaIndex (1,7,8),true,(50531/500000)⟩, ⟨areaIndex (0,7,8),true,(19417/200000)⟩,
   ⟨areaIndex (1,3,8),true,(37407/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(56617/200000)⟩, ⟨areaIndex (0,5,7),true,(43329/125000)⟩, ⟨areaIndex (0,5,8),true,(156547/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(19417/200000)⟩, ⟨areaIndex (1,2,4),true,(379051/1000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,7),true,(287479/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(148743/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(152171/1000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmStage0
