module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((153363/500000),(907/1000)), ((21133/200000),(69567/100000)), ((4883/20000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true,
   Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116534508677/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83465491323/200000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116534508677/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83465491323/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 8 2 4 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 3 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 0 3 4 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 8 0 2 4 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 0 2 3 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 0 3 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,4,5)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (3,4,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 7 2 3 4 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 8 0 3 4 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 3 8 0 2 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 3 8 0 4 7 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,2,3,4)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,3,4,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨0,2,3,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,0,2,3,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 4 7 0 2 3 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,4,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,4,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,4,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨0,2,4,7,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨9,0,2,3,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 2 3 4 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 4 8 0 2 3 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 8 2 3 4 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 7 9 0 3 4 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,3,4,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 10],⟨areaIndex (4,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 31, 21],⟨areaIndex (0,2,7),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 35, 31],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 23, 21],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 23, 39, 28, 7],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 5,[40, 23, 39, 25, 6],⟨areaIndex (0,2,7),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 25, 30, 27, 9],⟨areaIndex (2,5,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 7,[43, 21, 39, 29, 9],⟨areaIndex (0,3,9),true,(49413/500000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 22, 40, 27, 12],⟨areaIndex (2,3,4),true,(146663/1000000)⟩⟩, .regular ⟨.polynomial 9,[40, 29, 39, 30, 18],⟨areaIndex (4,5,7),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 22, 36, 25, 9],⟨areaIndex (0,3,8),true,(122799/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 25, 39, 33, 16],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (0,3,8),true,(122799/1000000)⟩, ⟨areaIndex (4,5,7),true,(114723/500000)⟩,
   ⟨areaIndex (2,3,4),true,(146663/1000000)⟩, ⟨areaIndex (0,3,9),true,(49413/500000)⟩, ⟨areaIndex (2,5,9),true,(23583/250000)⟩,
   ⟨areaIndex (0,2,7),true,(114723/500000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (4,5,7),false,(509577/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,7),false,(509577/1000000)⟩, ⟨areaIndex (4,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 38, 30, 41, 32, 39, 8],⟨areaIndex (0,2,8),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 13,[25, 48, 39, 4, 2, 33, 10],⟨areaIndex (0,3,7),true,(8051/62500)⟩⟩,
   .regular ⟨.polynomial 14,[46, 30, 28, 8, 6, 34, 18],⟨areaIndex (2,3,7),true,(54009/500000)⟩⟩, .regular ⟨.polynomial 15,[50, 25, 35, 42, 45, 32, 13],⟨areaIndex (4,5,8),true,(194549/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 27, 7, 42, 51, 28, 23],⟨areaIndex (2,7,8),true,(14663/125000)⟩⟩, .regular ⟨.polynomial 17,[31, 43, 45, 29, 9, 28, 24],⟨areaIndex (7,8,9),true,(24263/250000)⟩⟩,
   .regular ⟨.polynomial 18,[27, 12, 38],⟨areaIndex (0,4,7),false,(559131/1000000)⟩⟩, .regular ⟨.polynomial 19,[51, 25, 19],⟨areaIndex (0,4,5),false,(76881/100000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 3, 31],⟨areaIndex (2,4,8),true,(37913/125000)⟩⟩, .regular ⟨.polynomial 21,[38, 4, 31],⟨areaIndex (2,5,7),true,(37913/125000)⟩⟩,
   .regular ⟨.polynomial 22,[54],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 23,[44],⟨areaIndex (2,4,9),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(37913/125000)⟩,
   ⟨areaIndex (2,4,8),true,(37913/125000)⟩, ⟨areaIndex (0,4,5),false,(76881/100000)⟩, ⟨areaIndex (0,4,7),false,(559131/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(24263/250000)⟩, ⟨areaIndex (2,7,8),true,(14663/125000)⟩, ⟨areaIndex (4,5,8),true,(194549/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(54009/500000)⟩, ⟨areaIndex (0,3,7),true,(8051/62500)⟩, ⟨areaIndex (0,2,8),true,(194549/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[15],⟨areaIndex (2,4,5),false,(853337/1000000)⟩⟩, .regular ⟨.polynomial 24,[46],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,5, false⟩,[35, 46, 56, 20, 34, 6],⟨areaIndex (0,5,7),false,(692209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,9, true⟩,[36, 47, 57, 21, 22, 31],⟨areaIndex (0,7,9),false,(478891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, false⟩,[37, 48, 58, 22, 60, 19],⟨areaIndex (3,4,7),true,(119627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[36, 0, 59, 15, 24, 51, 17],⟨areaIndex (2,7,9),true,(93209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[11, 41, 56, 59, 62, 16],⟨areaIndex (0,3,8),true,(68429/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[4, 41, 57, 58, 67, 54, 16],⟨areaIndex (2,3,8),true,(41491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[5, 42, 58, 59, 27, 25, 2],⟨areaIndex (2,8,9),true,(9351/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[8, 23, 11, 53, 42, 64],⟨areaIndex (0,4,7),false,(462023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[9, 18, 51, 13, 8, 34],⟨areaIndex (3,4,8),false,(228047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[10, 19, 52, 14, 10],⟨areaIndex (4,5,8),false,(457033/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(457033/1000000)⟩, ⟨areaIndex (3,4,8),false,(228047/500000)⟩, ⟨areaIndex (0,4,7),false,(462023/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(9351/100000)⟩, ⟨areaIndex (2,3,8),true,(41491/250000)⟩, ⟨areaIndex (0,3,8),true,(68429/500000)⟩,
   ⟨areaIndex (2,7,9),true,(93209/1000000)⟩, ⟨areaIndex (3,4,7),true,(119627/1000000)⟩, ⟨areaIndex (0,7,9),false,(478891/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(692209/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(853337/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[1, 47, 48, 7, 72, 71, 23],⟨areaIndex (0,2,7),true,(303621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[2, 48, 49, 8, 69, 6],⟨areaIndex (0,3,7),true,(88703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[3, 49, 50, 9, 38, 2],⟨areaIndex (4,5,7),false,(43091/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,8, true⟩,[4, 50, 51, 10, 4],⟨areaIndex (4,7,8),false,(243467/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[66, 23],⟨areaIndex (0,2,4),true,(358577/500000)⟩⟩, .regular ⟨.polynomial 26,[67, 23],⟨areaIndex (0,4,9),true,(348451/500000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 54, 53],⟨areaIndex (3,4,8),true,(305627/1000000)⟩⟩, .regular ⟨.polynomial 28,[75, 69, 5, 72, 9],⟨areaIndex (0,3,8),true,(43851/250000)⟩⟩,
   .regular ⟨.polynomial 4,[82, 32, 3, 68, 47],⟨areaIndex (0,2,9),true,(24281/250000)⟩⟩, .regular ⟨.polynomial 29,[4, 67, 0, 36, 21],⟨areaIndex (0,2,3),true,(264509/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 60, 78, 68, 20],⟨areaIndex (0,3,9),true,(291311/1000000)⟩⟩, .regular ⟨.polynomial 30,[79, 59, 3, 18, 12],⟨areaIndex (0,3,7),true,(46879/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(46879/250000)⟩, ⟨areaIndex (0,3,9),true,(291311/1000000)⟩, ⟨areaIndex (0,2,3),true,(264509/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(24281/250000)⟩, ⟨areaIndex (0,3,8),true,(43851/250000)⟩, ⟨areaIndex (3,4,8),true,(305627/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(348451/500000)⟩, ⟨areaIndex (0,2,4),true,(358577/500000)⟩, ⟨areaIndex (4,7,8),false,(243467/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(43091/100000)⟩, ⟨areaIndex (0,3,7),true,(88703/500000)⟩, ⟨areaIndex (0,2,7),true,(303621/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[16, 62, 70, 5, 22],⟨areaIndex (3,8,9),true,(71663/500000)⟩⟩, .regular ⟨.polynomial 8,[53, 23, 81, 37, 8],⟨areaIndex (3,4,9),false,(285409/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[80, 38, 8, 70, 59],⟨areaIndex (4,7,9),true,(20599/200000)⟩⟩, .regular ⟨.polynomial 33,[80, 61, 77, 35, 11],⟨areaIndex (0,5,8),true,(54919/500000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 66, 10, 74, 57],⟨areaIndex (2,4,9),true,(93813/1000000)⟩⟩, .regular ⟨.polynomial 34,[67, 16, 0, 5, 75, 83, 25],⟨areaIndex (2,3,4),true,(149877/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[75, 80, 32, 83, 74, 2, 15],⟨areaIndex (0,2,8),true,(47789/200000)⟩⟩, .regular ⟨.polynomial 35,[87, 22, 69, 0, 8, 34, 59],⟨areaIndex (2,3,8),true,(19937/100000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 68, 76, 12, 86, 0, 21],⟨areaIndex (0,2,7),true,(60791/200000)⟩⟩, .regular ⟨.polynomial 37,[87, 8, 6, 13, 15, 69, 22],⟨areaIndex (0,7,9),true,(134693/500000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 68, 78, 6, 88, 75, 56],⟨areaIndex (4,5,8),true,(25231/125000)⟩⟩, .regular ⟨.polynomial 16,[13, 70, 5, 85, 18, 71, 66],⟨areaIndex (2,7,8),true,(30993/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(30993/250000)⟩, ⟨areaIndex (4,5,8),true,(25231/125000)⟩, ⟨areaIndex (0,7,9),true,(134693/500000)⟩,
   ⟨areaIndex (0,2,7),true,(60791/200000)⟩, ⟨areaIndex (2,3,8),true,(19937/100000)⟩, ⟨areaIndex (0,2,8),true,(47789/200000)⟩,
   ⟨areaIndex (2,3,4),true,(149877/1000000)⟩, ⟨areaIndex (2,4,9),true,(93813/1000000)⟩, ⟨areaIndex (0,5,8),true,(54919/500000)⟩,
   ⟨areaIndex (4,7,9),true,(20599/200000)⟩, ⟨areaIndex (3,4,9),false,(285409/1000000)⟩, ⟨areaIndex (3,8,9),true,(71663/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[69, 92, 34],⟨areaIndex (0,2,3),false,(493577/1000000)⟩⟩, .regular ⟨.polynomial 39,[93, 14, 11],⟨areaIndex (0,4,9),true,(349951/500000)⟩⟩,
   .regular ⟨.polynomial 39,[94, 66, 12],⟨areaIndex (0,3,9),false,(235773/500000)⟩⟩, .regular ⟨.polynomial 39,[95, 16, 67],⟨areaIndex (3,4,9),true,(52587/500000)⟩⟩,
   .regular ⟨.polynomial 20,[84, 4, 75],⟨areaIndex (2,4,8),true,(77493/250000)⟩⟩, .regular ⟨.polynomial 21,[82, 5, 75],⟨areaIndex (2,5,7),true,(77493/250000)⟩⟩,
   .regular ⟨.polynomial 24,[12],⟨areaIndex (2,4,5),false,(850123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,4, false⟩,[76, 87, 97, 10, 99, 13],⟨areaIndex (3,4,7),true,(30161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[77, 88, 98, 11, 6, 15],⟨areaIndex (4,7,9),true,(25881/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[35, 80, 95, 98, 101, 21],⟨areaIndex (0,3,8),true,(177439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[36, 81, 96, 99, 8, 12],⟨areaIndex (0,8,9),true,(97553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, true⟩,[75, 2, 13, 101, 78, 24],⟨areaIndex (0,3,7),false,(15503/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(15503/40000)⟩, ⟨areaIndex (0,8,9),true,(97553/500000)⟩, ⟨areaIndex (0,3,8),true,(177439/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(25881/250000)⟩, ⟨areaIndex (3,4,7),true,(30161/250000)⟩, ⟨areaIndex (2,4,5),false,(850123/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(77493/250000)⟩, ⟨areaIndex (2,4,8),true,(77493/250000)⟩, ⟨areaIndex (3,4,9),true,(52587/500000)⟩,
   ⟨areaIndex (0,3,9),false,(235773/500000)⟩, ⟨areaIndex (0,4,9),true,(349951/500000)⟩, ⟨areaIndex (0,2,3),false,(493577/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[5, 13, 89, 7, 46, 72],⟨areaIndex (3,4,8),false,(11331/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[6, 14, 90, 8, 6],⟨areaIndex (4,5,8),false,(447151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[1, 85, 86, 6, 28, 33, 19],⟨areaIndex (0,2,7),true,(342313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[2, 86, 87, 7, 107, 5],⟨areaIndex (0,3,7),true,(2963/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[3, 87, 88, 8, 29, 14, 5],⟨areaIndex (0,7,9),true,(39803/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[4, 88, 89, 9, 77, 3],⟨areaIndex (4,5,7),false,(213521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,8, true⟩,[5, 89, 90, 10, 5],⟨areaIndex (4,7,8),false,(59899/250000)⟩⟩, .regular ⟨.polynomial 25,[105, 19],⟨areaIndex (0,2,4),true,(361911/500000)⟩⟩,
   .regular ⟨.polynomial 1,[89, 5, 100],⟨areaIndex (0,4,7),false,(55783/125000)⟩⟩, .regular ⟨.polynomial 40,[11, 29, 94],⟨areaIndex (0,3,5),true,(380277/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[120, 0, 119, 36, 59],⟨areaIndex (0,2,5),true,(48991/250000)⟩⟩, .regular ⟨.polynomial 42,[3, 36, 38, 115, 87],⟨areaIndex (0,2,3),true,(79039/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(79039/250000)⟩, ⟨areaIndex (0,2,5),true,(48991/250000)⟩, ⟨areaIndex (0,3,5),true,(380277/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(55783/125000)⟩, ⟨areaIndex (0,2,4),true,(361911/500000)⟩, ⟨areaIndex (4,7,8),false,(59899/250000)⟩,
   ⟨areaIndex (4,5,7),false,(213521/500000)⟩, ⟨areaIndex (0,7,9),true,(39803/125000)⟩, ⟨areaIndex (0,3,7),true,(2963/15625)⟩,
   ⟨areaIndex (0,2,7),true,(342313/1000000)⟩, ⟨areaIndex (4,5,8),false,(447151/1000000)⟩, ⟨areaIndex (3,4,8),false,(11331/25000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[116, 110, 8, 113, 3],⟨areaIndex (0,3,8),true,(92073/500000)⟩⟩, .regular ⟨.polynomial 4,[123, 32, 5, 109, 88],⟨areaIndex (0,2,9),true,(24501/250000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 108, 0, 32, 25],⟨areaIndex (2,4,9),true,(83071/500000)⟩⟩, .regular ⟨.polynomial 7,[3, 23, 119, 109, 61],⟨areaIndex (0,3,9),true,(159793/500000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 24, 120, 110, 25],⟨areaIndex (2,3,4),true,(51847/250000)⟩⟩, .regular ⟨.polynomial 30,[121, 101, 4, 21, 16],⟨areaIndex (0,3,7),true,(191417/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[122, 110, 120, 1, 99],⟨areaIndex (3,4,7),true,(27769/200000)⟩⟩, .regular ⟨.polynomial 8,[11, 27, 123, 4, 95],⟨areaIndex (2,3,4),true,(87/400)⟩⟩,
   .regular ⟨.polynomial 8,[96, 66, 124, 5, 12],⟨areaIndex (3,4,9),false,(212787/1000000)⟩⟩, .regular ⟨.polynomial 8,[97, 67, 13, 29, 125],⟨areaIndex (2,4,9),false,(278379/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[124, 106, 120, 3, 22],⟨areaIndex (4,7,8),true,(100263/1000000)⟩⟩, .regular ⟨.polynomial 33,[124, 105, 121, 36, 16],⟨areaIndex (0,5,8),true,(57223/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(57223/500000)⟩, ⟨areaIndex (4,7,8),true,(100263/1000000)⟩, ⟨areaIndex (2,4,9),false,(278379/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(212787/1000000)⟩, ⟨areaIndex (2,3,4),true,(87/400)⟩, ⟨areaIndex (3,4,7),true,(27769/200000)⟩,
   ⟨areaIndex (0,3,7),true,(191417/1000000)⟩, ⟨areaIndex (2,3,4),true,(51847/250000)⟩, ⟨areaIndex (0,3,9),true,(159793/500000)⟩,
   ⟨areaIndex (2,4,9),true,(83071/500000)⟩, ⟨areaIndex (0,2,9),true,(24501/250000)⟩, ⟨areaIndex (0,3,8),true,(92073/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 12,[117, 122, 30, 125, 116, 0, 18],⟨areaIndex (0,2,8),true,(48713/200000)⟩⟩, .regular ⟨.polynomial 45,[119, 127, 9, 117, 11, 6, 36],⟨areaIndex (4,7,9),true,(70177/500000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 108, 118, 2, 128, 115, 96],⟨areaIndex (4,5,8),true,(101953/500000)⟩⟩, .regular ⟨.polynomial 16,[15, 4, 7, 125, 19, 111, 106],⟨areaIndex (2,7,8),true,(5619/40000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 104, 7],⟨areaIndex (0,3,4),false,(386669/500000)⟩⟩, .regular ⟨.polynomial 39,[133, 13, 8],⟨areaIndex (0,4,9),true,(800799/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[134, 106, 9],⟨areaIndex (0,3,9),false,(99731/250000)⟩⟩, .regular ⟨.polynomial 39,[135, 15, 107],⟨areaIndex (3,4,9),true,(133449/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[133, 130, 9],⟨areaIndex (0,4,7),true,(286263/1000000)⟩⟩, .regular ⟨.polynomial 47,[109, 28, 7],⟨areaIndex (0,4,7),false,(421359/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 110, 8],⟨areaIndex (0,7,9),false,(5669/12500)⟩⟩, .regular ⟨.polynomial 20,[127, 7, 12],⟨areaIndex (2,4,8),true,(166869/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(166869/500000)⟩, ⟨areaIndex (0,7,9),false,(5669/12500)⟩, ⟨areaIndex (0,4,7),false,(421359/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(286263/1000000)⟩, ⟨areaIndex (3,4,9),true,(133449/1000000)⟩, ⟨areaIndex (0,3,9),false,(99731/250000)⟩,
   ⟨areaIndex (0,4,9),true,(800799/1000000)⟩, ⟨areaIndex (0,3,4),false,(386669/500000)⟩, ⟨areaIndex (2,7,8),true,(5619/40000)⟩,
   ⟨areaIndex (4,5,8),true,(101953/500000)⟩, ⟨areaIndex (4,7,9),true,(70177/500000)⟩, ⟨areaIndex (0,2,8),true,(48713/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[125, 8, 118],⟨areaIndex (2,5,7),true,(13059/40000)⟩⟩, .regular ⟨.polynomial 48,[5],⟨areaIndex (4,5,9),false,(11667/15625)⟩⟩,
   .regular ⟨.polynomial 24,[18],⟨areaIndex (2,4,5),false,(313/400)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[120, 131, 6, 36, 28, 0],⟨areaIndex (2,5,7),false,(425189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[121, 132, 7, 37, 24, 134, 8],⟨areaIndex (3,7,9),true,(132609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[122, 133, 8, 38, 144, 134],⟨areaIndex (4,5,7),true,(58791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[8, 19, 140, 143, 146, 24],⟨areaIndex (0,3,8),true,(6107/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[9, 20, 141, 144, 13, 38],⟨areaIndex (0,8,9),true,(61757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, true⟩,[120, 18, 39, 11, 15, 28],⟨areaIndex (0,3,7),false,(18409/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[121, 19, 40, 12, 149, 13],⟨areaIndex (3,4,7),true,(6163/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[7, 4, 9, 138, 7],⟨areaIndex (4,5,7),false,(14521/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[8, 20, 136, 11, 93, 119],⟨areaIndex (3,4,8),false,(220663/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(220663/500000)⟩, ⟨areaIndex (4,5,7),false,(14521/40000)⟩, ⟨areaIndex (3,4,7),true,(6163/40000)⟩,
   ⟨areaIndex (0,3,7),false,(18409/62500)⟩, ⟨areaIndex (0,8,9),true,(61757/250000)⟩, ⟨areaIndex (0,3,8),true,(6107/31250)⟩,
   ⟨areaIndex (4,5,7),true,(58791/250000)⟩, ⟨areaIndex (3,7,9),true,(132609/1000000)⟩, ⟨areaIndex (2,5,7),false,(425189/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(313/400)⟩, ⟨areaIndex (4,5,9),false,(11667/15625)⟩, ⟨areaIndex (2,5,7),true,(13059/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[9, 21, 137, 12, 26, 10],⟨areaIndex (4,8,9),false,(66989/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[1, 26, 133, 3, 37, 41, 24],⟨areaIndex (0,2,7),true,(18063/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[2, 27, 134, 4, 154, 7],⟨areaIndex (0,3,7),true,(214471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[3, 28, 135, 5, 35, 21, 7],⟨areaIndex (0,7,9),true,(380207/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[29, 134],⟨areaIndex (2,4,5),true,(700113/1000000)⟩⟩, .regular ⟨.polynomial 0,[14, 135],⟨areaIndex (4,7,8),false,(3653/20000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 21, 146],⟨areaIndex (0,2,4),true,(740523/1000000)⟩⟩, .regular ⟨.polynomial 49,[22, 3, 29],⟨areaIndex (0,4,9),true,(100853/125000)⟩⟩,
   .regular ⟨.polynomial 49,[132, 4, 30],⟨areaIndex (0,4,7),false,(44947/125000)⟩⟩, .regular ⟨.polynomial 42,[2, 41, 43, 161, 133],⟨areaIndex (0,2,3),true,(43271/125000)⟩⟩,
   .regular ⟨.polynomial 50,[3, 156, 8, 159, 1],⟨areaIndex (0,2,8),true,(142481/500000)⟩⟩, .regular ⟨.polynomial 28,[163, 157, 8, 160, 2],⟨areaIndex (0,3,8),true,(46993/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(46993/200000)⟩, ⟨areaIndex (0,2,8),true,(142481/500000)⟩, ⟨areaIndex (0,2,3),true,(43271/125000)⟩,
   ⟨areaIndex (0,4,7),false,(44947/125000)⟩, ⟨areaIndex (0,4,9),true,(100853/125000)⟩, ⟨areaIndex (0,2,4),true,(740523/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(3653/20000)⟩, ⟨areaIndex (2,4,5),true,(700113/1000000)⟩, ⟨areaIndex (0,7,9),true,(380207/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(214471/1000000)⟩, ⟨areaIndex (0,2,7),true,(18063/50000)⟩, ⟨areaIndex (4,8,9),false,(66989/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 51,[161, 8, 4, 158, 3],⟨areaIndex (0,8,9),true,(307011/1000000)⟩⟩, .regular ⟨.polynomial 4,[171, 46, 6, 157, 136],⟨areaIndex (0,2,9),true,(27169/250000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 30, 166, 156, 108],⟨areaIndex (0,3,9),true,(11309/31250)⟩⟩, .regular ⟨.polynomial 7,[5, 31, 167, 157, 32],⟨areaIndex (2,3,4),true,(277591/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[33, 110, 168, 158, 32],⟨areaIndex (0,2,3),false,(107773/250000)⟩⟩, .regular ⟨.polynomial 52,[5, 24, 2, 149, 20],⟨areaIndex (3,8,9),true,(13753/62500)⟩⟩,
   .regular ⟨.polynomial 43,[170, 158, 33, 2, 147],⟨areaIndex (3,4,7),true,(3267/20000)⟩⟩, .regular ⟨.polynomial 8,[143, 113, 12, 35, 171],⟨areaIndex (2,4,9),false,(122839/500000)⟩⟩,
   .regular ⟨.polynomial 9,[171, 160, 35, 15, 149],⟨areaIndex (4,5,7),true,(237149/1000000)⟩⟩, .regular ⟨.polynomial 53,[16, 151, 158, 0, 29],⟨areaIndex (4,5,8),true,(205003/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[37, 154, 168, 3, 16],⟨areaIndex (0,3,7),true,(228929/1000000)⟩⟩, .regular ⟨.polynomial 44,[38, 155, 169, 4, 26],⟨areaIndex (4,7,8),true,(141961/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(141961/1000000)⟩, ⟨areaIndex (0,3,7),true,(228929/1000000)⟩, ⟨areaIndex (4,5,8),true,(205003/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(237149/1000000)⟩, ⟨areaIndex (2,4,9),false,(122839/500000)⟩, ⟨areaIndex (3,4,7),true,(3267/20000)⟩,
   ⟨areaIndex (3,8,9),true,(13753/62500)⟩, ⟨areaIndex (0,2,3),false,(107773/250000)⟩, ⟨areaIndex (2,3,4),true,(277591/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(11309/31250)⟩, ⟨areaIndex (0,2,9),true,(27169/250000)⟩, ⟨areaIndex (0,8,9),true,(307011/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[173, 154, 170, 2, 18],⟨areaIndex (0,5,8),true,(75867/500000)⟩⟩, .regular ⟨.polynomial 11,[11, 41, 17, 167, 5],⟨areaIndex (0,3,9),true,(364449/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 42, 18, 168, 43],⟨areaIndex (2,4,9),true,(224447/1000000)⟩⟩, .regular ⟨.polynomial 54,[13, 9, 14, 169, 44],⟨areaIndex (2,8,9),true,(65759/500000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 17, 4, 18, 160, 21, 28],⟨areaIndex (0,2,7),true,(2983/8000)⟩⟩, .regular ⟨.polynomial 34,[45, 0, 2, 6, 171, 44, 42],⟨areaIndex (2,3,4),true,(281717/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[124, 43, 3, 7, 172, 45, 46],⟨areaIndex (0,2,7),false,(455397/1000000)⟩⟩, .regular ⟨.polynomial 34,[125, 44, 47, 2, 173, 46, 4],⟨areaIndex (0,3,7),false,(138997/500000)⟩⟩,
   .regular ⟨.polynomial 12,[27, 178, 43, 181, 172, 7, 33],⟨areaIndex (0,2,8),true,(301863/1000000)⟩⟩, .regular ⟨.polynomial 13,[165, 26, 179, 3, 21, 173, 1],⟨areaIndex (2,4,8),true,(52573/125000)⟩⟩,
   .regular ⟨.polynomial 35,[186, 6, 50, 1, 8, 0, 158],⟨areaIndex (2,3,8),true,(323629/1000000)⟩⟩, .regular ⟨.polynomial 36,[28, 167, 175, 23, 50, 0, 4],⟨areaIndex (3,4,8),true,(80529/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(80529/200000)⟩, ⟨areaIndex (2,3,8),true,(323629/1000000)⟩, ⟨areaIndex (2,4,8),true,(52573/125000)⟩,
   ⟨areaIndex (0,2,8),true,(301863/1000000)⟩, ⟨areaIndex (0,3,7),false,(138997/500000)⟩, ⟨areaIndex (0,2,7),false,(455397/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(281717/1000000)⟩, ⟨areaIndex (0,2,7),true,(2983/8000)⟩, ⟨areaIndex (2,8,9),true,(65759/500000)⟩,
   ⟨areaIndex (2,4,9),true,(224447/1000000)⟩, ⟨areaIndex (0,3,9),true,(364449/1000000)⟩, ⟨areaIndex (0,5,8),true,(75867/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 45,[178, 51, 10, 176, 22, 17, 19],⟨areaIndex (4,7,9),true,(90779/500000)⟩⟩, .regular ⟨.polynomial 56,[179, 186, 11, 3, 23, 1, 36],⟨areaIndex (0,2,3),true,(383809/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 14, 8, 184, 31, 170, 57],⟨areaIndex (2,7,8),true,(193387/1000000)⟩⟩, .regular ⟨.polynomial 57,[55, 0, 12, 171, 181, 15, 133],⟨areaIndex (7,8,9),true,(12231/62500)⟩⟩,
   .regular ⟨.polynomial 58,[40, 53, 189, 47, 28, 3, 0],⟨areaIndex (0,3,4),false,(92719/125000)⟩⟩, .regular ⟨.polynomial 58,[193, 1, 190, 48, 29, 4, 54],⟨areaIndex (3,4,8),true,(420721/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[30, 191, 0],⟨areaIndex (0,3,4),true,(374343/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(374343/500000)⟩, ⟨areaIndex (3,4,8),true,(420721/1000000)⟩, ⟨areaIndex (0,3,4),false,(92719/125000)⟩,
   ⟨areaIndex (7,8,9),true,(12231/62500)⟩, ⟨areaIndex (2,7,8),true,(193387/1000000)⟩, ⟨areaIndex (0,2,3),true,(383809/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(90779/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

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
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (0,3,4)) (low := (374343/500000))
    (high := (92719/125000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmpStage0
