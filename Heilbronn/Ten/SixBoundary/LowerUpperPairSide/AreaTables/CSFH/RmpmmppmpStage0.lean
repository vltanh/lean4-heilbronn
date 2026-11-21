module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((101381/250000),(788577/1000000)), ((100047/500000),(117717/200000)), ((139/1250),(590479/1000000)), ((21503/50000),(865749/1000000)), ((731501/1000000),(1)), ((119863/1000000),(426107/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(22091963481/40000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(149578551/200000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (22091963481/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (149578551/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,2,4,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 7 0 3 4 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 0 4 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 7 0 1 2 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 0 2 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 0 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,1,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,7,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,2,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation23 : Relation := .fan (2,4,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 0 2 4 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,2,4,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,7,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,2,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,4,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 17],⟨areaIndex (0,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 10],⟨areaIndex (4,7,8),false,(280287/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 36, 20],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 37, 34],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 39, 45, 43, 12],⟨areaIndex (0,2,5),true,(48931/500000)⟩⟩, .regular ⟨.polynomial 5,[48, 38, 47, 43, 12],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 37, 44, 40, 10],⟨areaIndex (0,2,8),true,(114911/500000)⟩⟩, .regular ⟨.polynomial 7,[41, 32, 38, 34, 3],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 26, 42, 30, 5],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 9,[46, 35, 22, 49, 42, 37, 14],⟨areaIndex (1,4,7),true,(125947/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 26, 41, 29, 43, 27, 6],⟨areaIndex (0,2,7),true,(1951/10000)⟩⟩, .regular ⟨.polynomial 11,[54, 25, 50, 39, 53, 34, 13],⟨areaIndex (0,3,7),true,(63887/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(63887/500000)⟩, ⟨areaIndex (0,2,7),true,(1951/10000)⟩, ⟨areaIndex (1,4,7),true,(125947/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (0,2,8),true,(114911/500000)⟩,
   ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (0,2,5),true,(48931/500000)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (4,7,8),false,(280287/1000000)⟩, ⟨areaIndex (0,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 22, 47, 29, 7, 23, 12],⟨areaIndex (0,7,8),true,(46673/500000)⟩⟩, .regular ⟨.polynomial 13,[52, 22, 31, 45, 47, 29, 10],⟨areaIndex (4,7,9),true,(194549/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 48, 41],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 15,[22, 8, 49],⟨areaIndex (2,4,8),false,(111751/200000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 50, 7],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 49, 29],⟨areaIndex (0,3,9),true,(156887/500000)⟩⟩,
   .regular ⟨.polynomial 18,[52, 5, 29],⟨areaIndex (0,4,7),true,(139673/500000)⟩⟩, .regular ⟨.polynomial 19,[6, 51, 28],⟨areaIndex (0,8,9),true,(139673/500000)⟩⟩,
   .regular ⟨.polynomial 20,[50, 10, 39],⟨areaIndex (1,2,4),true,(311947/1000000)⟩⟩, .regular ⟨.polynomial 21,[41],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .support 22 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [37, 6] ⟨areaIndex (2,4,9),true,(31653/250000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[30, 42, 4, 12, 5, 44, 36],⟨areaIndex (3,7,9),true,(11629/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(11629/100000)⟩, ⟨areaIndex (2,4,9),true,(31653/250000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (1,2,4),true,(311947/1000000)⟩, ⟨areaIndex (0,8,9),true,(139673/500000)⟩, ⟨areaIndex (0,4,7),true,(139673/500000)⟩,
   ⟨areaIndex (0,3,9),true,(156887/500000)⟩, ⟨areaIndex (0,3,4),true,(287837/1000000)⟩, ⟨areaIndex (2,4,8),false,(111751/200000)⟩,
   ⟨areaIndex (0,1,4),true,(144063/500000)⟩, ⟨areaIndex (4,7,9),true,(194549/1000000)⟩, ⟨areaIndex (0,7,8),true,(46673/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[31, 42, 58, 17, 7, 48],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[32, 43, 59, 18, 58, 2],⟨areaIndex (4,8,9),true,(7281/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[30, 12, 58, 7, 69, 5, 55],⟨areaIndex (1,2,7),true,(23227/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[31, 1, 7, 61, 12, 21],⟨areaIndex (0,1,8),true,(51147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[32, 2, 8, 62, 34, 6],⟨areaIndex (2,8,9),false,(51971/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[33, 3, 9, 63, 33],⟨areaIndex (4,8,9),false,(507791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[33, 53, 58, 3, 57, 48, 5],⟨areaIndex (4,7,8),true,(7481/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[32, 7, 57, 59, 3, 67, 11],⟨areaIndex (0,7,8),true,(59577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[3, 41, 48, 49, 71, 66, 65],⟨areaIndex (0,4,7),true,(180933/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[4, 42, 49, 50, 11, 3],⟨areaIndex (4,7,9),false,(34907/100000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 51],⟨areaIndex (0,2,4),true,(179751/250000)⟩⟩, .regular ⟨.polynomial 1,[4, 44],⟨areaIndex (0,4,9),true,(359773/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(359773/500000)⟩, ⟨areaIndex (0,2,4),true,(179751/250000)⟩, ⟨areaIndex (4,7,9),false,(34907/100000)⟩,
   ⟨areaIndex (0,4,7),true,(180933/500000)⟩, ⟨areaIndex (0,7,8),true,(59577/500000)⟩, ⟨areaIndex (4,7,8),true,(7481/62500)⟩,
   ⟨areaIndex (4,8,9),false,(507791/1000000)⟩, ⟨areaIndex (2,8,9),false,(51971/125000)⟩, ⟨areaIndex (0,1,8),true,(51147/500000)⟩,
   ⟨areaIndex (1,2,7),true,(23227/200000)⟩, ⟨areaIndex (4,8,9),true,(7281/31250)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[55, 53, 5],⟨areaIndex (2,4,8),true,(9553/31250)⟩⟩, .regular ⟨.polynomial 24,[71, 14, 1, 0, 44],⟨areaIndex (4,8,9),true,(131433/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 47, 70, 7, 4],⟨areaIndex (0,7,8),true,(64149/500000)⟩⟩, .regular ⟨.polynomial 26,[58, 48, 56, 25, 37],⟨areaIndex (2,7,9),true,(95409/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 49, 57, 2, 11],⟨areaIndex (4,7,8),true,(127177/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 50, 5, 58, 19, 40, 39],⟨areaIndex (0,2,9),true,(84871/500000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 51, 5, 74, 76, 2, 8],⟨areaIndex (0,2,8),true,(298421/1000000)⟩⟩, .regular ⟨.polynomial 15,[50, 0, 77],⟨areaIndex (2,4,8),false,(122539/250000)⟩⟩,
   .regular ⟨.polynomial 29,[51, 8, 22],⟨areaIndex (0,2,9),false,(468031/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 77, 54],⟨areaIndex (0,8,9),true,(157149/500000)⟩⟩,
   .regular ⟨.polynomial 30,[65, 63, 5],⟨areaIndex (2,4,8),true,(313177/1000000)⟩⟩, .regular ⟨.polynomial 31,[64, 7, 56],⟨areaIndex (2,8,9),true,(281409/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(281409/1000000)⟩, ⟨areaIndex (2,4,8),true,(313177/1000000)⟩, ⟨areaIndex (0,8,9),true,(157149/500000)⟩,
   ⟨areaIndex (0,2,9),false,(468031/1000000)⟩, ⟨areaIndex (2,4,8),false,(122539/250000)⟩, ⟨areaIndex (0,2,8),true,(298421/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(84871/500000)⟩, ⟨areaIndex (4,7,8),true,(127177/1000000)⟩, ⟨areaIndex (2,7,9),true,(95409/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(64149/500000)⟩, ⟨areaIndex (4,8,9),true,(131433/500000)⟩, ⟨areaIndex (2,4,8),true,(9553/31250)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 22 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [0, 4] ⟨areaIndex (2,4,9),true,(5863/40000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[56, 2, 83, 6, 56],⟨areaIndex (0,2,8),false,(2377/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[57, 3, 84, 7, 8, 54],⟨areaIndex (0,8,9),false,(456717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[58, 4, 85, 8, 15, 2],⟨areaIndex (4,8,9),true,(135539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[56, 0, 6, 86, 59, 3],⟨areaIndex (2,4,8),false,(733/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[57, 1, 7, 87, 8, 31],⟨areaIndex (2,8,9),false,(72143/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[58, 2, 8, 88, 58],⟨areaIndex (4,8,9),false,(472839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, true⟩,[4, 64, 87, 16, 89, 0],⟨areaIndex (4,7,8),false,(32667/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[3, 15, 73, 75, 6, 90],⟨areaIndex (0,7,8),false,(65877/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, true⟩,[3, 66, 17, 74, 7, 12],⟨areaIndex (0,2,7),false,(87733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[4, 67, 18, 75, 23, 92, 22],⟨areaIndex (0,4,7),true,(207967/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[5, 68, 19, 76, 16, 13],⟨areaIndex (0,7,8),true,(157971/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(157971/1000000)⟩, ⟨areaIndex (0,4,7),true,(207967/500000)⟩, ⟨areaIndex (0,2,7),false,(87733/250000)⟩,
   ⟨areaIndex (0,7,8),false,(65877/250000)⟩, ⟨areaIndex (4,7,8),false,(32667/125000)⟩, ⟨areaIndex (4,8,9),false,(472839/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(72143/200000)⟩, ⟨areaIndex (2,4,8),false,(733/1600)⟩, ⟨areaIndex (4,8,9),true,(135539/500000)⟩,
   ⟨areaIndex (0,8,9),false,(456717/1000000)⟩, ⟨areaIndex (0,2,8),false,(2377/5000)⟩, ⟨areaIndex (2,4,9),true,(5863/40000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,9, true⟩,[6, 69, 20, 77, 6],⟨areaIndex (2,7,9),false,(34943/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[7, 70, 21, 78, 14, 9],⟨areaIndex (4,7,8),true,(150633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[8, 71, 22, 79, 40, 7],⟨areaIndex (4,7,9),false,(307917/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 80],⟨areaIndex (0,2,4),true,(757821/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 73],⟨areaIndex (0,4,9),true,(750483/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 97, 74],⟨areaIndex (0,8,9),true,(343971/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[85, 83, 4],⟨areaIndex (2,4,8),true,(336633/1000000)⟩⟩, .regular ⟨.polynomial 6,[3, 1, 25, 101, 71],⟨areaIndex (0,2,8),true,(314103/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 85, 0, 87, 15],⟨areaIndex (0,2,7),true,(108801/500000)⟩⟩, .regular ⟨.polynomial 24,[103, 20, 4, 2, 76],⟨areaIndex (4,8,9),true,(75509/250000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 87, 10, 89, 12],⟨areaIndex (4,7,8),true,(152089/1000000)⟩⟩, .regular ⟨.polynomial 35,[2, 80, 103, 88, 14],⟨areaIndex (2,7,9),true,(5481/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(5481/50000)⟩, ⟨areaIndex (4,7,8),true,(152089/1000000)⟩, ⟨areaIndex (4,8,9),true,(75509/250000)⟩,
   ⟨areaIndex (0,2,7),true,(108801/500000)⟩, ⟨areaIndex (0,2,8),true,(314103/1000000)⟩, ⟨areaIndex (2,4,8),true,(336633/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(343971/1000000)⟩, ⟨areaIndex (0,4,9),true,(750483/1000000)⟩, ⟨areaIndex (0,2,4),true,(757821/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(307917/1000000)⟩, ⟨areaIndex (4,7,8),true,(150633/1000000)⟩, ⟨areaIndex (2,7,9),false,(34943/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[13, 81, 104, 1, 9],⟨areaIndex (0,7,8),true,(171559/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 82, 90, 3, 19],⟨areaIndex (4,7,8),true,(82331/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 83, 9, 91, 52, 17, 18],⟨areaIndex (0,2,9),true,(228207/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 84, 8, 107, 109, 3, 12],⟨areaIndex (0,2,8),true,(72733/200000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 85, 9, 108, 110, 4, 26],⟨areaIndex (4,7,9),true,(117773/500000)⟩⟩, .regular ⟨.polynomial 15,[1, 111, 10],⟨areaIndex (0,2,4),true,(396649/500000)⟩⟩,
   .regular ⟨.polynomial 15,[85, 2, 112],⟨areaIndex (2,4,8),false,(26557/62500)⟩⟩, .regular ⟨.polynomial 36,[21, 111, 18],⟨areaIndex (0,2,9),false,(432647/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[114, 7, 6],⟨areaIndex (0,4,7),true,(429221/1000000)⟩⟩, .regular ⟨.polynomial 37,[0, 113, 4],⟨areaIndex (0,4,9),true,(757767/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 114, 91],⟨areaIndex (0,8,9),true,(357559/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 100, 9],⟨areaIndex (2,4,7),false,(669/4000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(669/4000)⟩, ⟨areaIndex (0,8,9),true,(357559/1000000)⟩, ⟨areaIndex (0,4,9),true,(757767/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(429221/1000000)⟩, ⟨areaIndex (0,2,9),false,(432647/1000000)⟩, ⟨areaIndex (2,4,8),false,(26557/62500)⟩,
   ⟨areaIndex (0,2,4),true,(396649/500000)⟩, ⟨areaIndex (4,7,9),true,(117773/500000)⟩, ⟨areaIndex (0,2,8),true,(72733/200000)⟩,
   ⟨areaIndex (0,2,9),true,(228207/1000000)⟩, ⟨areaIndex (4,7,8),true,(82331/500000)⟩, ⟨areaIndex (0,7,8),true,(171559/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[103, 101, 10],⟨areaIndex (2,4,8),true,(175331/500000)⟩⟩, .regular ⟨.polynomial 38,[1, 13, 8],⟨areaIndex (2,4,9),true,(44479/250000)⟩⟩,
   .regular ⟨.polynomial 31,[103, 14, 95],⟨areaIndex (2,8,9),true,(14781/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[94, 2, 121, 11, 94],⟨areaIndex (0,2,8),false,(87583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[95, 3, 122, 12, 13, 92],⟨areaIndex (0,8,9),false,(206563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[96, 4, 123, 13, 9, 67],⟨areaIndex (2,8,9),false,(167381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[97, 5, 124, 14, 8, 4],⟨areaIndex (4,8,9),true,(320183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[95, 0, 8, 125, 98, 5],⟨areaIndex (2,4,8),false,(205741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, false⟩,[3, 101, 124, 19, 17, 5],⟨areaIndex (2,7,9),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 19, 110, 112, 15, 17],⟨areaIndex (0,2,7),true,(261487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[2, 20, 111, 113, 6, 128],⟨areaIndex (0,7,8),false,(54737/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(54737/250000)⟩, ⟨areaIndex (0,2,7),true,(261487/1000000)⟩, ⟨areaIndex (2,7,9),true,(737/6250)⟩,
   ⟨areaIndex (2,4,8),false,(205741/500000)⟩, ⟨areaIndex (4,8,9),true,(320183/1000000)⟩, ⟨areaIndex (2,8,9),false,(167381/500000)⟩,
   ⟨areaIndex (0,8,9),false,(206563/500000)⟩, ⟨areaIndex (0,2,8),false,(87583/200000)⟩, ⟨areaIndex (2,8,9),true,(14781/50000)⟩,
   ⟨areaIndex (2,4,9),true,(44479/250000)⟩, ⟨areaIndex (2,4,8),true,(175331/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def zeroTest : BaryTest := ⟨(2,9,8), 7,0,7, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (2,8,9),false,(167381/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(737/6250)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(261487/1000000)⟩, ⟨areaIndex (0,7,8),false,(54737/250000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hsub : zeroInputs.all (state7.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb8 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-24759289/20922625000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmppmpStage0
