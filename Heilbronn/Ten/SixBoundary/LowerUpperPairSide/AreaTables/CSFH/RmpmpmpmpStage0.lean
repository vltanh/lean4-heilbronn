module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((249829/1000000),(907/1000)), ((119863/1000000),(807987/1000000)), ((21133/200000),(788577/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .six 3 5 0 2 4 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .affine (0,2,4,8)

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .affine (2,4,5,8)

def clause3 : Clause := [(relation3.index facts true).getD []]

def terms4 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause4 : Clause := [(terms4.index facts).getD []]

theorem clause4_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause4).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms5 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause5 : Clause := [(terms5.index facts).getD []]

theorem clause5_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause5).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms6 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms7 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms8 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation9 : Relation := .fan (0,1,3) 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (0,2,4) 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (0,4,7) 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .fan (2,3,4) 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (2,3,8) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (2,4,5) 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 4 2 3 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 0 2 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 3 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 3 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 9 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,1,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((-1),[(0,4,7),(0,3,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(0,3,7)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation26 : Relation := .fan (0,2,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (4,5,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,0,4,7,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 3 2 4 5 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,5,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,5,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-20164/15625),[(0,1,3)]), ((20164/15625),[(0,1,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   clause4_holds S hbox hs,
   clause5_holds S hbox hs,
   clause6_holds S hbox hs,
   clause7_holds S hs,
   clause8_holds S hs,
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[23, 8, 19, 11, 0],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 1,[44, 12, 18, 39, 33, 24, 1],⟨areaIndex (0,2,8),true,(125473/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 34, 19],⟨areaIndex (0,2,4),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 3,[20, 2, 11],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 4,[43],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 4,[54],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 5,[2],⟨areaIndex (2,4,9),false,(87917/125000)⟩⟩, .regular ⟨.polynomial 5,[23],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 6,[15],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 7,[23],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 8,[6],⟨areaIndex (2,3,4),false,(87917/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 36, 48, 57, 51, 38, 31],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (2,3,4),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(87917/125000)⟩,
   ⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,4,5),true,(37083/125000)⟩,
   ⟨areaIndex (0,2,4),true,(311473/1000000)⟩, ⟨areaIndex (0,2,8),true,(125473/1000000)⟩, ⟨areaIndex (2,5,8),true,(13833/125000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[14, 0, 41, 53, 51, 36, 24],⟨areaIndex (3,4,7),true,(933/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[15, 1, 42, 54, 49, 34, 22],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 22, 13, 31, 64, 62, 61],⟨areaIndex (0,1,8),true,(23737/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[7, 23, 14, 32, 8, 6],⟨areaIndex (2,8,9),false,(625289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[0, 19, 4, 31, 66, 1, 61],⟨areaIndex (0,1,7),true,(30257/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[17, 25, 28, 30, 66, 65, 64],⟨areaIndex (0,1,8),true,(124639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[18, 26, 29, 31, 62, 15, 60],⟨areaIndex (0,2,8),true,(157407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[19, 27, 30, 32, 56, 52, 50],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[20, 28, 31, 33, 9, 10],⟨areaIndex (2,3,8),false,(301689/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[21, 29, 32, 34, 44, 17],⟨areaIndex (2,5,8),true,(28369/250000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 59, 47],⟨areaIndex (0,1,3),true,(76757/250000)⟩⟩, .regular ⟨.polynomial 10,[4, 55, 40],⟨areaIndex (0,2,4),true,(343407/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(343407/1000000)⟩, ⟨areaIndex (0,1,3),true,(76757/250000)⟩, ⟨areaIndex (2,5,8),true,(28369/250000)⟩,
   ⟨areaIndex (2,3,8),false,(301689/500000)⟩, ⟨areaIndex (0,7,8),true,(61309/500000)⟩, ⟨areaIndex (0,2,8),true,(157407/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(124639/1000000)⟩, ⟨areaIndex (0,1,7),true,(30257/250000)⟩, ⟨areaIndex (2,8,9),false,(625289/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(23737/250000)⟩, ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,4,7),true,(933/6250)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 11,[56, 4, 30],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 12,[47, 43, 12],⟨areaIndex (2,3,4),true,(4191/12500)⟩⟩,
   .regular ⟨.polynomial 13,[48, 41, 12],⟨areaIndex (2,3,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 14,[44, 5, 35],⟨areaIndex (2,4,5),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 15,[51, 60, 39, 4, 1, 62, 22],⟨areaIndex (2,5,8),true,(2143/15625)⟩⟩, .regular ⟨.polynomial 16,[5, 54, 47, 6, 4, 57, 30],⟨areaIndex (0,2,7),true,(99733/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[68, 47, 41, 6, 60, 4, 22],⟨areaIndex (0,3,8),true,(99537/1000000)⟩⟩, .regular ⟨.polynomial 18,[41, 7, 60, 5, 66, 49, 24],⟨areaIndex (0,3,7),true,(102037/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 37, 46, 20, 4, 42, 22],⟨areaIndex (4,7,9),true,(63573/500000)⟩⟩, .regular ⟨.polynomial 20,[16, 1, 58],⟨areaIndex (0,1,3),true,(63213/200000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 2, 56],⟨areaIndex (0,2,3),true,(29477/100000)⟩⟩, .regular ⟨.polynomial 22,[5, 64, 23],⟨areaIndex (0,2,9),true,(77431/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(77431/250000)⟩, ⟨areaIndex (0,2,3),true,(29477/100000)⟩, ⟨areaIndex (0,1,3),true,(63213/200000)⟩,
   ⟨areaIndex (4,7,9),true,(63573/500000)⟩, ⟨areaIndex (0,3,7),true,(102037/1000000)⟩, ⟨areaIndex (0,3,8),true,(99537/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(99733/1000000)⟩, ⟨areaIndex (2,5,8),true,(2143/15625)⟩, ⟨areaIndex (2,4,5),true,(74869/250000)⟩,
   ⟨areaIndex (2,3,8),true,(12157/40000)⟩, ⟨areaIndex (2,3,4),true,(4191/12500)⟩, ⟨areaIndex (0,4,7),true,(154309/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[5, 68, 49],⟨areaIndex (0,3,4),true,(285537/1000000)⟩⟩, .regular ⟨.polynomial 3,[54, 8, 45],⟨areaIndex (2,4,5),true,(20197/62500)⟩⟩,
   .regular ⟨.polynomial 24,[56, 26, 5],⟨areaIndex (2,4,9),true,(337137/1000000)⟩⟩, .regular ⟨.polynomial 4,[2],⟨areaIndex (0,1,3),false,(714463/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6],⟨areaIndex (0,3,4),false,(136787/200000)⟩⟩, .regular ⟨.polynomial 5,[3],⟨areaIndex (2,4,9),false,(42303/62500)⟩⟩,
   .regular ⟨.polynomial 5,[3],⟨areaIndex (2,4,5),false,(662863/1000000)⟩⟩, .support 25 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [18, 2] ⟨areaIndex (0,3,7),true,(6393/62500)⟩,
   .regular ⟨.polynomial 8,[6],⟨areaIndex (2,3,4),false,(42303/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[5, 70, 1, 28, 9, 72, 65],⟨areaIndex (2,7,9),true,(12121/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[48, 0, 75, 16, 9, 20, 58],⟨areaIndex (3,4,7),true,(79547/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[49, 1, 76, 17, 16, 20, 56],⟨areaIndex (3,7,8),true,(61203/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(61203/500000)⟩, ⟨areaIndex (3,4,7),true,(79547/500000)⟩, ⟨areaIndex (2,7,9),true,(12121/100000)⟩,
   ⟨areaIndex (2,3,4),false,(42303/62500)⟩, ⟨areaIndex (0,3,7),true,(6393/62500)⟩, ⟨areaIndex (2,4,5),false,(662863/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(42303/62500)⟩, ⟨areaIndex (0,3,4),false,(136787/200000)⟩, ⟨areaIndex (0,1,3),false,(714463/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(337137/1000000)⟩, ⟨areaIndex (2,4,5),true,(20197/62500)⟩, ⟨areaIndex (0,3,4),true,(285537/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[50, 2, 77, 18, 78, 19, 52],⟨areaIndex (5,7,8),true,(24729/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[28, 1, 64, 71, 99, 15, 31],⟨areaIndex (0,1,7),true,(66129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[7, 58, 21, 67, 7],⟨areaIndex (2,5,8),false,(476863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[9, 18, 5, 69, 27, 15],⟨areaIndex (0,2,7),true,(104053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[52, 60, 63, 65, 18, 100, 99],⟨areaIndex (0,1,8),true,(130541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[53, 61, 64, 66, 18, 29, 95],⟨areaIndex (0,2,8),true,(165003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[54, 62, 65, 67, 10, 29, 85],⟨areaIndex (0,7,8),true,(128813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[55, 63, 66, 68, 10, 45],⟨areaIndex (2,3,8),false,(14979/25000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 88, 73],⟨areaIndex (0,2,4),true,(351003/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 86, 11],⟨areaIndex (0,2,9),true,(318263/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[90, 3, 64],⟨areaIndex (0,4,7),true,(314813/1000000)⟩⟩, .regular ⟨.polynomial 12,[81, 77, 12],⟨areaIndex (2,3,4),true,(172547/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(172547/500000)⟩, ⟨areaIndex (0,4,7),true,(314813/1000000)⟩, ⟨areaIndex (0,2,9),true,(318263/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(351003/1000000)⟩, ⟨areaIndex (2,3,8),false,(14979/25000)⟩, ⟨areaIndex (0,7,8),true,(128813/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(165003/1000000)⟩, ⟨areaIndex (0,1,8),true,(130541/1000000)⟩, ⟨areaIndex (0,2,7),true,(104053/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(476863/1000000)⟩, ⟨areaIndex (0,1,7),true,(66129/500000)⟩, ⟨areaIndex (5,7,8),true,(24729/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[82, 75, 12],⟨areaIndex (2,3,8),true,(154203/500000)⟩⟩, .regular ⟨.polynomial 27,[69, 67, 12],⟨areaIndex (4,5,7),true,(71229/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 16, 4, 80, 20],⟨areaIndex (0,2,7),true,(106587/1000000)⟩⟩, .regular ⟨.polynomial 29,[86, 75, 83, 77, 18],⟨areaIndex (3,5,9),true,(95489/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[106, 75, 94, 87, 13],⟨areaIndex (0,3,5),true,(4963/50000)⟩⟩, .regular ⟨.polynomial 15,[88, 97, 76, 8, 4, 99, 24],⟨areaIndex (2,5,8),true,(146227/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[28, 91, 4, 94, 84, 92, 67],⟨areaIndex (2,5,7),true,(10649/100000)⟩⟩, .regular ⟨.polynomial 17,[2, 84, 78, 10, 97, 7, 24],⟨areaIndex (0,3,8),true,(27897/250000)⟩⟩,
   .regular ⟨.polynomial 18,[78, 11, 97, 8, 103, 86, 26],⟨areaIndex (0,3,7),true,(108423/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 74, 83, 23, 31, 79, 59],⟨areaIndex (4,7,9),true,(133099/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 1, 95],⟨areaIndex (0,1,3),true,(333681/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 2, 93],⟨areaIndex (0,2,3),true,(30801/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(30801/100000)⟩, ⟨areaIndex (0,1,3),true,(333681/1000000)⟩, ⟨areaIndex (4,7,9),true,(133099/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(108423/1000000)⟩, ⟨areaIndex (0,3,8),true,(27897/250000)⟩, ⟨areaIndex (2,5,7),true,(10649/100000)⟩,
   ⟨areaIndex (2,5,8),true,(146227/1000000)⟩, ⟨areaIndex (0,3,5),true,(4963/50000)⟩, ⟨areaIndex (3,5,9),true,(95489/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(106587/1000000)⟩, ⟨areaIndex (4,5,7),true,(71229/250000)⟩, ⟨areaIndex (2,3,8),true,(154203/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[9, 101, 26],⟨areaIndex (0,2,9),true,(320797/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 105, 86],⟨areaIndex (0,3,4),true,(74397/250000)⟩⟩,
   .regular ⟨.polynomial 3,[91, 8, 82],⟨areaIndex (2,4,5),true,(332227/1000000)⟩⟩, .regular ⟨.polynomial 24,[93, 29, 5],⟨areaIndex (2,4,9),true,(347309/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 30, 81],⟨areaIndex (2,5,9),true,(3207/10000)⟩⟩, .regular ⟨.polynomial 4,[3],⟨areaIndex (0,1,3),false,(175603/250000)⟩⟩,
   .regular ⟨.polynomial 4,[7],⟨areaIndex (0,3,4),false,(666319/1000000)⟩⟩, .regular ⟨.polynomial 5,[4],⟨areaIndex (2,4,9),false,(667773/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[4],⟨areaIndex (2,4,5),false,(652691/1000000)⟩⟩, .regular ⟨.polynomial 6,[4],⟨areaIndex (4,5,9),false,(6793/10000)⟩⟩,
   .support 25 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [23, 3] ⟨areaIndex (0,3,7),true,(109763/1000000)⟩, .regular ⟨.polynomial 8,[8],⟨areaIndex (2,3,4),false,(667773/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(667773/1000000)⟩, ⟨areaIndex (0,3,7),true,(109763/1000000)⟩, ⟨areaIndex (4,5,9),false,(6793/10000)⟩,
   ⟨areaIndex (2,4,5),false,(652691/1000000)⟩, ⟨areaIndex (2,4,9),false,(667773/1000000)⟩, ⟨areaIndex (0,3,4),false,(666319/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(175603/250000)⟩, ⟨areaIndex (2,5,9),true,(3207/10000)⟩, ⟨areaIndex (2,4,9),true,(347309/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(332227/1000000)⟩, ⟨areaIndex (0,3,4),true,(74397/250000)⟩, ⟨areaIndex (0,2,9),true,(320797/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 109, 1, 34, 11, 111, 104],⟨areaIndex (2,7,9),true,(3079/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[87, 0, 114, 22, 11, 25, 97],⟨areaIndex (3,4,7),true,(163089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[88, 1, 115, 23, 18, 25, 95],⟨areaIndex (3,7,8),true,(31291/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[89, 2, 116, 24, 117, 21, 91],⟨areaIndex (5,7,8),true,(25033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[32, 1, 103, 110, 138, 17, 35],⟨areaIndex (0,1,7),true,(17023/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[33, 2, 104, 111, 131, 24, 119],⟨areaIndex (0,5,7),true,(93971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 98, 24, 107, 9],⟨areaIndex (2,5,8),false,(466691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[11, 21, 6, 109, 34, 18],⟨areaIndex (0,2,7),true,(109413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[12, 22, 7, 110, 11, 10],⟨areaIndex (4,5,7),false,(548711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[93, 101, 104, 106, 22, 141, 140],⟨areaIndex (0,1,8),true,(66673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[94, 102, 105, 107, 22, 37, 136],⟨areaIndex (0,2,8),true,(168321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[95, 103, 106, 108, 12, 36, 5],⟨areaIndex (0,7,8),true,(131651/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(131651/1000000)⟩, ⟨areaIndex (0,2,8),true,(168321/1000000)⟩, ⟨areaIndex (0,1,8),true,(66673/500000)⟩,
   ⟨areaIndex (4,5,7),false,(548711/1000000)⟩, ⟨areaIndex (0,2,7),true,(109413/1000000)⟩, ⟨areaIndex (2,5,8),false,(466691/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(93971/1000000)⟩, ⟨areaIndex (0,1,7),true,(17023/125000)⟩, ⟨areaIndex (5,7,8),true,(25033/250000)⟩,
   ⟨areaIndex (3,7,8),true,(31291/250000)⟩, ⟨areaIndex (3,4,7),true,(163089/1000000)⟩, ⟨areaIndex (2,7,9),true,(3079/25000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[96, 104, 107, 109, 12, 86],⟨areaIndex (2,3,8),false,(119543/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 9, 103, 105, 109, 33, 107],⟨areaIndex (3,8,9),true,(93421/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 130, 115],⟨areaIndex (0,2,4),true,(354321/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 128, 14],⟨areaIndex (0,2,9),true,(325573/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[132, 4, 106],⟨areaIndex (0,4,7),true,(317651/1000000)⟩⟩, .regular ⟨.polynomial 12,[123, 119, 15],⟨areaIndex (2,3,4),true,(349089/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[124, 117, 15],⟨areaIndex (2,3,8),true,(77791/250000)⟩⟩, .regular ⟨.polynomial 27,[111, 109, 15],⟨areaIndex (4,5,7),true,(71533/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 19, 4, 122, 24],⟨areaIndex (0,2,7),true,(110691/1000000)⟩⟩, .regular ⟨.polynomial 29,[128, 117, 125, 119, 21],⟨areaIndex (3,5,9),true,(48393/500000)⟩⟩,
   .regular ⟨.polynomial 30,[148, 117, 136, 129, 15],⟨areaIndex (0,3,5),true,(6339/62500)⟩⟩, .regular ⟨.polynomial 15,[130, 139, 118, 8, 4, 141, 28],⟨areaIndex (2,5,8),true,(7547/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(7547/50000)⟩, ⟨areaIndex (0,3,5),true,(6339/62500)⟩, ⟨areaIndex (3,5,9),true,(48393/500000)⟩,
   ⟨areaIndex (0,2,7),true,(110691/1000000)⟩, ⟨areaIndex (4,5,7),true,(71533/250000)⟩, ⟨areaIndex (2,3,8),true,(77791/250000)⟩,
   ⟨areaIndex (2,3,4),true,(349089/1000000)⟩, ⟨areaIndex (0,4,7),true,(317651/1000000)⟩, ⟨areaIndex (0,2,9),true,(325573/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(354321/1000000)⟩, ⟨areaIndex (3,8,9),true,(93421/1000000)⟩, ⟨areaIndex (2,3,8),false,(119543/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[33, 133, 4, 136, 126, 134, 109],⟨areaIndex (2,5,7),true,(2689/25000)⟩⟩, .regular ⟨.polynomial 17,[2, 126, 120, 10, 139, 7, 28],⟨areaIndex (0,3,8),true,(57339/500000)⟩⟩,
   .regular ⟨.polynomial 18,[120, 11, 139, 8, 145, 128, 30],⟨areaIndex (0,3,7),true,(22183/200000)⟩⟩, .regular ⟨.polynomial 19,[9, 116, 125, 26, 36, 121, 101],⟨areaIndex (4,7,9),true,(135539/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[23, 1, 137],⟨areaIndex (0,1,3),true,(340099/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 2, 135],⟨areaIndex (0,2,3),true,(157303/500000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 143, 29],⟨areaIndex (0,2,9),true,(326851/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 147, 128],⟨areaIndex (0,3,4),true,(150339/500000)⟩⟩,
   .regular ⟨.polynomial 3,[133, 8, 124],⟨areaIndex (2,4,5),true,(16847/50000)⟩⟩, .regular ⟨.polynomial 24,[135, 32, 5],⟨areaIndex (2,4,9),true,(351699/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 33, 123],⟨areaIndex (2,5,9),true,(8093/25000)⟩⟩, .regular ⟨.polynomial 4,[3],⟨areaIndex (0,1,3),false,(349661/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(349661/500000)⟩, ⟨areaIndex (2,5,9),true,(8093/25000)⟩, ⟨areaIndex (2,4,9),true,(351699/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(16847/50000)⟩, ⟨areaIndex (0,3,4),true,(150339/500000)⟩, ⟨areaIndex (0,2,9),true,(326851/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(157303/500000)⟩, ⟨areaIndex (0,1,3),true,(340099/1000000)⟩, ⟨areaIndex (4,7,9),true,(135539/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(22183/200000)⟩, ⟨areaIndex (0,3,8),true,(57339/500000)⟩, ⟨areaIndex (2,5,7),true,(2689/25000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 4,[7],⟨areaIndex (0,3,4),false,(659901/1000000)⟩⟩, .regular ⟨.polynomial 5,[4],⟨areaIndex (2,4,9),false,(33153/50000)⟩⟩,
   .regular ⟨.polynomial 5,[4],⟨areaIndex (2,4,5),false,(648301/1000000)⟩⟩, .regular ⟨.polynomial 6,[4],⟨areaIndex (4,5,9),false,(16907/25000)⟩⟩,
   .support 25 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [23, 3] ⟨areaIndex (0,3,7),true,(22549/200000)⟩, .regular ⟨.polynomial 8,[8],⟨areaIndex (2,3,4),false,(33153/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 151, 1, 37, 11, 153, 146],⟨areaIndex (2,7,9),true,(62049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[129, 0, 156, 22, 11, 25, 139],⟨areaIndex (3,4,7),true,(164453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[130, 1, 157, 23, 18, 25, 30],⟨areaIndex (3,7,8),true,(79/625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[131, 2, 158, 24, 159, 21, 133],⟨areaIndex (5,7,8),true,(25191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[33, 1, 145, 152, 180, 17, 36],⟨areaIndex (0,1,7),true,(34431/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[34, 2, 146, 153, 173, 24, 161],⟨areaIndex (0,5,7),true,(9431/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(9431/100000)⟩, ⟨areaIndex (0,1,7),true,(34431/250000)⟩, ⟨areaIndex (5,7,8),true,(25191/250000)⟩,
   ⟨areaIndex (3,7,8),true,(79/625)⟩, ⟨areaIndex (3,4,7),true,(164453/1000000)⟩, ⟨areaIndex (2,7,9),true,(62049/500000)⟩,
   ⟨areaIndex (2,3,4),false,(33153/50000)⟩, ⟨areaIndex (0,3,7),true,(22549/200000)⟩, ⟨areaIndex (4,5,9),false,(16907/25000)⟩,
   ⟨areaIndex (2,4,5),false,(648301/1000000)⟩, ⟨areaIndex (2,4,9),false,(33153/50000)⟩, ⟨areaIndex (0,3,4),false,(659901/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 140, 24, 149, 9],⟨areaIndex (2,5,8),false,(462301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[11, 21, 6, 151, 34, 18],⟨areaIndex (0,2,7),true,(56079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[12, 22, 7, 152, 17, 15],⟨areaIndex (2,5,7),true,(54233/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[13, 23, 8, 153, 12, 11],⟨areaIndex (4,5,7),false,(543989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[136, 144, 147, 149, 23, 184, 183],⟨areaIndex (0,1,8),true,(4199/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[137, 145, 148, 150, 23, 38, 179],⟨areaIndex (0,2,8),true,(169899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[138, 146, 149, 151, 13, 37, 6],⟨areaIndex (0,7,8),true,(132809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[139, 147, 150, 152, 13, 129],⟨areaIndex (2,3,8),false,(149241/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 10, 146, 148, 152, 34, 150],⟨areaIndex (3,8,9),true,(93647/1000000)⟩⟩, .regular ⟨.polynomial 9,[10, 16, 166],⟨areaIndex (0,1,3),true,(343469/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 174, 159],⟨areaIndex (0,2,4),true,(355899/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 172, 16],⟨areaIndex (0,2,9),true,(41157/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(41157/125000)⟩, ⟨areaIndex (0,2,4),true,(355899/1000000)⟩, ⟨areaIndex (0,1,3),true,(343469/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(93647/1000000)⟩, ⟨areaIndex (2,3,8),false,(149241/250000)⟩, ⟨areaIndex (0,7,8),true,(132809/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(169899/1000000)⟩, ⟨areaIndex (0,1,8),true,(4199/31250)⟩, ⟨areaIndex (4,5,7),false,(543989/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(54233/500000)⟩, ⟨areaIndex (0,2,7),true,(56079/500000)⟩, ⟨areaIndex (2,5,8),false,(462301/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 11,[176, 5, 150],⟨areaIndex (0,4,7),true,(318809/1000000)⟩⟩, .regular ⟨.polynomial 12,[167, 163, 17],⟨areaIndex (2,3,4),true,(350453/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[168, 161, 17],⟨areaIndex (2,3,8),true,(781/2500)⟩⟩, .regular ⟨.polynomial 33,[12, 20, 152],⟨areaIndex (2,5,9),true,(81391/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 21, 4, 166, 26],⟨areaIndex (0,2,7),true,(11279/100000)⟩⟩, .regular ⟨.polynomial 34,[32, 22, 167, 1, 27],⟨areaIndex (2,5,7),true,(27181/250000)⟩⟩,
   .regular ⟨.polynomial 29,[173, 162, 170, 164, 24],⟨areaIndex (3,5,9),true,(48737/500000)⟩⟩, .regular ⟨.polynomial 30,[193, 162, 181, 174, 18],⟨areaIndex (0,3,5),true,(102387/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[175, 184, 163, 9, 5, 186, 31],⟨areaIndex (2,5,8),true,(30561/200000)⟩⟩, .regular ⟨.polynomial 17,[1, 170, 164, 10, 183, 7, 30],⟨areaIndex (0,3,8),true,(23203/200000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 159, 168, 27, 37, 164, 144],⟨areaIndex (4,7,9),true,(68343/500000)⟩⟩, .regular ⟨.polynomial 21,[6, 30, 177],⟨areaIndex (0,2,3),true,(63707/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(63707/200000)⟩, ⟨areaIndex (4,7,9),true,(68343/500000)⟩, ⟨areaIndex (0,3,8),true,(23203/200000)⟩,
   ⟨areaIndex (2,5,8),true,(30561/200000)⟩, ⟨areaIndex (0,3,5),true,(102387/1000000)⟩, ⟨areaIndex (3,5,9),true,(48737/500000)⟩,
   ⟨areaIndex (2,5,7),true,(27181/250000)⟩, ⟨areaIndex (0,2,7),true,(11279/100000)⟩, ⟨areaIndex (2,5,9),true,(81391/250000)⟩,
   ⟨areaIndex (2,3,8),true,(781/2500)⟩, ⟨areaIndex (2,3,4),true,(350453/1000000)⟩, ⟨areaIndex (0,4,7),true,(318809/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[7, 185, 29],⟨areaIndex (0,2,9),true,(10309/31250)⟩⟩, .regular ⟨.polynomial 23,[3, 189, 170],⟨areaIndex (0,3,4),true,(60403/200000)⟩⟩,
   .regular ⟨.polynomial 3,[175, 5, 166],⟨areaIndex (2,4,5),true,(67761/200000)⟩⟩, .regular ⟨.polynomial 24,[177, 32, 4],⟨areaIndex (2,4,9),true,(44223/125000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 33, 165],⟨areaIndex (2,5,9),true,(162911/500000)⟩⟩, .regular ⟨.polynomial 4,[3],⟨areaIndex (0,1,3),false,(139597/200000)⟩⟩,
   .regular ⟨.polynomial 4,[20],⟨areaIndex (0,3,4),false,(656531/1000000)⟩⟩, .regular ⟨.polynomial 5,[4],⟨areaIndex (2,4,9),false,(132239/200000)⟩⟩,
   .regular ⟨.polynomial 5,[4],⟨areaIndex (2,4,5),false,(80777/125000)⟩⟩, .regular ⟨.polynomial 6,[4],⟨areaIndex (4,5,9),false,(337089/500000)⟩⟩,
   .support 25 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [21, 3] ⟨areaIndex (0,3,7),true,(57103/500000)⟩, .regular ⟨.polynomial 8,[8],⟨areaIndex (2,3,4),false,(132239/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(132239/200000)⟩, ⟨areaIndex (0,3,7),true,(57103/500000)⟩, ⟨areaIndex (4,5,9),false,(337089/500000)⟩,
   ⟨areaIndex (2,4,5),false,(80777/125000)⟩, ⟨areaIndex (2,4,9),false,(132239/200000)⟩, ⟨areaIndex (0,3,4),false,(656531/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(139597/200000)⟩, ⟨areaIndex (2,5,9),true,(162911/500000)⟩, ⟨areaIndex (2,4,9),true,(44223/125000)⟩,
   ⟨areaIndex (2,4,5),true,(67761/200000)⟩, ⟨areaIndex (0,3,4),true,(60403/200000)⟩, ⟨areaIndex (0,2,9),true,(10309/31250)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 193, 1, 37, 11, 195, 188],⟨areaIndex (2,7,9),true,(124563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[171, 0, 198, 20, 11, 23, 181],⟨areaIndex (3,4,7),true,(33003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[172, 1, 199, 21, 16, 23, 29],⟨areaIndex (3,7,8),true,(5079/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[173, 2, 200, 22, 201, 18, 175],⟨areaIndex (5,7,8),true,(50507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[32, 1, 187, 194, 222, 30, 35],⟨areaIndex (0,1,7),true,(4327/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[33, 2, 188, 195, 215, 21, 203],⟨areaIndex (0,5,7),true,(47231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 182, 21, 191, 9],⟨areaIndex (2,5,8),false,(57527/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[11, 20, 6, 193, 32, 18],⟨areaIndex (0,2,7),true,(14181/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[12, 21, 7, 194, 17, 15],⟨areaIndex (2,5,7),true,(13707/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[13, 22, 8, 195, 12, 11],⟨areaIndex (4,5,7),false,(541389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[178, 186, 189, 191, 36, 226, 225],⟨areaIndex (0,1,8),true,(26981/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[179, 187, 190, 192, 23, 36, 221],⟨areaIndex (0,2,8),true,(21347/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(21347/125000)⟩, ⟨areaIndex (0,1,8),true,(26981/200000)⟩, ⟨areaIndex (4,5,7),false,(541389/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(13707/125000)⟩, ⟨areaIndex (0,2,7),true,(14181/125000)⟩, ⟨areaIndex (2,5,8),false,(57527/125000)⟩,
   ⟨areaIndex (0,5,7),true,(47231/500000)⟩, ⟨areaIndex (0,1,7),true,(4327/31250)⟩, ⟨areaIndex (5,7,8),true,(50507/500000)⟩,
   ⟨areaIndex (3,7,8),true,(5079/40000)⟩, ⟨areaIndex (3,4,7),true,(33003/200000)⟩, ⟨areaIndex (2,7,9),true,(124563/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[180, 188, 191, 193, 13, 35, 6],⟨areaIndex (0,7,8),true,(13333/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[181, 189, 192, 194, 13, 171],⟨areaIndex (2,3,8),false,(596667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 10, 188, 190, 194, 31, 192],⟨areaIndex (3,8,9),true,(11721/125000)⟩⟩, .regular ⟨.polynomial 9,[10, 16, 208],⟨areaIndex (0,1,3),true,(34567/100000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 216, 201],⟨areaIndex (0,2,4),true,(44597/125000)⟩⟩, .regular ⟨.polynomial 26,[9, 214, 16],⟨areaIndex (0,2,9),true,(331011/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[218, 5, 192],⟨areaIndex (0,4,7),true,(31933/100000)⟩⟩, .regular ⟨.polynomial 12,[209, 205, 17],⟨areaIndex (2,3,4),true,(70203/200000)⟩⟩,
   .regular ⟨.polynomial 13,[210, 203, 17],⟨areaIndex (2,3,8),true,(12519/40000)⟩⟩, .regular ⟨.polynomial 33,[12, 20, 194],⟨areaIndex (2,5,9),true,(327219/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 21, 4, 208, 26],⟨areaIndex (0,2,7),true,(113771/1000000)⟩⟩, .regular ⟨.polynomial 34,[32, 22, 209, 1, 27],⟨areaIndex (2,5,7),true,(27463/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(27463/250000)⟩, ⟨areaIndex (0,2,7),true,(113771/1000000)⟩, ⟨areaIndex (2,5,9),true,(327219/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(12519/40000)⟩, ⟨areaIndex (2,3,4),true,(70203/200000)⟩, ⟨areaIndex (0,4,7),true,(31933/100000)⟩,
   ⟨areaIndex (0,2,9),true,(331011/1000000)⟩, ⟨areaIndex (0,2,4),true,(44597/125000)⟩, ⟨areaIndex (0,1,3),true,(34567/100000)⟩,
   ⟨areaIndex (3,8,9),true,(11721/125000)⟩, ⟨areaIndex (2,3,8),false,(596667/1000000)⟩, ⟨areaIndex (0,7,8),true,(13333/100000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 29,[215, 204, 212, 206, 24],⟨areaIndex (3,5,9),true,(97749/1000000)⟩⟩, .regular ⟨.polynomial 30,[235, 204, 223, 216, 18],⟨areaIndex (0,3,5),true,(102851/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[217, 226, 205, 9, 5, 228, 31],⟨areaIndex (2,5,8),true,(30759/200000)⟩⟩, .regular ⟨.polynomial 17,[1, 212, 206, 10, 225, 7, 30],⟨areaIndex (0,3,8),true,(116663/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 201, 210, 27, 37, 206, 186],⟨areaIndex (4,7,9),true,(137179/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 30, 219],⟨areaIndex (0,2,3),true,(320977/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 227, 29],⟨areaIndex (0,2,9),true,(165667/500000)⟩⟩, .regular ⟨.polynomial 23,[3, 231, 212],⟨areaIndex (0,3,4),true,(302663/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[217, 5, 208],⟨areaIndex (2,4,5),true,(67959/200000)⟩⟩, .regular ⟨.polynomial 24,[219, 32, 4],⟨areaIndex (2,4,9),true,(177371/500000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 33, 207],⟨areaIndex (2,5,9),true,(65483/200000)⟩⟩, .regular ⟨.polynomial 4,[3],⟨areaIndex (0,1,3),false,(697337/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(697337/1000000)⟩, ⟨areaIndex (2,5,9),true,(65483/200000)⟩, ⟨areaIndex (2,4,9),true,(177371/500000)⟩,
   ⟨areaIndex (2,4,5),true,(67959/200000)⟩, ⟨areaIndex (0,3,4),true,(302663/1000000)⟩, ⟨areaIndex (0,2,9),true,(165667/500000)⟩,
   ⟨areaIndex (0,2,3),true,(320977/1000000)⟩, ⟨areaIndex (4,7,9),true,(137179/1000000)⟩, ⟨areaIndex (0,3,8),true,(116663/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(30759/200000)⟩, ⟨areaIndex (0,3,5),true,(102851/1000000)⟩, ⟨areaIndex (3,5,9),true,(97749/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 4,[20],⟨areaIndex (0,3,4),false,(65433/100000)⟩⟩, .regular ⟨.polynomial 5,[4],⟨areaIndex (2,4,9),false,(132041/200000)⟩⟩,
   .regular ⟨.polynomial 5,[4],⟨areaIndex (2,4,5),false,(322629/500000)⟩⟩, .regular ⟨.polynomial 6,[4],⟨areaIndex (4,5,9),false,(134517/200000)⟩⟩,
   .support 25 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [21, 3] ⟨areaIndex (0,3,7),true,(2877/25000)⟩, .regular ⟨.polynomial 8,[8],⟨areaIndex (2,3,4),false,(132041/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 235, 1, 37, 11, 237, 230],⟨areaIndex (2,7,9),true,(24957/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[213, 0, 240, 20, 11, 23, 223],⟨areaIndex (3,4,7),true,(82637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[214, 1, 241, 21, 16, 23, 29],⟨areaIndex (3,7,8),true,(127259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[215, 2, 242, 22, 243, 18, 217],⟨areaIndex (5,7,8),true,(50573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[32, 1, 229, 236, 264, 30, 35],⟨areaIndex (0,1,7),true,(69457/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[33, 2, 230, 237, 257, 21, 245],⟨areaIndex (0,5,7),true,(18907/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(18907/200000)⟩, ⟨areaIndex (0,1,7),true,(69457/500000)⟩, ⟨areaIndex (5,7,8),true,(50573/500000)⟩,
   ⟨areaIndex (3,7,8),true,(127259/1000000)⟩, ⟨areaIndex (3,4,7),true,(82637/500000)⟩, ⟨areaIndex (2,7,9),true,(24957/200000)⟩,
   ⟨areaIndex (2,3,4),false,(132041/200000)⟩, ⟨areaIndex (0,3,7),true,(2877/25000)⟩, ⟨areaIndex (4,5,9),false,(134517/200000)⟩,
   ⟨areaIndex (2,4,5),false,(322629/500000)⟩, ⟨areaIndex (2,4,9),false,(132041/200000)⟩, ⟨areaIndex (0,3,4),false,(65433/100000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 224, 21, 233, 9],⟨areaIndex (2,5,8),false,(229629/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[11, 20, 6, 235, 32, 18],⟨areaIndex (0,2,7),true,(114107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[12, 21, 7, 236, 17, 15],⟨areaIndex (2,5,7),true,(22069/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[13, 22, 8, 237, 12, 11],⟨areaIndex (4,5,7),false,(269891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[220, 228, 231, 233, 36, 268, 267],⟨areaIndex (0,1,8),true,(27051/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[221, 229, 232, 234, 23, 36, 263],⟨areaIndex (0,2,8),true,(34261/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[222, 230, 233, 235, 13, 35, 6],⟨areaIndex (0,7,8),true,(66801/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[223, 231, 234, 236, 13, 213],⟨areaIndex (2,3,8),false,(59651/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 10, 230, 232, 236, 31, 234],⟨areaIndex (3,8,9),true,(46909/500000)⟩⟩, .support 35 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (20164/15625)⟩ [41, 226] ⟨areaIndex (0,1,4),true,(106123/1000000)⟩,
   .regular ⟨.polynomial 9,[11, 17, 251],⟨areaIndex (0,1,3),true,(173497/500000)⟩⟩, .regular ⟨.polynomial 10,[5, 259, 244],⟨areaIndex (0,2,4),true,(71461/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(71461/200000)⟩, ⟨areaIndex (0,1,3),true,(173497/500000)⟩, ⟨areaIndex (0,1,4),true,(106123/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(46909/500000)⟩, ⟨areaIndex (2,3,8),false,(59651/100000)⟩, ⟨areaIndex (0,7,8),true,(66801/500000)⟩,
   ⟨areaIndex (0,2,8),true,(34261/200000)⟩, ⟨areaIndex (0,1,8),true,(27051/200000)⟩, ⟨areaIndex (4,5,7),false,(269891/500000)⟩,
   ⟨areaIndex (2,5,7),true,(22069/200000)⟩, ⟨areaIndex (0,2,7),true,(114107/1000000)⟩, ⟨areaIndex (2,5,8),false,(229629/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 26,[10, 257, 17],⟨areaIndex (0,2,9),true,(82973/250000)⟩⟩, .regular ⟨.polynomial 11,[261, 6, 235],⟨areaIndex (0,4,7),true,(159801/500000)⟩⟩,
   .regular ⟨.polynomial 12,[252, 248, 18],⟨areaIndex (2,3,4),true,(175637/500000)⟩⟩, .regular ⟨.polynomial 13,[253, 246, 18],⟨areaIndex (2,3,8),true,(313259/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 21, 237],⟨areaIndex (2,5,9),true,(32813/100000)⟩⟩, .regular ⟨.polynomial 28,[5, 22, 4, 251, 27],⟨areaIndex (0,2,7),true,(57143/500000)⟩⟩,
   .regular ⟨.polynomial 34,[33, 23, 252, 1, 28],⟨areaIndex (2,5,7),true,(55223/500000)⟩⟩, .regular ⟨.polynomial 29,[258, 247, 255, 249, 25],⟨areaIndex (3,5,9),true,(12237/125000)⟩⟩,
   .regular ⟨.polynomial 30,[278, 247, 266, 259, 19],⟨areaIndex (0,3,5),true,(20613/200000)⟩⟩, .regular ⟨.polynomial 15,[260, 269, 248, 9, 5, 271, 32],⟨areaIndex (2,5,8),true,(38607/250000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 255, 249, 10, 268, 7, 31],⟨areaIndex (0,3,8),true,(5849/50000)⟩⟩, .regular ⟨.polynomial 19,[8, 244, 253, 28, 38, 249, 229],⟨areaIndex (4,7,9),true,(68713/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(68713/500000)⟩, ⟨areaIndex (0,3,8),true,(5849/50000)⟩, ⟨areaIndex (2,5,8),true,(38607/250000)⟩,
   ⟨areaIndex (0,3,5),true,(20613/200000)⟩, ⟨areaIndex (3,5,9),true,(12237/125000)⟩, ⟨areaIndex (2,5,7),true,(55223/500000)⟩,
   ⟨areaIndex (0,2,7),true,(57143/500000)⟩, ⟨areaIndex (2,5,9),true,(32813/100000)⟩, ⟨areaIndex (2,3,8),true,(313259/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(175637/500000)⟩, ⟨areaIndex (0,4,7),true,(159801/500000)⟩, ⟨areaIndex (0,2,9),true,(82973/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[6, 31, 262],⟨areaIndex (0,2,3),true,(161183/500000)⟩⟩, .regular ⟨.polynomial 22,[7, 270, 30],⟨areaIndex (0,2,9),true,(332071/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 274, 255],⟨areaIndex (0,3,4),true,(15149/50000)⟩⟩, .regular ⟨.polynomial 3,[260, 5, 251],⟨areaIndex (2,4,5),true,(85107/250000)⟩⟩,
   .regular ⟨.polynomial 24,[262, 33, 4],⟨areaIndex (2,4,9),true,(355211/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 34, 250],⟨areaIndex (2,5,9),true,(328231/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3],⟨areaIndex (0,1,3),false,(34851/50000)⟩⟩, .regular ⟨.polynomial 4,[20],⟨areaIndex (0,3,4),false,(326503/500000)⟩⟩,
   .regular ⟨.polynomial 36,[22],⟨areaIndex (1,3,4),false,(893877/1000000)⟩⟩, .regular ⟨.polynomial 5,[5],⟨areaIndex (2,4,9),false,(164893/250000)⟩⟩,
   .regular ⟨.polynomial 5,[5],⟨areaIndex (2,4,5),false,(644789/1000000)⟩⟩, .regular ⟨.polynomial 6,[5],⟨areaIndex (4,5,9),false,(671769/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(671769/1000000)⟩, ⟨areaIndex (2,4,5),false,(644789/1000000)⟩, ⟨areaIndex (2,4,9),false,(164893/250000)⟩,
   ⟨areaIndex (1,3,4),false,(893877/1000000)⟩, ⟨areaIndex (0,3,4),false,(326503/500000)⟩, ⟨areaIndex (0,1,3),false,(34851/50000)⟩,
   ⟨areaIndex (2,5,9),true,(328231/1000000)⟩, ⟨areaIndex (2,4,9),true,(355211/1000000)⟩, ⟨areaIndex (2,4,5),true,(85107/250000)⟩,
   ⟨areaIndex (0,3,4),true,(15149/50000)⟩, ⟨areaIndex (0,2,9),true,(332071/1000000)⟩, ⟨areaIndex (0,2,3),true,(161183/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.support 25 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [22, 4] ⟨areaIndex (0,3,7),true,(14449/125000)⟩, .regular ⟨.polynomial 8,[9],⟨areaIndex (2,3,4),false,(164893/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 279, 1, 39, 12, 281, 274],⟨areaIndex (2,7,9),true,(62449/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[257, 0, 284, 21, 12, 24, 267],⟨areaIndex (3,4,7),true,(165399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[258, 1, 285, 22, 17, 24, 31],⟨areaIndex (3,7,8),true,(3981/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[259, 2, 286, 23, 287, 19, 261],⟨areaIndex (5,7,8),true,(101231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[34, 1, 273, 280, 308, 31, 37],⟨areaIndex (0,1,7),true,(139187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[35, 2, 274, 281, 301, 22, 289],⟨areaIndex (0,5,7),true,(94569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 268, 22, 277, 9],⟨areaIndex (2,5,8),false,(458789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[11, 21, 6, 279, 33, 19],⟨areaIndex (0,2,7),true,(57241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[12, 22, 7, 280, 18, 16],⟨areaIndex (2,5,7),true,(13843/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[13, 23, 8, 281, 12, 11],⟨areaIndex (4,5,7),false,(26947/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(26947/50000)⟩, ⟨areaIndex (2,5,7),true,(13843/125000)⟩, ⟨areaIndex (0,2,7),true,(57241/500000)⟩,
   ⟨areaIndex (2,5,8),false,(458789/1000000)⟩, ⟨areaIndex (0,5,7),true,(94569/1000000)⟩, ⟨areaIndex (0,1,7),true,(139187/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(101231/1000000)⟩, ⟨areaIndex (3,7,8),true,(3981/31250)⟩, ⟨areaIndex (3,4,7),true,(165399/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(62449/500000)⟩, ⟨areaIndex (2,3,4),false,(164893/250000)⟩, ⟨areaIndex (0,3,7),true,(14449/125000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[264, 272, 275, 277, 37, 38, 311],⟨areaIndex (0,1,8),true,(67767/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[265, 273, 276, 278, 24, 37, 307],⟨areaIndex (0,2,8),true,(17161/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[266, 274, 277, 279, 13, 36, 6],⟨areaIndex (0,7,8),true,(107/800)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[267, 275, 278, 280, 13, 257],⟨areaIndex (2,3,8),false,(596409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 10, 274, 276, 280, 32, 278],⟨areaIndex (3,8,9),true,(23461/250000)⟩⟩, .support 35 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (20164/15625)⟩ [42, 20] ⟨areaIndex (0,1,4),true,(26661/250000)⟩,
   .regular ⟨.polynomial 9,[11, 17, 295],⟨areaIndex (0,1,3),true,(347779/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 303, 288],⟨areaIndex (0,2,4),true,(35761/100000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 301, 17],⟨areaIndex (0,2,9),true,(16619/50000)⟩⟩, .regular ⟨.polynomial 11,[305, 6, 279],⟨areaIndex (0,4,7),true,(1279/4000)⟩⟩,
   .regular ⟨.polynomial 12,[296, 292, 18],⟨areaIndex (2,3,4),true,(351399/1000000)⟩⟩, .regular ⟨.polynomial 13,[297, 290, 18],⟨areaIndex (2,3,8),true,(19587/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(19587/62500)⟩, ⟨areaIndex (2,3,4),true,(351399/1000000)⟩, ⟨areaIndex (0,4,7),true,(1279/4000)⟩,
   ⟨areaIndex (0,2,9),true,(16619/50000)⟩, ⟨areaIndex (0,2,4),true,(35761/100000)⟩, ⟨areaIndex (0,1,3),true,(347779/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(26661/250000)⟩, ⟨areaIndex (3,8,9),true,(23461/250000)⟩, ⟨areaIndex (2,3,8),false,(596409/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(107/800)⟩, ⟨areaIndex (0,2,8),true,(17161/100000)⟩, ⟨areaIndex (0,1,8),true,(67767/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 33,[13, 21, 281],⟨areaIndex (2,5,9),true,(164321/500000)⟩⟩, .regular ⟨.polynomial 28,[5, 22, 4, 295, 27],⟨areaIndex (0,2,7),true,(114583/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 23, 296, 1, 28],⟨areaIndex (2,5,7),true,(55401/500000)⟩⟩, .regular ⟨.polynomial 29,[302, 291, 299, 293, 25],⟨areaIndex (3,5,9),true,(9799/100000)⟩⟩,
   .regular ⟨.polynomial 30,[322, 291, 310, 303, 19],⟨areaIndex (0,3,5),true,(103171/1000000)⟩⟩, .regular ⟨.polynomial 15,[304, 313, 292, 9, 5, 315, 33],⟨areaIndex (2,5,8),true,(154803/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 299, 293, 10, 312, 7, 31],⟨areaIndex (0,3,8),true,(117143/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 288, 297, 28, 39, 293, 273],⟨areaIndex (4,7,9),true,(137567/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 31, 306],⟨areaIndex (0,2,3),true,(12927/40000)⟩⟩, .regular ⟨.polynomial 22,[7, 314, 30],⟨areaIndex (0,2,9),true,(332481/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 318, 299],⟨areaIndex (0,3,4),true,(303143/1000000)⟩⟩, .regular ⟨.polynomial 3,[304, 5, 295],⟨areaIndex (2,4,5),true,(340803/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(340803/1000000)⟩, ⟨areaIndex (0,3,4),true,(303143/1000000)⟩, ⟨areaIndex (0,2,9),true,(332481/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(12927/40000)⟩, ⟨areaIndex (4,7,9),true,(137567/1000000)⟩, ⟨areaIndex (0,3,8),true,(117143/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(154803/1000000)⟩, ⟨areaIndex (0,3,5),true,(103171/1000000)⟩, ⟨areaIndex (3,5,9),true,(9799/100000)⟩,
   ⟨areaIndex (2,5,7),true,(55401/500000)⟩, ⟨areaIndex (0,2,7),true,(114583/1000000)⟩, ⟨areaIndex (2,5,9),true,(164321/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 24,[306, 33, 4],⟨areaIndex (2,4,9),true,(71093/200000)⟩⟩, .regular ⟨.polynomial 32,[10, 34, 294],⟨areaIndex (2,5,9),true,(3287/10000)⟩⟩,
   .regular ⟨.polynomial 4,[3],⟨areaIndex (0,1,3),false,(696857/1000000)⟩⟩, .regular ⟨.polynomial 4,[20],⟨areaIndex (0,3,4),false,(652221/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[4],⟨areaIndex (2,4,9),false,(659197/1000000)⟩⟩, .regular ⟨.polynomial 5,[4],⟨areaIndex (2,4,5),false,(128907/200000)⟩⟩,
   .regular ⟨.polynomial 6,[4],⟨areaIndex (4,5,9),false,(6713/10000)⟩⟩, .support 25 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [21, 3] ⟨areaIndex (0,3,7),true,(115891/1000000)⟩,
   .regular ⟨.polynomial 8,[8],⟨areaIndex (2,3,4),false,(659197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 322, 1, 38, 11, 324, 317],⟨areaIndex (2,7,9),true,(781/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[300, 0, 327, 20, 11, 23, 310],⟨areaIndex (3,4,7),true,(20683/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[301, 1, 328, 21, 16, 23, 30],⟨areaIndex (3,7,8),true,(127459/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(127459/1000000)⟩, ⟨areaIndex (3,4,7),true,(20683/125000)⟩, ⟨areaIndex (2,7,9),true,(781/6250)⟩,
   ⟨areaIndex (2,3,4),false,(659197/1000000)⟩, ⟨areaIndex (0,3,7),true,(115891/1000000)⟩, ⟨areaIndex (4,5,9),false,(6713/10000)⟩,
   ⟨areaIndex (2,4,5),false,(128907/200000)⟩, ⟨areaIndex (2,4,9),false,(659197/1000000)⟩, ⟨areaIndex (0,3,4),false,(652221/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(696857/1000000)⟩, ⟨areaIndex (2,5,9),true,(3287/10000)⟩, ⟨areaIndex (2,4,9),true,(71093/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[302, 2, 329, 22, 330, 18, 304],⟨areaIndex (5,7,8),true,(101281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[33, 1, 316, 323, 351, 30, 36],⟨areaIndex (0,1,7),true,(871/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[34, 2, 317, 324, 344, 21, 332],⟨areaIndex (0,5,7),true,(18917/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 311, 21, 320, 9],⟨areaIndex (2,5,8),false,(91707/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[11, 20, 6, 322, 32, 18],⟨areaIndex (0,2,7),true,(14337/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[12, 21, 7, 323, 11, 10],⟨areaIndex (4,5,7),false,(538461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[306, 314, 317, 319, 35, 36, 353],⟨areaIndex (0,1,8),true,(67871/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[307, 315, 318, 320, 22, 35, 349],⟨areaIndex (0,2,8),true,(42947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[308, 316, 319, 321, 12, 34, 5],⟨areaIndex (0,7,8),true,(16729/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[309, 317, 320, 322, 12, 299],⟨areaIndex (2,3,8),false,(596349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 9, 316, 318, 322, 30, 320],⟨areaIndex (3,8,9),true,(93861/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 15, 336],⟨areaIndex (0,1,3),true,(348251/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(348251/1000000)⟩, ⟨areaIndex (3,8,9),true,(93861/1000000)⟩, ⟨areaIndex (2,3,8),false,(596349/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(16729/125000)⟩, ⟨areaIndex (0,2,8),true,(42947/250000)⟩, ⟨areaIndex (0,1,8),true,(67871/500000)⟩,
   ⟨areaIndex (4,5,7),false,(538461/1000000)⟩, ⟨areaIndex (0,2,7),true,(14337/125000)⟩, ⟨areaIndex (2,5,8),false,(91707/200000)⟩,
   ⟨areaIndex (0,5,7),true,(18917/200000)⟩, ⟨areaIndex (0,1,7),true,(871/6250)⟩, ⟨areaIndex (5,7,8),true,(101281/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 10,[4, 344, 329],⟨areaIndex (0,2,4),true,(89447/250000)⟩⟩, .regular ⟨.polynomial 26,[8, 342, 15],⟨areaIndex (0,2,9),true,(20791/62500)⟩⟩,
   .regular ⟨.polynomial 11,[346, 5, 320],⟨areaIndex (0,4,7),true,(39979/125000)⟩⟩, .regular ⟨.polynomial 12,[337, 333, 16],⟨areaIndex (2,3,4),true,(43933/125000)⟩⟩,
   .regular ⟨.polynomial 13,[338, 331, 16],⟨areaIndex (2,3,8),true,(313459/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 19, 3, 335, 24],⟨areaIndex (0,2,7),true,(22951/200000)⟩⟩,
   .regular ⟨.polynomial 30,[360, 329, 348, 341, 14],⟨areaIndex (0,3,5),true,(25807/250000)⟩⟩, .regular ⟨.polynomial 17,[0, 336, 330, 6, 349, 3, 25],⟨areaIndex (0,3,8),true,(7327/62500)⟩⟩,
   .regular ⟨.polynomial 22,[2, 349, 22],⟨areaIndex (0,2,9),true,(66543/200000)⟩⟩, .regular ⟨.polynomial 23,[1, 353, 334],⟨areaIndex (0,3,4),true,(4738/15625)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (0,1,3),false,(10887/15625)⟩⟩, .regular ⟨.polynomial 4,[11],⟨areaIndex (0,3,4),false,(651749/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(651749/1000000)⟩, ⟨areaIndex (0,1,3),false,(10887/15625)⟩, ⟨areaIndex (0,3,4),true,(4738/15625)⟩,
   ⟨areaIndex (0,2,9),true,(66543/200000)⟩, ⟨areaIndex (0,3,8),true,(7327/62500)⟩, ⟨areaIndex (0,3,5),true,(25807/250000)⟩,
   ⟨areaIndex (0,2,7),true,(22951/200000)⟩, ⟨areaIndex (2,3,8),true,(313459/1000000)⟩, ⟨areaIndex (2,3,4),true,(43933/125000)⟩,
   ⟨areaIndex (0,4,7),true,(39979/125000)⟩, ⟨areaIndex (0,2,9),true,(20791/62500)⟩, ⟨areaIndex (0,2,4),true,(89447/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.support 25 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [9, 0] ⟨areaIndex (0,3,7),true,(29017/250000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[2, 350, 0, 23, 4, 352, 345],⟨areaIndex (2,7,9),true,(24999/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[328, 0, 355, 8, 6, 9, 15],⟨areaIndex (3,7,8),true,(127497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[17, 0, 342, 349, 377, 15, 20],⟨areaIndex (0,1,7),true,(139471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[18, 1, 343, 350, 370, 9, 358],⟨areaIndex (0,5,7),true,(18919/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[329, 337, 340, 342, 4, 14, 0],⟨areaIndex (0,7,8),true,(3347/25000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 5, 355],⟨areaIndex (0,1,3),true,(348539/1000000)⟩⟩, .regular ⟨.polynomial 11,[363, 1, 337],⟨areaIndex (0,4,7),true,(7997/25000)⟩⟩,
   .regular ⟨.polynomial 4,[1],⟨areaIndex (0,3,4),false,(651461/1000000)⟩⟩, .support 25 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [1, 0] ⟨areaIndex (0,3,7),true,(4647/40000)⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(4647/40000)⟩, ⟨areaIndex (0,3,4),false,(651461/1000000)⟩, ⟨areaIndex (0,4,7),true,(7997/25000)⟩,
   ⟨areaIndex (0,1,3),true,(348539/1000000)⟩, ⟨areaIndex (0,7,8),true,(3347/25000)⟩, ⟨areaIndex (0,5,7),true,(18919/200000)⟩,
   ⟨areaIndex (0,1,7),true,(139471/1000000)⟩, ⟨areaIndex (3,7,8),true,(127497/1000000)⟩, ⟨areaIndex (2,7,9),true,(24999/200000)⟩,
   ⟨areaIndex (0,3,7),true,(29017/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(4647/40000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩]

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
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmpStage0
