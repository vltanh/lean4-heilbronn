module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((226591/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((226591/500000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198337/1000000),(788577/1000000)), ((170891/1000000),(187473/250000)), ((21133/200000),(118871/200000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(257763/500000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,4),false,(149952514009/200000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(186487225859/250000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (149952514009/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (186487225859/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation4 : Relation := .fan (2,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 0 3 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 7 0 4 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 8 0 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 0 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,2,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,4,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,3,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,3,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,4,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,1,2,7,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 7 0 3 4 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 8 1 3 7 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 4 9 0 3 5 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 7 8 0 2 4 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 8 2 3 4 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,1,3,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,2,4,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,7,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,3,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,4,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (2,3,8) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 0 4 2 3 5 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 7 0 3 4 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,4,7,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,4,7,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,7,8,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (2,4,8,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 15],⟨areaIndex (0,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 8],⟨areaIndex (4,7,8),false,(280287/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 42, 19],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 43, 37],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 21, 13],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 5,[53, 39, 51, 45, 8],⟨areaIndex (0,2,8),true,(114911/500000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 23, 46, 25, 11],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 7,[47, 23, 46, 24, 12],⟨areaIndex (4,8,9),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 1, 27, 19, 8],⟨areaIndex (2,5,8),true,(2869/15625)⟩⟩, .regular ⟨.polynomial 9,[30, 2, 26, 20, 4],⟨areaIndex (3,4,8),true,(107117/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 27, 21, 58, 47, 34, 11],⟨areaIndex (0,3,8),true,(115137/1000000)⟩⟩, .regular ⟨.polynomial 11,[51, 25, 45, 29, 50, 26, 7],⟨areaIndex (0,2,7),true,(1951/10000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(1951/10000)⟩, ⟨areaIndex (0,3,8),true,(115137/1000000)⟩, ⟨areaIndex (3,4,8),true,(107117/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(2869/15625)⟩, ⟨areaIndex (4,8,9),true,(114723/500000)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩,
   ⟨areaIndex (0,2,8),true,(114911/500000)⟩, ⟨areaIndex (2,5,8),false,(509577/1000000)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (4,7,8),false,(280287/1000000)⟩, ⟨areaIndex (0,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[24, 49, 51, 23, 55, 5, 16],⟨areaIndex (5,8,9),true,(34127/250000)⟩⟩, .regular ⟨.polynomial 13,[61, 20, 30, 48, 53, 27, 10],⟨areaIndex (4,7,9),true,(194549/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 8, 54],⟨areaIndex (2,4,8),false,(111751/200000)⟩⟩, .regular ⟨.polynomial 15,[4, 55, 5],⟨areaIndex (0,3,4),true,(157627/500000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 19, 8],⟨areaIndex (0,8,9),false,(557691/1000000)⟩⟩, .regular ⟨.polynomial 17,[45, 43, 3],⟨areaIndex (1,4,9),true,(380549/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 29, 11],⟨areaIndex (3,4,5),true,(302761/1000000)⟩⟩, .regular ⟨.polynomial 18,[19, 30, 12],⟨areaIndex (3,4,8),false,(388391/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 12, 7],⟨areaIndex (4,5,9),true,(234299/500000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,1,3),false,(342373/500000)⟩⟩,
   .regular ⟨.polynomial 21,[52],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 22,[42],⟨areaIndex (2,4,9),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(342373/500000)⟩,
   ⟨areaIndex (4,5,9),true,(234299/500000)⟩, ⟨areaIndex (3,4,8),false,(388391/1000000)⟩, ⟨areaIndex (3,4,5),true,(302761/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(380549/1000000)⟩, ⟨areaIndex (0,8,9),false,(557691/1000000)⟩, ⟨areaIndex (0,3,4),true,(157627/500000)⟩,
   ⟨areaIndex (2,4,8),false,(111751/200000)⟩, ⟨areaIndex (4,7,9),true,(194549/1000000)⟩, ⟨areaIndex (5,8,9),true,(34127/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (2,5,9),false,(265701/500000)⟩⟩, .regular ⟨.polynomial 24,[37],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .support 25 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [39, 9] ⟨areaIndex (0,2,9),true,(63451/500000)⟩, .support 26 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [40, 12] ⟨areaIndex (2,4,9),true,(31653/250000)⟩,
   .regular ⟨.polynomial 27,[9],⟨areaIndex (2,3,5),false,(697239/1000000)⟩⟩, .regular ⟨.polynomial 28,[48],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[36, 52, 74, 18, 67, 21, 41],⟨areaIndex (5,7,8),true,(10237/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[36, 49, 72, 19, 74, 51, 43],⟨areaIndex (3,7,9),true,(112621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[37, 49, 72, 26, 5, 35],⟨areaIndex (0,8,9),false,(247679/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[38, 50, 73, 27, 11, 66, 35],⟨areaIndex (1,3,8),false,(640281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[39, 51, 74, 28, 81, 35],⟨areaIndex (2,5,8),false,(96029/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[40, 52, 75, 29, 19, 59],⟨areaIndex (3,4,8),true,(112263/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(112263/1000000)⟩, ⟨areaIndex (2,5,8),false,(96029/200000)⟩, ⟨areaIndex (1,3,8),false,(640281/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(247679/500000)⟩, ⟨areaIndex (3,7,9),true,(112621/1000000)⟩, ⟨areaIndex (5,7,8),true,(10237/100000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(697239/1000000)⟩, ⟨areaIndex (2,4,9),true,(31653/250000)⟩,
   ⟨areaIndex (0,2,9),true,(63451/500000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(265701/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[41, 53, 76, 30, 75, 8],⟨areaIndex (4,8,9),true,(7281/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[40, 23, 72, 78, 87, 69, 68],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[41, 1, 72, 78, 88, 70, 69],⟨areaIndex (1,2,8),true,(151961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[42, 2, 73, 79, 44, 11],⟨areaIndex (2,4,8),false,(49559/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[7, 47, 75, 76, 24, 4, 52],⟨areaIndex (3,4,7),true,(138343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 51, 68, 70, 72, 61, 54],⟨areaIndex (2,7,9),true,(7501/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[43, 35, 33, 59, 18, 17],⟨areaIndex (2,8,9),false,(422583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 51, 58, 61, 13, 23],⟨areaIndex (3,4,7),false,(300047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[1, 51, 2, 59, 92, 84, 83],⟨areaIndex (0,4,7),true,(35753/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,8, true⟩,[2, 52, 3, 60, 6, 70],⟨areaIndex (1,7,8),true,(94843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[3, 53, 4, 61, 63, 9],⟨areaIndex (4,7,8),true,(28169/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[4, 54, 5, 62, 23, 43],⟨areaIndex (4,7,9),false,(21989/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(21989/62500)⟩, ⟨areaIndex (4,7,8),true,(28169/250000)⟩, ⟨areaIndex (1,7,8),true,(94843/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(35753/100000)⟩, ⟨areaIndex (3,4,7),false,(300047/1000000)⟩, ⟨areaIndex (2,8,9),false,(422583/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(7501/62500)⟩, ⟨areaIndex (3,4,7),true,(138343/1000000)⟩, ⟨areaIndex (2,4,8),false,(49559/100000)⟩,
   ⟨areaIndex (1,2,8),true,(151961/1000000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (4,8,9),true,(7281/31250)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[48, 41, 59, 12, 92, 3, 86],⟨areaIndex (0,7,8),true,(67561/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[49, 42, 60, 13, 19, 20],⟨areaIndex (2,3,8),false,(1281/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[50, 43, 61, 14, 62, 24],⟨areaIndex (4,8,9),false,(63389/125000)⟩⟩, .regular ⟨.polynomial 0,[2, 66],⟨areaIndex (0,2,4),true,(183743/250000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 59],⟨areaIndex (0,4,9),true,(356263/500000)⟩⟩, .regular ⟨.polynomial 29,[68, 22],⟨areaIndex (2,4,5),true,(35111/50000)⟩⟩,
   .regular ⟨.polynomial 30,[43, 94, 18],⟨areaIndex (0,3,4),true,(801/2500)⟩⟩, .regular ⟨.polynomial 31,[99, 90, 23],⟨areaIndex (0,3,9),true,(298621/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 91, 63],⟨areaIndex (0,8,9),true,(160561/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 85, 75],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[87, 86, 17],⟨areaIndex (1,3,4),true,(324343/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 85, 66],⟨areaIndex (1,8,9),true,(280843/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(280843/1000000)⟩, ⟨areaIndex (1,3,4),true,(324343/1000000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(160561/500000)⟩, ⟨areaIndex (0,3,9),true,(298621/1000000)⟩, ⟨areaIndex (0,3,4),true,(801/2500)⟩,
   ⟨areaIndex (2,4,5),true,(35111/50000)⟩, ⟨areaIndex (0,4,9),true,(356263/500000)⟩, ⟨areaIndex (0,2,4),true,(183743/250000)⟩,
   ⟨areaIndex (4,8,9),false,(63389/125000)⟩, ⟨areaIndex (2,3,8),false,(1281/2500)⟩, ⟨areaIndex (0,7,8),true,(67561/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[78, 75, 13],⟨areaIndex (2,4,8),true,(74669/250000)⟩⟩, .regular ⟨.polynomial 37,[76, 19, 68],⟨areaIndex (2,8,9),true,(9563/31250)⟩⟩,
   .regular ⟨.polynomial 38,[26, 73, 55],⟨areaIndex (3,4,5),true,(307907/1000000)⟩⟩, .regular ⟨.polynomial 39,[113, 105, 112, 11, 40],⟨areaIndex (0,2,5),true,(53399/500000)⟩⟩,
   .regular ⟨.polynomial 40,[69, 35, 0, 88, 10],⟨areaIndex (0,2,3),false,(428657/500000)⟩⟩, .regular ⟨.polynomial 41,[7, 85, 96, 89, 41],⟨areaIndex (1,2,3),true,(63379/500000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 5, 106, 90, 71],⟨areaIndex (3,4,8),true,(121043/1000000)⟩⟩, .regular ⟨.polynomial 6,[109, 6, 107, 13, 72],⟨areaIndex (4,5,8),true,(105587/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[108, 40, 15, 7, 73],⟨areaIndex (4,8,9),true,(127379/500000)⟩⟩, .regular ⟨.polynomial 43,[15, 81, 41, 6, 43],⟨areaIndex (2,3,4),true,(66247/500000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 81, 107, 93, 35],⟨areaIndex (0,3,5),true,(50627/500000)⟩⟩, .regular ⟨.polynomial 8,[94, 3, 17, 82, 71],⟨areaIndex (2,5,8),true,(187021/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(187021/1000000)⟩, ⟨areaIndex (0,3,5),true,(50627/500000)⟩, ⟨areaIndex (2,3,4),true,(66247/500000)⟩,
   ⟨areaIndex (4,8,9),true,(127379/500000)⟩, ⟨areaIndex (4,5,8),true,(105587/1000000)⟩, ⟨areaIndex (3,4,8),true,(121043/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(63379/500000)⟩, ⟨areaIndex (0,2,3),false,(428657/500000)⟩, ⟨areaIndex (0,2,5),true,(53399/500000)⟩,
   ⟨areaIndex (3,4,5),true,(307907/1000000)⟩, ⟨areaIndex (2,8,9),true,(9563/31250)⟩, ⟨areaIndex (2,4,8),true,(74669/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[116, 100, 27, 101, 28],⟨areaIndex (0,1,7),true,(69821/500000)⟩⟩, .regular ⟨.polynomial 46,[34, 80, 13, 88, 30],⟨areaIndex (1,7,8),true,(95249/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 81, 89, 5, 31],⟨areaIndex (4,7,8),true,(121797/1000000)⟩⟩, .regular ⟨.polynomial 48,[106, 87, 57, 95, 51],⟨areaIndex (1,3,9),true,(143921/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[96, 7, 14, 88, 52],⟨areaIndex (3,8,9),true,(170431/1000000)⟩⟩, .regular ⟨.polynomial 50,[22, 35, 89, 65, 21, 95, 80],⟨areaIndex (2,3,7),true,(95859/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[118, 36, 21, 96, 25, 93, 27],⟨areaIndex (0,2,7),true,(52893/250000)⟩⟩, .regular ⟨.polynomial 51,[108, 17, 47, 40, 3, 94, 29],⟨areaIndex (1,7,9),true,(57531/500000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 11, 91, 27, 117, 92, 54],⟨areaIndex (0,3,8),true,(127943/1000000)⟩⟩, .regular ⟨.polynomial 53,[29, 88, 28, 96, 57, 80, 79],⟨areaIndex (0,2,9),true,(172711/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[12, 89, 94, 97, 102, 7, 58],⟨areaIndex (3,7,8),true,(105549/1000000)⟩⟩, .regular ⟨.polynomial 13,[31, 90, 22, 118, 123, 41, 35],⟨areaIndex (0,2,8),true,(60991/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(60991/200000)⟩, ⟨areaIndex (3,7,8),true,(105549/1000000)⟩, ⟨areaIndex (0,2,9),true,(172711/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(127943/1000000)⟩, ⟨areaIndex (1,7,9),true,(57531/500000)⟩, ⟨areaIndex (0,2,7),true,(52893/250000)⟩,
   ⟨areaIndex (2,3,7),true,(95859/1000000)⟩, ⟨areaIndex (3,8,9),true,(170431/1000000)⟩, ⟨areaIndex (1,3,9),true,(143921/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(121797/1000000)⟩, ⟨areaIndex (1,7,8),true,(95249/1000000)⟩, ⟨areaIndex (0,1,7),true,(69821/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[32, 91, 23, 119, 124, 42, 81],⟨areaIndex (4,7,9),true,(52637/250000)⟩⟩, .regular ⟨.polynomial 55,[12, 129, 114],⟨areaIndex (0,1,3),true,(162821/500000)⟩⟩,
   .regular ⟨.polynomial 14,[91, 2, 126],⟨areaIndex (2,4,8),false,(241811/500000)⟩⟩, .regular ⟨.polynomial 56,[92, 34, 63],⟨areaIndex (0,2,9),false,(475051/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 128, 21],⟨areaIndex (0,3,4),true,(170993/500000)⟩⟩, .regular ⟨.polynomial 16,[129, 92, 32],⟨areaIndex (4,8,9),false,(93203/200000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 10, 97],⟨areaIndex (1,8,9),true,(303311/1000000)⟩⟩, .regular ⟨.polynomial 58,[13, 106, 8],⟨areaIndex (2,3,8),true,(36801/125000)⟩⟩,
   .regular ⟨.polynomial 59,[110, 107, 17],⟨areaIndex (2,4,8),true,(307797/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (0,1,3),false,(329007/500000)⟩⟩,
   .regular ⟨.polynomial 20,[8],⟨areaIndex (0,3,4),false,(337179/500000)⟩⟩, .regular ⟨.polynomial 21,[36],⟨areaIndex (0,1,4),false,(675657/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(675657/1000000)⟩, ⟨areaIndex (0,3,4),false,(337179/500000)⟩, ⟨areaIndex (0,1,3),false,(329007/500000)⟩,
   ⟨areaIndex (2,4,8),true,(307797/1000000)⟩, ⟨areaIndex (2,3,8),true,(36801/125000)⟩, ⟨areaIndex (1,8,9),true,(303311/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(93203/200000)⟩, ⟨areaIndex (0,3,4),true,(170993/500000)⟩, ⟨areaIndex (0,2,9),false,(475051/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(241811/500000)⟩, ⟨areaIndex (0,1,3),true,(162821/500000)⟩, ⟨areaIndex (4,7,9),true,(52637/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[42],⟨areaIndex (2,4,9),false,(14889/50000)⟩⟩, .support 26 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [35, 10] ⟨areaIndex (2,4,9),true,(161347/1000000)⟩,
   .regular ⟨.polynomial 28,[28],⟨areaIndex (2,4,5),false,(433753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[34, 21, 143, 20, 136, 27, 110],⟨areaIndex (5,7,8),true,(103199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[105, 118, 55, 21, 44, 120, 112],⟨areaIndex (3,7,9),true,(114691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[106, 8, 141, 17, 106],⟨areaIndex (0,2,8),false,(24039/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[107, 9, 142, 18, 20, 105],⟨areaIndex (0,8,9),false,(18471/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[108, 10, 143, 19, 9, 37, 105],⟨areaIndex (1,3,8),false,(625263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[109, 11, 144, 20, 40, 5],⟨areaIndex (2,5,8),false,(435819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[110, 12, 145, 21, 16, 35],⟨areaIndex (3,4,8),true,(133379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[111, 13, 146, 22, 148, 52],⟨areaIndex (4,5,8),true,(106549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[112, 14, 147, 23, 54, 9],⟨areaIndex (4,8,9),true,(132897/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(132897/500000)⟩, ⟨areaIndex (4,5,8),true,(106549/1000000)⟩, ⟨areaIndex (3,4,8),true,(133379/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(435819/1000000)⟩, ⟨areaIndex (1,3,8),false,(625263/1000000)⟩, ⟨areaIndex (0,8,9),false,(18471/40000)⟩,
   ⟨areaIndex (0,2,8),false,(24039/50000)⟩, ⟨areaIndex (3,7,9),true,(114691/1000000)⟩, ⟨areaIndex (5,7,8),true,(103199/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(433753/500000)⟩, ⟨areaIndex (2,4,9),true,(161347/1000000)⟩, ⟨areaIndex (2,4,9),false,(14889/50000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[111, 23, 143, 63, 158, 50, 139],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[112, 1, 52, 149, 159, 51, 140],⟨areaIndex (1,2,8),true,(168033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[113, 2, 53, 150, 115, 12],⟨areaIndex (2,4,8),false,(449729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[114, 3, 54, 151, 23, 14],⟨areaIndex (2,8,9),false,(360177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[9, 119, 147, 63, 23, 6, 124],⟨areaIndex (3,4,7),true,(151277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, true⟩,[10, 120, 148, 64, 153, 23],⟨areaIndex (4,7,8),false,(129789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[10, 31, 40, 143, 145, 134, 52],⟨areaIndex (2,7,9),true,(124683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[4, 40, 130, 133, 13, 155],⟨areaIndex (0,7,8),false,(262707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, true⟩,[4, 123, 1, 131, 14, 28],⟨areaIndex (0,2,7),false,(355161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[5, 124, 2, 132, 65, 157, 64],⟨areaIndex (0,4,7),true,(209363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[6, 125, 3, 133, 34, 61],⟨areaIndex (0,7,8),true,(161657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,8, true⟩,[7, 126, 4, 134, 9, 28],⟨areaIndex (1,7,8),true,(15213/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(15213/125000)⟩, ⟨areaIndex (0,7,8),true,(161657/1000000)⟩, ⟨areaIndex (0,4,7),true,(209363/500000)⟩,
   ⟨areaIndex (0,2,7),false,(355161/1000000)⟩, ⟨areaIndex (0,7,8),false,(262707/1000000)⟩, ⟨areaIndex (2,7,9),true,(124683/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(129789/500000)⟩, ⟨areaIndex (3,4,7),true,(151277/1000000)⟩, ⟨areaIndex (2,8,9),false,(360177/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(449729/1000000)⟩, ⟨areaIndex (1,2,8),true,(168033/1000000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[8, 127, 5, 135, 28, 43],⟨areaIndex (3,7,8),true,(15003/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[9, 128, 6, 136, 28, 13],⟨areaIndex (4,7,8),true,(18513/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[10, 129, 7, 137, 25, 32],⟨areaIndex (4,7,9),false,(37781/125000)⟩⟩, .regular ⟨.polynomial 0,[4, 138],⟨areaIndex (0,2,4),true,(761507/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 131],⟨areaIndex (0,4,9),true,(373977/500000)⟩⟩, .regular ⟨.polynomial 29,[140, 25],⟨areaIndex (2,4,5),true,(703049/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[45, 166, 20],⟨areaIndex (0,3,4),true,(177161/500000)⟩⟩, .regular ⟨.polynomial 31,[171, 162, 26],⟨areaIndex (0,3,9),true,(300691/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 163, 135],⟨areaIndex (0,8,9),true,(347657/1000000)⟩⟩, .regular ⟨.polynomial 33,[20, 157, 147],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 50, 137],⟨areaIndex (1,8,9),true,(164883/500000)⟩⟩, .regular ⟨.polynomial 60,[53, 146, 10],⟨areaIndex (2,3,8),true,(308883/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(308883/1000000)⟩, ⟨areaIndex (1,8,9),true,(164883/500000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,8,9),true,(347657/1000000)⟩, ⟨areaIndex (0,3,9),true,(300691/1000000)⟩, ⟨areaIndex (0,3,4),true,(177161/500000)⟩,
   ⟨areaIndex (2,4,5),true,(703049/1000000)⟩, ⟨areaIndex (0,4,9),true,(373977/500000)⟩, ⟨areaIndex (0,2,4),true,(761507/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(37781/125000)⟩, ⟨areaIndex (4,7,8),true,(18513/125000)⟩, ⟨areaIndex (3,7,8),true,(15003/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 36,[150, 147, 10],⟨areaIndex (2,4,8),true,(41763/125000)⟩⟩, .regular ⟨.polynomial 37,[148, 18, 140],⟨areaIndex (2,8,9),true,(310683/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 145, 27],⟨areaIndex (3,4,5),true,(5202/15625)⟩⟩, .regular ⟨.polynomial 39,[185, 177, 184, 11, 39],⟨areaIndex (0,2,5),true,(117617/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 156, 167, 66, 39],⟨areaIndex (1,2,3),true,(1353/10000)⟩⟩, .regular ⟨.polynomial 6,[179, 4, 177, 11, 142],⟨areaIndex (4,5,8),true,(27353/250000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 150, 40, 3, 112],⟨areaIndex (2,3,4),true,(37827/250000)⟩⟩, .regular ⟨.polynomial 44,[3, 150, 176, 162, 34],⟨areaIndex (0,3,5),true,(113861/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[22, 155, 21, 158, 23],⟨areaIndex (4,7,8),true,(6079/40000)⟩⟩, .regular ⟨.polynomial 62,[23, 148, 176, 0, 18],⟨areaIndex (0,7,8),true,(175601/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[160, 41, 27, 29, 19],⟨areaIndex (2,3,7),true,(48847/500000)⟩⟩, .regular ⟨.polynomial 64,[183, 9, 14, 10, 41],⟨areaIndex (4,8,9),true,(301691/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(301691/1000000)⟩, ⟨areaIndex (2,3,7),true,(48847/500000)⟩, ⟨areaIndex (0,7,8),true,(175601/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6079/40000)⟩, ⟨areaIndex (0,3,5),true,(113861/1000000)⟩, ⟨areaIndex (2,3,4),true,(37827/250000)⟩,
   ⟨areaIndex (4,5,8),true,(27353/250000)⟩, ⟨areaIndex (1,2,3),true,(1353/10000)⟩, ⟨areaIndex (0,2,5),true,(117617/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(5202/15625)⟩, ⟨areaIndex (2,8,9),true,(310683/1000000)⟩, ⟨areaIndex (2,4,8),true,(41763/125000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 46,[34, 151, 13, 159, 32],⟨areaIndex (1,7,8),true,(64267/500000)⟩⟩, .regular ⟨.polynomial 47,[12, 152, 160, 1, 33],⟨areaIndex (4,7,8),true,(82083/500000)⟩⟩,
   .regular ⟨.polynomial 65,[169, 186, 157, 22, 14, 188, 51],⟨areaIndex (2,5,8),true,(204981/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 14, 158, 23, 184, 8, 48],⟨areaIndex (0,3,8),true,(35427/250000)⟩⟩,
   .regular ⟨.polynomial 66,[21, 163, 188, 5, 0, 166, 31],⟨areaIndex (3,4,8),true,(38867/250000)⟩⟩, .regular ⟨.polynomial 11,[189, 34, 20, 167, 24, 164, 32],⟨areaIndex (4,8,9),true,(319537/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 0, 161, 25, 187, 162, 124],⟨areaIndex (0,3,8),true,(7279/50000)⟩⟩, .regular ⟨.polynomial 12,[163, 188, 26, 162, 23, 13, 56],⟨areaIndex (5,8,9),true,(164761/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[28, 159, 27, 167, 55, 36, 38],⟨areaIndex (0,2,9),true,(23943/100000)⟩⟩, .regular ⟨.polynomial 54,[14, 160, 165, 168, 173, 7, 56],⟨areaIndex (3,7,8),true,(12757/100000)⟩⟩,
   .regular ⟨.polynomial 13,[30, 161, 21, 189, 194, 39, 31],⟨areaIndex (0,2,8),true,(375477/1000000)⟩⟩, .regular ⟨.polynomial 13,[31, 162, 22, 190, 195, 40, 53],⟨areaIndex (4,7,9),true,(14753/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(14753/62500)⟩, ⟨areaIndex (0,2,8),true,(375477/1000000)⟩, ⟨areaIndex (3,7,8),true,(12757/100000)⟩,
   ⟨areaIndex (0,2,9),true,(23943/100000)⟩, ⟨areaIndex (5,8,9),true,(164761/1000000)⟩, ⟨areaIndex (0,3,8),true,(7279/50000)⟩,
   ⟨areaIndex (4,8,9),true,(319537/1000000)⟩, ⟨areaIndex (3,4,8),true,(38867/250000)⟩, ⟨areaIndex (0,3,8),true,(35427/250000)⟩,
   ⟨areaIndex (2,5,8),true,(204981/1000000)⟩, ⟨areaIndex (4,7,8),true,(82083/500000)⟩, ⟨areaIndex (1,7,8),true,(64267/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 14,[1, 196, 23],⟨areaIndex (0,2,4),true,(802581/1000000)⟩⟩, .regular ⟨.polynomial 14,[162, 2, 197],⟨areaIndex (2,4,8),false,(4131/10000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 198, 9],⟨areaIndex (0,3,4),true,(6157/15625)⟩⟩, .regular ⟨.polynomial 67,[199, 17, 13],⟨areaIndex (0,4,7),true,(432767/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[0, 195, 4],⟨areaIndex (0,4,9),true,(152363/200000)⟩⟩, .regular ⟨.polynomial 69,[19, 196, 168],⟨areaIndex (0,8,9),true,(361601/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[180, 177, 16],⟨areaIndex (2,4,8),true,(175083/500000)⟩⟩, .regular ⟨.polynomial 70,[5, 29, 13],⟨areaIndex (2,4,9),true,(1357/6250)⟩⟩,
   .regular ⟨.polynomial 19,[26, 14, 12],⟨areaIndex (4,5,9),true,(59371/100000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (0,1,3),false,(9468/15625)⟩⟩,
   .regular ⟨.polynomial 22,[40],⟨areaIndex (2,4,9),false,(296951/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(4893/6250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(4893/6250)⟩, ⟨areaIndex (2,4,9),false,(296951/1000000)⟩, ⟨areaIndex (0,1,3),false,(9468/15625)⟩,
   ⟨areaIndex (4,5,9),true,(59371/100000)⟩, ⟨areaIndex (2,4,9),true,(1357/6250)⟩, ⟨areaIndex (2,4,8),true,(175083/500000)⟩,
   ⟨areaIndex (0,8,9),true,(361601/1000000)⟩, ⟨areaIndex (0,4,9),true,(152363/200000)⟩, ⟨areaIndex (0,4,7),true,(432767/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(6157/15625)⟩, ⟨areaIndex (2,4,8),false,(4131/10000)⟩, ⟨areaIndex (0,2,4),true,(802581/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (2,5,9),false,(40629/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[174, 6, 209, 14, 174],⟨areaIndex (0,2,8),false,(438411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[175, 7, 210, 15, 17, 173],⟨areaIndex (0,8,9),false,(412437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[176, 8, 211, 16, 5, 34, 173],⟨areaIndex (1,3,8),false,(599273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[177, 9, 212, 17, 214, 46],⟨areaIndex (4,5,8),true,(55553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[178, 10, 213, 18, 12, 9],⟨areaIndex (4,8,9),true,(651/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[177, 0, 12, 214, 179, 10],⟨areaIndex (2,4,8),false,(403291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,4, false⟩,[4, 182, 210, 33, 18, 12, 8],⟨areaIndex (2,4,7),true,(96899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 22, 31, 205, 207, 196, 42],⟨areaIndex (2,7,9),true,(126781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[9, 4, 30, 14, 10, 8],⟨areaIndex (2,8,9),false,(160001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 32, 193, 2, 21, 23],⟨areaIndex (0,2,7),true,(275293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[4, 33, 194, 3, 9, 219],⟨areaIndex (0,7,8),false,(210529/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(210529/1000000)⟩, ⟨areaIndex (0,2,7),true,(275293/1000000)⟩, ⟨areaIndex (2,8,9),false,(160001/500000)⟩,
   ⟨areaIndex (2,7,9),true,(126781/1000000)⟩, ⟨areaIndex (2,4,7),true,(96899/1000000)⟩, ⟨areaIndex (2,4,8),false,(403291/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(651/2000)⟩, ⟨areaIndex (4,5,8),true,(55553/500000)⟩, ⟨areaIndex (1,3,8),false,(599273/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(412437/1000000)⟩, ⟨areaIndex (0,2,8),false,(438411/1000000)⟩, ⟨areaIndex (2,5,9),false,(40629/100000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def zeroTest : BaryTest := ⟨(2,9,8), 7,0,7, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (2,8,9),false,(160001/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(126781/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(275293/1000000)⟩, ⟨areaIndex (0,7,8),false,(210529/1000000)⟩,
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
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hsub : zeroInputs.all (state14.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-3019970971/160001000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppmmmStage0
